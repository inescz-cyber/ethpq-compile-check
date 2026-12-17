import Statement.LeanVmGuestBatching
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

set_option maxRecDepth 100000

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Node
  LeanVM.Guest.Batch Polynomial

namespace Contribution

private theorem add_self_E (a : E) : a + a = 0 := by
  apply CompPoly.Extension.Ext.ext
  intro i
  fin_cases i <;> simp [CharTwo.add_self_eq_zero]

/-- The weight polynomial: coefficient `2i` is the fresh eq-weight of
child `i`, coefficient `2i+1` its carried eq-weight. -/
private noncomputable def wpoly : List ChildClaims → List E → E[X]
  | [], _ => 0
  | c :: cs, r =>
      C (eqEval c.freshClaim.bytecodePoint r) +
        C (eqEval c.carriedClaim.bytecodePoint r) * X + X ^ 2 * wpoly cs r

private theorem foldl_add (l : List E) (acc : E) :
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + a), ih (0 + a)]
    simp [add_assoc]

private theorem sumE_cons (a : E) (l : List E) :
    sumE (a :: l) = a + sumE l := by
  unfold sumE
  simp only [List.foldl_cons, zero_add]
  exact foldl_add l a

private theorem weight_cons (c : ChildClaims) (cs : List ChildClaims)
    (l : E × E) (ls : List (E × E)) (point : List E) :
    batchedBytecodeWeight (c :: cs) (l :: ls) point =
      (l.1 * eqEval c.freshClaim.bytecodePoint point +
        l.2 * eqEval c.carriedClaim.bytecodePoint point) +
        batchedBytecodeWeight cs ls point := by
  simp [batchedBytecodeWeight, sumE_cons]

private theorem weight_scaling (s : E) (cs : List ChildClaims)
    (ls : List (E × E)) (point : List E) :
    batchedBytecodeWeight cs
        (ls.map fun l ↦ (s * l.1, s * l.2)) point =
      s * batchedBytecodeWeight cs ls point := by
  induction cs generalizing ls with
  | nil => simp [batchedBytecodeWeight, sumE]
  | cons c cs ih =>
    cases ls with
    | nil => simp [batchedBytecodeWeight, sumE]
    | cons l ls =>
      simp only [List.map_cons]
      rw [weight_cons, weight_cons, ih ls]
      ring

private theorem lambdaPowers_succ (lam : E) (n : ℕ) :
    lambdaPowers lam (n + 1) =
      (1, lam) :: (lambdaPowers lam n).map
        (fun p ↦ (lam ^ 2 * p.1, lam ^ 2 * p.2)) := by
  unfold lambdaPowers
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    congr 1 <;> rw [← pow_add] <;> congr 1 <;> omega

/-- Evaluating the weight polynomial at `lam` is exactly the pinned
transcript weight. -/
private theorem eval_wpoly (cs : List ChildClaims) (r : List E)
    (lam : E) :
    (wpoly cs r).eval lam =
      batchedBytecodeWeight cs (lambdaPowers lam cs.length) r := by
  induction cs with
  | nil => simp [wpoly, batchedBytecodeWeight, sumE, lambdaPowers]
  | cons c cs ih =>
    have hlen : (c :: cs).length = cs.length + 1 := rfl
    rw [hlen, lambdaPowers_succ, weight_cons, weight_scaling, ← ih]
    simp [wpoly]
    ring

private theorem coeff_wpoly_zero (c : ChildClaims) (cs : List ChildClaims)
    (r : List E) :
    (wpoly (c :: cs) r).coeff 0 = eqEval c.freshClaim.bytecodePoint r := by
  simp [wpoly]

private theorem coeff_wpoly_one (c : ChildClaims) (cs : List ChildClaims)
    (r : List E) :
    (wpoly (c :: cs) r).coeff 1 = eqEval c.carriedClaim.bytecodePoint r := by
  simp [wpoly, coeff_X_pow_mul']

private theorem coeff_wpoly_succ_succ (c : ChildClaims)
    (cs : List ChildClaims) (r : List E) (k : ℕ) :
    (wpoly (c :: cs) r).coeff (k + 2) = (wpoly cs r).coeff k := by
  simp [wpoly, coeff_X_pow_mul]

private theorem wpoly_eq_zero_iff (cs : List ChildClaims) (r : List E) :
    wpoly cs r = 0 ↔
      ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
        eqEval c.carriedClaim.bytecodePoint r = 0 := by
  induction cs with
  | nil => simp [wpoly]
  | cons c cs ih =>
    constructor
    · intro h x hx
      have h0 : eqEval c.freshClaim.bytecodePoint r = 0 := by
        have := congrArg (fun p : E[X] ↦ p.coeff 0) h
        simpa [coeff_wpoly_zero] using this
      have h1 : eqEval c.carriedClaim.bytecodePoint r = 0 := by
        have := congrArg (fun p : E[X] ↦ p.coeff 1) h
        simpa [coeff_wpoly_one] using this
      have htail : wpoly cs r = 0 := by
        rw [Polynomial.ext_iff]
        intro k
        have := congrArg (fun p : E[X] ↦ p.coeff (k + 2)) h
        simpa [coeff_wpoly_succ_succ] using this
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨h0, h1⟩
      · exact (ih.mp htail) x hx
    · intro h
      have hc := h c (by simp)
      have htail : wpoly cs r = 0 :=
        ih.mpr (fun x hx ↦ h x (by simp [hx]))
      simp [wpoly, hc.1, hc.2, htail]

private theorem coeff_wpoly_eq_zero_of_ge (cs : List ChildClaims)
    (r : List E) {k : ℕ} (hk : 2 * cs.length ≤ k) :
    (wpoly cs r).coeff k = 0 := by
  induction cs generalizing k with
  | nil => simp [wpoly]
  | cons c cs ih =>
    have hk2 : 2 ≤ k := by
      simp only [List.length_cons] at hk
      omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [coeff_wpoly_succ_succ]
    apply ih
    simp only [List.length_cons] at hk
    omega

private theorem natDegree_wpoly_le (cs : List ChildClaims) (r : List E)
    (hcs : cs ≠ []) :
    (wpoly cs r).natDegree ≤ 2 * cs.length - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  apply coeff_wpoly_eq_zero_of_ge
  have hlen : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hcs
    | cons c cs => simp
  omega

private theorem ofLimbs_limbs (x : E) : E.ofLimbs (x.limb 0) (x.limb 1) = x := by
  apply CompPoly.Extension.Ext.ext
  intro i
  fin_cases i <;> rfl

private theorem card_E : Nat.card E = 2 ^ 128 := by
  have e : E ≃ K × K :=
    ⟨fun x ↦ (x.limb 0, x.limb 1), fun p ↦ E.ofLimbs p.1 p.2,
     ofLimbs_limbs, fun p ↦ by
       apply Prod.ext <;> rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, BF64.nat_card_bf64, ← pow_add]

private theorem root_count_le (cs : List ChildClaims) (r : List E)
    (h : ¬ ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
      eqEval c.carriedClaim.bytecodePoint r = 0) :
    Nat.card {lam : E // batchedBytecodeWeight cs
        (lambdaPowers lam cs.length) r = 0} ≤ 2 * cs.length - 1 := by
  have hP : wpoly cs r ≠ 0 := fun hP ↦ h ((wpoly_eq_zero_iff cs r).mp hP)
  have hcs : cs ≠ [] := by
    rintro rfl
    exact h (by simp)
  have hle : Nat.card {lam : E // batchedBytecodeWeight cs
        (lambdaPowers lam cs.length) r = 0}
      ≤ Nat.card {x : E // x ∈ (wpoly cs r).roots.toFinset} := by
    apply Nat.card_le_card_of_injective
      (fun lam ↦ ⟨lam.1, by
        rw [Multiset.mem_toFinset, mem_roots hP]
        show (wpoly cs r).IsRoot lam.1
        rw [IsRoot, eval_wpoly]
        exact lam.2⟩)
    intro a b hab
    cases a with
    | mk a ha =>
      cases b with
      | mk b hb =>
        simp only [Subtype.mk.injEq] at hab
        exact Subtype.ext hab
  calc Nat.card {lam : E // batchedBytecodeWeight cs
          (lambdaPowers lam cs.length) r = 0}
      ≤ Nat.card {x : E // x ∈ (wpoly cs r).roots.toFinset} := hle
    _ = (wpoly cs r).roots.toFinset.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ (wpoly cs r).roots.card := Multiset.toFinset_card_le _
    _ ≤ (wpoly cs r).natDegree := card_roots' _
    _ ≤ 2 * cs.length - 1 := natDegree_wpoly_le cs r hcs

private theorem eqEval_one_coord (a : E) : eqEval [1 + a] [0] = a := by
  have h : (1 : E) + (1 + a) + 0 = a := by
    rw [← add_assoc, add_self_E, zero_add, add_zero]
  simp [eqEval, h]

/-- A child whose fresh/carried eq-weights at the point `[0]` are
exactly `a` and `b`. -/
private def childOf (a b : E) : ChildClaims :=
  ⟨#v[0, 0, 0, 0], ⟨[1 + a], 0⟩, ⟨[1 + b], 0⟩⟩

/-- Every coefficient sequence of length `2n` is realized by `n`
children at the point `[0]`. -/
private theorem realize (n : ℕ) (P : E[X])
    (hP : ∀ k : ℕ, 2 * n ≤ k → P.coeff k = 0) :
    ∃ cs : List ChildClaims, cs.length = n ∧ wpoly cs [0] = P := by
  induction n generalizing P with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp only [wpoly]
    rw [Polynomial.ext_iff]
    intro k
    simp [hP k (Nat.zero_le k)]
  | succ n ih =>
    obtain ⟨cs, hlen, hcs⟩ := ih (P.divX.divX) (fun k hk ↦ by
      rw [coeff_divX, coeff_divX]
      exact hP (k + 1 + 1) (by omega))
    refine ⟨childOf (P.coeff 0) (P.coeff 1) :: cs, by simp [hlen], ?_⟩
    rw [Polynomial.ext_iff]
    intro k
    rcases k with _ | _ | k
    · rw [coeff_wpoly_zero]
      exact eqEval_one_coord _
    · rw [coeff_wpoly_one]
      exact eqEval_one_coord _
    · rw [coeff_wpoly_succ_succ, hcs, coeff_divX, coeff_divX]

private theorem clause_root_prob (cs : List ChildClaims) (r : List E)
    (h : ¬ ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
      eqEval c.carriedClaim.bytecodePoint r = 0) :
    Nat.card {lam : E // batchedBytecodeWeight cs
        (lambdaPowers lam cs.length) r = 0} ≤ 2 * cs.length - 1 ∧
    (Nat.card {lam : E // batchedBytecodeWeight cs
        (lambdaPowers lam cs.length) r = 0} : ℚ) / 2 ^ 128 ≤
      (2 * cs.length - 1 : ℕ) / 2 ^ 128 := by
  refine ⟨root_count_le cs r h, ?_⟩
  gcongr
  exact_mod_cast root_count_le cs r h

private theorem clause_protocol (cs : List ChildClaims) (r : List E)
    (hlen : cs.length ≤ maxRecursions)
    (h : ¬ ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
      eqEval c.carriedClaim.bytecodePoint r = 0) :
    Nat.card {lam : E // batchedBytecodeWeight cs
        (lambdaPowers lam cs.length) r = 0} ≤ 31 ∧
    (Nat.card {lam : E // batchedBytecodeWeight cs
        (lambdaPowers lam cs.length) r = 0} : ℚ) / 2 ^ 128 ≤
      31 / 2 ^ 128 := by
  have hcount := root_count_le cs r h
  have hmax : cs.length ≤ 16 := hlen
  refine ⟨by omega, ?_⟩
  have h31 : Nat.card {lam : E // batchedBytecodeWeight cs
      (lambdaPowers lam cs.length) r = 0} ≤ 31 := by omega
  gcongr
  exact_mod_cast h31

private theorem clause_dichotomy (cs : List ChildClaims) (r : List E)
    (hlen : cs.length ≤ 2 ^ 127) :
    ((∀ lam : E, batchedBytecodeWeight cs
        (lambdaPowers lam cs.length) r = 0) ↔
      ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
        eqEval c.carriedClaim.bytecodePoint r = 0) := by
  constructor
  · intro hall
    by_contra h
    have hcount := root_count_le cs r h
    have hequiv : Nat.card {lam : E // batchedBytecodeWeight cs
        (lambdaPowers lam cs.length) r = 0} = 2 ^ 128 := by
      have e : {lam : E // batchedBytecodeWeight cs
          (lambdaPowers lam cs.length) r = 0} ≃ E :=
        ⟨Subtype.val, fun lam ↦ ⟨lam, hall lam⟩,
         fun lam ↦ Subtype.ext rfl, fun lam ↦ rfl⟩
      rw [Nat.card_congr e, card_E]
    have h127 : (2 : ℕ) ^ 128 = 2 * 2 ^ 127 := pow_succ' 2 127
    have hpos : 1 ≤ (2 : ℕ) ^ 127 := Nat.one_le_two_pow
    have hlt : 2 * cs.length - 1 < 2 ^ 128 := by
      have hle : 2 * cs.length - 1 ≤ 2 * 2 ^ 127 - 1 :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hlen) 1
      rw [h127]
      exact Nat.lt_of_le_of_lt hle
        (Nat.sub_lt (Nat.mul_pos (by norm_num)
          (Nat.lt_of_lt_of_le (by norm_num) hpos)) (by norm_num))
    have hlt2 := Nat.lt_of_le_of_lt hcount hlt
    rw [hequiv] at hlt2
    exact Nat.lt_irrefl _ hlt2
  · intro h lam
    have hP : wpoly cs r = 0 := (wpoly_eq_zero_iff cs r).mpr h
    rw [← eval_wpoly, hP]
    simp

private theorem clause_sharpness (n : ℕ) (S : Finset E)
    (hS : S.card = 2 * n - 1) (hn : 1 ≤ n) :
    ∃ (cs : List ChildClaims) (r : List E), cs.length = n ∧
      (∀ lam : E, batchedBytecodeWeight cs
          (lambdaPowers lam cs.length) r = 0 ↔ lam ∈ S) ∧
      ¬ ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
        eqEval c.carriedClaim.bytecodePoint r = 0 := by
  set Q : E[X] := ∏ s ∈ S, (X - C s) with hQ
  have hQmonic : Q.Monic :=
    monic_prod_of_monic S _ (fun s _ ↦ monic_X_sub_C s)
  have hQdeg : Q.natDegree = 2 * n - 1 := by
    rw [hQ, natDegree_prod _ _ (fun s _ ↦ (monic_X_sub_C s).ne_zero)]
    simp [hS]
  obtain ⟨cs, hlen, hcs⟩ := realize n Q (fun k hk ↦
    coeff_eq_zero_of_natDegree_lt (by omega))
  refine ⟨cs, [0], hlen, fun lam ↦ ?_, ?_⟩
  · rw [← eval_wpoly, hcs, hQ, eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨s, hs, hzero⟩
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hzero
      rw [hzero]
      exact hs
    · intro hlam
      exact ⟨lam, hlam, by simp⟩
  · intro h
    have hP : wpoly cs [0] = 0 := (wpoly_eq_zero_iff cs [0]).mpr h
    rw [hcs] at hP
    exact hQmonic.ne_zero hP

private theorem fermat_E (lam : E) : lam ^ (2 ^ 128) = lam := by
  letI := Fintype.ofFinite E
  have h := FiniteField.pow_card lam
  have hcard : Fintype.card E = 2 ^ 128 := by
    rw [← Nat.card_eq_fintype_card, card_E]
  rwa [hcard] at h

private theorem coeff_one_threshold :
    (X ^ (2 ^ 128) + X : E[X]).coeff 1 = 1 := by
  have hpos : 1 ≤ (2 : ℕ) ^ 127 := Nat.one_le_two_pow
  have h127 : (2 : ℕ) ^ 128 = 2 * 2 ^ 127 := pow_succ' 2 127
  have h128 : (2 : ℕ) ^ 128 ≠ 1 := by
    refine Nat.ne_of_gt ?_
    rw [h127]
    calc 1 < 2 * 1 := by norm_num
      _ ≤ 2 * 2 ^ 127 := Nat.mul_le_mul_left 2 hpos
  rw [coeff_add, coeff_X_pow, coeff_X_one, if_neg (fun h ↦ h128 h.symm), zero_add]

private theorem threshold_realize :
    ∃ cs : List ChildClaims, cs.length = 2 ^ 127 + 1 ∧
      wpoly cs [0] = X ^ (2 ^ 128) + X := by
  apply realize (2 ^ 127 + 1) (X ^ (2 ^ 128) + X)
  intro k hk
  have h127 : (2 : ℕ) ^ 128 = 2 * 2 ^ 127 := pow_succ' 2 127
  have hdeg : (X ^ (2 ^ 128) + X : E[X]).natDegree ≤ 2 ^ 128 := by
    refine (natDegree_add_le _ _).trans ?_
    apply max_le
    · exact natDegree_X_pow_le _
    · refine Nat.le_trans natDegree_X_le ?_
      have hpos : 1 ≤ (2 : ℕ) ^ 127 := Nat.one_le_two_pow
      rw [h127]
      calc 1 ≤ 2 * 1 := by norm_num
        _ ≤ 2 * 2 ^ 127 := Nat.mul_le_mul_left 2 hpos
  apply coeff_eq_zero_of_natDegree_lt
  refine Nat.lt_of_le_of_lt hdeg ?_
  rw [h127]
  exact Nat.lt_of_lt_of_le
    ((Nat.mul_lt_mul_left (by norm_num : 0 < 2)).mpr (Nat.lt_succ_self _)) hk

private theorem clause_threshold :
    ∃ (cs : List ChildClaims) (r : List E), cs.length = 2 ^ 127 + 1 ∧
      (∀ lam : E, batchedBytecodeWeight cs
          (lambdaPowers lam cs.length) r = 0) ∧
      ¬ ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
        eqEval c.carriedClaim.bytecodePoint r = 0 := by
  obtain ⟨cs, hlen, hcs⟩ := threshold_realize
  refine ⟨cs, [0], hlen, fun lam ↦ ?_, ?_⟩
  · rw [← eval_wpoly, hcs]
    simp only [eval_add, eval_pow, eval_X]
    rw [fermat_E]
    exact add_self_E lam
  · intro h
    have hP : wpoly cs [0] = 0 := (wpoly_eq_zero_iff cs [0]).mpr h
    rw [hcs] at hP
    have hcoeff := congrArg (fun p : E[X] ↦ p.coeff 1) hP
    rw [coeff_one_threshold, coeff_zero] at hcoeff
    exact one_ne_zero hcoeff

/-- **Zero-weight lambda census of the pinned batching weight,
exactly.** For `n` children the transcript weight, as a function of
the Fiat-Shamir challenge `lambda`, is a polynomial of degree at
most `2n - 1` whose coefficients are the interleaved fresh/carried
eq-weights. Unless every eq-weight vanishes, at most `2n - 1`
challenges make the weight zero, so a uniform challenge hits a zero
weight with probability at most `(2n - 1) / 2^128` (at most
`31 / 2^128` under the protocol bound `maxRecursions = 16`), and
this is sharp: every set of `2n - 1` challenges is exactly the
zero-weight set of some `n` children. The weight vanishes at every
challenge iff every eq-weight vanishes, provided `n ≤ 2^127`; the
threshold is exact, since at `n = 2^127 + 1` the realized weight
polynomial `X^(2^128) + X` vanishes on all of `E = GF(2^128)` with
nonzero eq-weights. This is the Fiat-Shamir zero-weight error bound
that merged PR #1789's limitations leave open; the uniform-challenge
model is a counting statement about `E`, not a claim about the
sponge. -/
theorem result :
    Nat.card E = 2 ^ 128 ∧
    (∀ (cs : List ChildClaims) (r : List E),
      (¬ ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
        eqEval c.carriedClaim.bytecodePoint r = 0) →
      Nat.card {lam : E // batchedBytecodeWeight cs
          (lambdaPowers lam cs.length) r = 0} ≤ 2 * cs.length - 1 ∧
      (Nat.card {lam : E // batchedBytecodeWeight cs
          (lambdaPowers lam cs.length) r = 0} : ℚ) / 2 ^ 128 ≤
        (2 * cs.length - 1 : ℕ) / 2 ^ 128) ∧
    (∀ (cs : List ChildClaims) (r : List E),
      cs.length ≤ maxRecursions →
      (¬ ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
        eqEval c.carriedClaim.bytecodePoint r = 0) →
      Nat.card {lam : E // batchedBytecodeWeight cs
          (lambdaPowers lam cs.length) r = 0} ≤ 31 ∧
      (Nat.card {lam : E // batchedBytecodeWeight cs
          (lambdaPowers lam cs.length) r = 0} : ℚ) / 2 ^ 128 ≤
        31 / 2 ^ 128) ∧
    (∀ (cs : List ChildClaims) (r : List E), cs.length ≤ 2 ^ 127 →
      ((∀ lam : E, batchedBytecodeWeight cs
          (lambdaPowers lam cs.length) r = 0) ↔
        ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
          eqEval c.carriedClaim.bytecodePoint r = 0)) ∧
    (∀ (n : ℕ) (S : Finset E), S.card = 2 * n - 1 → 1 ≤ n →
      ∃ (cs : List ChildClaims) (r : List E), cs.length = n ∧
        (∀ lam : E, batchedBytecodeWeight cs
            (lambdaPowers lam cs.length) r = 0 ↔ lam ∈ S) ∧
        ¬ ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
          eqEval c.carriedClaim.bytecodePoint r = 0) ∧
    (∃ (cs : List ChildClaims) (r : List E), cs.length = 2 ^ 127 + 1 ∧
      (∀ lam : E, batchedBytecodeWeight cs
          (lambdaPowers lam cs.length) r = 0) ∧
      ¬ ∀ c ∈ cs, eqEval c.freshClaim.bytecodePoint r = 0 ∧
        eqEval c.carriedClaim.bytecodePoint r = 0) := by
  exact ⟨card_E, fun cs r h ↦ clause_root_prob cs r h,
    fun cs r hlen h ↦ clause_protocol cs r hlen h,
    fun cs r hlen ↦ clause_dichotomy cs r hlen,
    fun n S hS hn ↦ clause_sharpness n S hS hn,
    clause_threshold⟩

end Contribution

#print axioms Contribution.result
