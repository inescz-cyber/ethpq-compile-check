import EthLib.Cryptography.Hash.Keccak
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open EthLib.Cryptography.Hash.Keccak Finset Polynomial

namespace Contribution

/-- Monomial encoding of `a : Fin k → ZMod 2` with exponents `s`. -/
noncomputable def encode {k : Nat} (s : Fin k → Nat) (a : Fin k → ZMod 2) :
    Polynomial (ZMod 2) :=
  ∑ i, Polynomial.C (a i) * Polynomial.X ^ (s i)

/-- Two-sided monomial packing: the left operand uses exponents `s`,
the right operand uses (possibly different) exponents `t`, and an
**arbitrary** decoder function of the single polynomial product alone
(no linearity assumed) recovers every coordinatewise product. -/
def Packing {k : Nat} (s t : Fin k → Nat) : Prop :=
  ∃ D : Polynomial (ZMod 2) → Fin k → ZMod 2,
    ∀ a b : Fin k → ZMod 2, ∀ i : Fin k,
      D (encode s a * encode t b) i = a i * b i

/-- Cross-AP-freeness: no off-diagonal pair `(p, q)` has exponent sum
equal to a diagonal sum `s i + t i`. For `s = t` this is exactly
three-term-AP-freeness of `s`. -/
def CrossAPFree {k : Nat} (s t : Fin k → Nat) : Prop :=
  ∀ i p q : Fin k, s p + t q = s i + t i → p = i ∧ q = i

/-- Three-term-AP-freeness, repetitions allowed in the statement. -/
def APFree {k : Nat} (s : Fin k → Nat) : Prop :=
  ∀ i p q : Fin k, s p + s q = 2 * s i → p = i ∧ q = i

/-- Exponent span `max - min` of an assignment (0 when there are no
channels). -/
noncomputable def span {k : Nat} (s : Fin k → Nat) : Nat :=
  if h : 0 < k then
    (Finset.univ.image s).max' (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      - (Finset.univ.image s).min' (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
  else 0


/-- Span unfolds to max minus min for nonempty channel sets. -/
theorem span_eq {k : Nat} (s : Fin k → Nat) (hk : 0 < k)
    (hne : (Finset.univ.image s).Nonempty) :
    span s = (Finset.univ.image s).max' hne
      - (Finset.univ.image s).min' hne := by
  unfold span
  rw [dif_pos hk]

/-- Monomial encoding of a basis input is a single monomial. -/
theorem encode_single {k : Nat} (s : Fin k → Nat) (p : Fin k) :
    encode s (Pi.single p 1) = Polynomial.X ^ (s p) := by
  unfold encode
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [Pi.single_apply, hq]
  · simp

/-- Coefficient of the two-sided monomial product at the diagonal
exponent `s i + t i` under cross-AP-freeness is exactly `a i * b i`. -/
theorem coeff_diag {k : Nat} (s t : Fin k → Nat) (hcross : CrossAPFree s t)
    (a b : Fin k → ZMod 2) (i : Fin k) :
    (encode s a * encode t b).coeff (s i + t i) = a i * b i := by
  have hcoeff : ∀ e : Nat,
      (encode s a * encode t b).coeff e
        = ∑ p, ∑ q, if s p + t q = e then a p * b q else 0 := by
    intro e
    unfold encode
    rw [Finset.sum_mul_sum]
    simp only [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    have hterm : Polynomial.C (a p) * Polynomial.X ^ s p
          * (Polynomial.C (b q) * Polynomial.X ^ t q)
        = Polynomial.monomial (s p + t q) (a p * b q) := by
      conv_rhs => rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.C_mul]
      ring
    rw [hterm, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases h : s p + t q = e
    · simp [h]
    · simp [h]
  rw [hcoeff]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro q _ hq
      by_cases hsum : s i + t q = s i + t i
      · exact absurd (hcross i i q hsum).2 hq
      · rw [if_neg hsum]
    · simp
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro q _
    by_cases hsum : s p + t q = s i + t i
    · exact absurd (hcross i p q hsum).1 hp
    · rw [if_neg hsum]
  · simp

/-- **Two-sided classification.** Two-sided monomial encoders with
exponent assignments `s` (left) and `t` (right) pack their channels
against an arbitrary decoder iff the pair is cross-AP-free. This
closes the two-sided subclass left open between merged
keccak-proving PR #1686 (same monomial encoder both sides, linear
decoder; limitation: "Classification is for monomial encoders only
(exactly one term per channel) with linear decoders; it does not
bound general sparse encoders with >=2 terms per channel, nor
nonlinear decoders") and the common-factor extension: here the two
operands may use entirely different exponent assignments and the
decoder is arbitrary. -/
theorem classification (k : Nat) (s t : Fin k → Nat) :
    Packing s t ↔ CrossAPFree s t := by
  constructor
  · rintro ⟨D, hD⟩ i p q hsum
    by_contra hne
    have hprod : encode s (Pi.single p 1) * encode t (Pi.single q 1)
        = encode s (Pi.single i 1) * encode t (Pi.single i 1) := by
      rw [encode_single, encode_single, encode_single, encode_single,
        ← pow_add, ← pow_add, hsum]
    have h1 := hD (Pi.single p 1) (Pi.single q 1) i
    have h2 := hD (Pi.single i 1) (Pi.single i 1) i
    rw [hprod] at h1
    rw [h1] at h2
    simp only [Pi.single_eq_same, mul_one] at h2
    by_cases hp : p = i
    · have hq : q ≠ i := fun h => hne ⟨hp, h⟩
      simp only [Pi.single_apply, show i ≠ q from Ne.symm hq, if_false,
        mul_zero] at h2
      exact zero_ne_one h2
    · simp only [Pi.single_apply, show i ≠ p from Ne.symm hp, if_false,
        zero_mul] at h2
      exact zero_ne_one h2
  · intro hcross
    exact ⟨fun P i => P.coeff (s i + t i),
      fun a b i => coeff_diag s t hcross a b i⟩

/-- Cross-AP-freeness forces both assignments injective. -/
theorem cross_injective {k : Nat} {s t : Fin k → Nat}
    (hcross : CrossAPFree s t) :
    Function.Injective s ∧ Function.Injective t := by
  constructor
  · intro p q hpq
    exact (hcross q p q (by omega)).1
  · intro p q hpq
    exact (hcross q q p (by omega)).2

/-- Separate translations of the two assignments preserve
packability exactly. -/
theorem packing_shift (k : Nat) (s t : Fin k → Nat) (c d : Nat) :
    Packing (fun i => s i + c) (fun i => t i + d) ↔ Packing s t := by
  rw [classification, classification]
  constructor
  · intro h i p q hsum
    exact h i p q (by dsimp only; omega)
  · intro h i p q hsum
    exact h i p q (by dsimp only at hsum; omega)

/-- The diagonal case `s = t` is exactly AP-freeness. -/
theorem cross_self_iff (k : Nat) (s : Fin k → Nat) :
    CrossAPFree s s ↔ APFree s := by
  constructor
  · intro h i p q hsum
    exact h i p q (by omega)
  · intro h i p q hsum
    exact h i p q (by omega)

/-- Span lower bound for an injective assignment. -/
theorem span_ge {k : Nat} {s : Fin k → Nat} (hk : 0 < k)
    (hinj : Function.Injective s) : k - 1 ≤ span s := by
  classical
  set A := Finset.univ.image s with hA
  have hne : A.Nonempty := by
    rw [hA, Finset.image_nonempty]
    exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  have hcard : A.card = k := by
    rw [hA, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  have hsub : A ⊆ Finset.Icc (A.min' hne) (A.max' hne) := by
    intro x hx
    rw [Finset.mem_Icc]
    exact ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Icc, hcard] at hle
  have hx : hne.choose ∈ A := hne.choose_spec
  have hminmax : A.min' hne ≤ A.max' hne :=
    le_trans (Finset.min'_le _ _ hx) (Finset.le_max' _ _ hx)
  rw [show span s = A.max' hne - A.min' hne from span_eq s hk hne]
  omega

/-- **Width frontier.** A cross-AP-free pair with `k ≥ 1` channels
has total exponent span at least `2k - 2`, i.e. product width at
least `2k - 1`. -/
theorem width_lower (k : Nat) (s t : Fin k → Nat) (hk : 0 < k)
    (hcross : CrossAPFree s t) :
    2 * k - 2 ≤ span s + span t := by
  obtain ⟨hs, ht⟩ := cross_injective hcross
  have h1 := span_ge hk hs
  have h2 := span_ge hk ht
  omega

/-- **Width equality is impossible for `k ≥ 3`.** If the total span
equals `2k - 2` then `k ≤ 2`: each assignment is a permutation of a
full interval, every diagonal sum then has a second representation
unless it is an extreme sum, and there are only two extreme sums for
`k` distinct diagonal sums. -/
theorem width_equality (k : Nat) (s t : Fin k → Nat) (hk : 0 < k)
    (hcross : CrossAPFree s t)
    (heq : span s + span t = 2 * k - 2) : k ≤ 2 := by
  classical
  by_contra hk3
  push_neg at hk3
  obtain ⟨hs, ht⟩ := cross_injective hcross
  have hs1 := span_ge hk hs
  have ht1 := span_ge hk ht
  have hspan_s : span s = k - 1 := by omega
  have hspan_t : span t = k - 1 := by omega
  -- Interval endpoints.
  set A := Finset.univ.image s with hA
  set B := Finset.univ.image t with hB
  have hneA : A.Nonempty := by
    rw [hA, Finset.image_nonempty]
    exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  have hneB : B.Nonempty := by
    rw [hB, Finset.image_nonempty]
    exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  have hcardA : A.card = k := by
    rw [hA, Finset.card_image_of_injective _ hs, Finset.card_univ,
      Fintype.card_fin]
  have hcardB : B.card = k := by
    rw [hB, Finset.card_image_of_injective _ ht, Finset.card_univ,
      Fintype.card_fin]
  have hspanA : A.max' hneA - A.min' hneA = k - 1 := by
    rw [← span_eq s hk hneA]; exact hspan_s
  have hspanB : B.max' hneB - B.min' hneB = k - 1 := by
    rw [← span_eq t hk hneB]; exact hspan_t
  have hxA : hneA.choose ∈ A := hneA.choose_spec
  have hxB : hneB.choose ∈ B := hneB.choose_spec
  have hminmaxA : A.min' hneA ≤ A.max' hneA :=
    le_trans (Finset.min'_le _ _ hxA) (Finset.le_max' _ _ hxA)
  have hminmaxB : B.min' hneB ≤ B.max' hneB :=
    le_trans (Finset.min'_le _ _ hxB) (Finset.le_max' _ _ hxB)
  have hAeq : A = Finset.Icc (A.min' hneA) (A.max' hneA) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_Icc]
      exact ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
    · rw [Nat.card_Icc, hcardA]
      omega
  have hBeq : B = Finset.Icc (B.min' hneB) (B.max' hneB) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_Icc]
      exact ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
    · rw [Nat.card_Icc, hcardB]
      omega
  -- Every diagonal sum is an extreme sum.
  have hdiag : ∀ i : Fin k,
      s i + t i = A.min' hneA + B.min' hneB
        ∨ s i + t i = A.max' hneA + B.max' hneB := by
    intro i
    by_contra hnot
    push_neg at hnot
    have hsiA : s i ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have htiB : t i ∈ B := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hs_lo : A.min' hneA ≤ s i := Finset.min'_le _ _ hsiA
    have hs_hi : s i ≤ A.max' hneA := Finset.le_max' _ _ hsiA
    have ht_lo : B.min' hneB ≤ t i := Finset.min'_le _ _ htiB
    have ht_hi : t i ≤ B.max' hneB := Finset.le_max' _ _ htiB
    -- A second representation of the diagonal sum.
    have hex : ∃ a b : Nat, a ∈ A ∧ b ∈ B ∧ a + b = s i + t i ∧ a ≠ s i := by
      by_cases h1 : s i < A.max' hneA ∧ B.min' hneB < t i
      · exact ⟨s i + 1, t i - 1, by
          rw [hAeq, Finset.mem_Icc]; omega, by
          rw [hBeq, Finset.mem_Icc]; omega, by omega, by omega⟩
      · by_cases h2 : A.min' hneA < s i ∧ t i < B.max' hneB
        · exact ⟨s i - 1, t i + 1, by
            rw [hAeq, Finset.mem_Icc]; omega, by
            rw [hBeq, Finset.mem_Icc]; omega, by omega, by omega⟩
        · exfalso
          -- Remaining corners are exactly the extreme sums or a
          -- degenerate span, both excluded.
          omega
    obtain ⟨a, b, haA, hbB, hab, ha_ne⟩ := hex
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp haA
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hbB
    have hpi : p = i := (hcross i p q (by rw [hp, hq]; exact hab)).1
    exact ha_ne (by rw [← hp, hpi])
  -- Diagonal sums are distinct, so `k ≤ 2`, contradiction.
  have hdiag_inj : Function.Injective (fun i : Fin k => s i + t i) := by
    intro i j hij
    exact ((hcross i j j hij.symm).1).symm
  have hsub : Finset.univ.image (fun i : Fin k => s i + t i)
      ⊆ {A.min' hneA + B.min' hneB, A.max' hneA + B.max' hneB} := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    rw [← hi]
    rcases hdiag i with h | h
    · simp [h]
    · simp [h]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hdiag_inj, Finset.card_univ,
    Fintype.card_fin] at hle
  have hpair : ({A.min' hneA + B.min' hneB,
      A.max' hneA + B.max' hneB} : Finset Nat).card ≤ 2 :=
    Finset.card_insert_le _ _
  omega

/-- Base-`k` construction: `s i = i`, `t i = k * i` is cross-AP-free
for every `k`, with diagonal sums at most `k ^ 2 - 1` (product width
`k ^ 2`, against the exponential width of the symmetric
powers-of-two assignment). -/
theorem base_k (k : Nat) :
    CrossAPFree (fun i : Fin k => i.val) (fun i : Fin k => k * i.val)
      ∧ ∀ i : Fin k, i.val + k * i.val + 1 ≤ k ^ 2 := by
  constructor
  · intro i p q h
    dsimp only at h
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    have hmod : p.val % k = i.val % k := by
      have e1 : (p.val + k * q.val) % k = p.val % k :=
        Nat.add_mul_mod_self_left p.val k q.val
      have e2 : (i.val + k * i.val) % k = i.val % k :=
        Nat.add_mul_mod_self_left i.val k i.val
      rw [h] at e1
      rw [e1] at e2
      exact e2
    rw [Nat.mod_eq_of_lt p.isLt, Nat.mod_eq_of_lt i.isLt] at hmod
    have hpi : p = i := Fin.ext hmod
    refine ⟨hpi, Fin.ext ?_⟩
    rw [hpi] at h
    have : k * q.val = k * i.val := by omega
    exact Nat.eq_of_mul_eq_mul_left hk this
  · intro i
    have hi : i.val + 1 ≤ k := i.isLt
    have h1 : (k + 1) * i.val ≤ (k + 1) * (k - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (k + 1) * (k - 1) + 1 = k ^ 2 := by
      cases k with
      | zero => exact absurd i.isLt (by simp)
      | succ n => simp [pow_two]; ring
    have h3 : i.val + k * i.val = (k + 1) * i.val := by ring
    omega

theorem result :
    (∀ A : State,
      (chi A).a0 = A.a0 ^^^ (~~~A.a1 &&& A.a2)
      ∧ (chi A).a1 = A.a1 ^^^ (~~~A.a2 &&& A.a3)
      ∧ (chi A).a2 = A.a2 ^^^ (~~~A.a3 &&& A.a4)
      ∧ (chi A).a3 = A.a3 ^^^ (~~~A.a4 &&& A.a0)
      ∧ (chi A).a4 = A.a4 ^^^ (~~~A.a0 &&& A.a1))
    ∧ (∀ (k : Nat) (s t : Fin k → Nat), Packing s t ↔ CrossAPFree s t)
    ∧ (∀ (k : Nat) (s t : Fin k → Nat), CrossAPFree s t →
        Function.Injective s ∧ Function.Injective t)
    ∧ (∀ (k : Nat) (s t : Fin k → Nat) (c d : Nat),
        Packing (fun i => s i + c) (fun i => t i + d) ↔ Packing s t)
    ∧ (∀ (k : Nat) (s : Fin k → Nat), CrossAPFree s s ↔ APFree s)
    ∧ (∀ (k : Nat) (s t : Fin k → Nat), 0 < k → CrossAPFree s t →
        2 * k - 2 ≤ span s + span t)
    ∧ (∀ (k : Nat) (s t : Fin k → Nat), 0 < k → CrossAPFree s t →
        span s + span t = 2 * k - 2 → k ≤ 2)
    ∧ (∀ k : Nat,
        CrossAPFree (fun i : Fin k => i.val) (fun i : Fin k => k * i.val)
          ∧ ∀ i : Fin k, i.val + k * i.val + 1 ≤ k ^ 2)
    ∧ CrossAPFree (fun i : Fin 2 => i.val) (fun i : Fin 2 => i.val)
    ∧ ¬ Packing (fun i : Fin 3 => i.val) (fun i : Fin 3 => i.val) :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
   classification,
   fun _ _ _ h => cross_injective h,
   packing_shift,
   cross_self_iff,
   width_lower,
   width_equality,
   base_k,
   fun i p q h => by
     fin_cases i <;> fin_cases p <;> fin_cases q <;>
       simp_all,
   fun hpack => by
     have hcross := (classification 3 _ _).mp hpack
     exact absurd (hcross 1 0 2 (by decide)).1 (by decide)⟩

end Contribution

#print axioms Contribution.result
