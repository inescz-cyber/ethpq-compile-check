import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.BitIndices
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Affine-space RS agreement-(k+1): equality classification and sharpness
for every n > k+1

Closes the limitations of merged pq-theory PR #1611: "the count bound
choose(n,k+1) q^(r-1) is not claimed sharp for n>k+1 (sharpness proved at
n=k+1), and equality classification for n>k+1 (pairwise-disjoint
hyperplanes) is not formalized".  Here: with no joint (k+1)-support, the
bound is attained if and only if every support equation is a genuine
hyperplane and the hyperplanes are pairwise disjoint; and the bound is
sharp for every n, k, r with 1 ≤ k, 1 ≤ r, k+1 ≤ n, realized over a prime
field by the powers-of-two domain with u0 = x^(k+1), u1 = x^k, whose
(k+1)-subset sums are all distinct.
-/

open Finset Polynomial

namespace Contribution

variable {F : Type*} [Field F] [DecidableEq F]

/-- Divided-difference functional on a node set `S` (as in merged #1611):
the coefficient of `X^k` in the interpolant of `w` on a `(k+1)`-node set. -/
def dd (S : Finset F) (w : F → F) : F :=
  ∑ x ∈ S, w x * (∏ y ∈ S.erase x, (x - y))⁻¹

theorem coeff_interpolate_eq_dd {S : Finset F} {k : Nat} (hS : S.card = k + 1)
    (w : F → F) : (Lagrange.interpolate S id w).coeff k = dd S w := by
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [coeff_C_mul]
  have hdeg : (Lagrange.basis S id x).natDegree = k := by
    rw [Lagrange.natDegree_basis (Set.injOn_id (↑S : Set F)) hx, hS]
    omega
  have hlead : (Lagrange.basis S id x).coeff k
      = (∏ y ∈ S.erase x, (x - y))⁻¹ := by
    have h := Lagrange.leadingCoeff_basis (s := S) (v := id) (i := x)
      (Set.injOn_id (↑S : Set F)) hx
    rw [leadingCoeff, hdeg] at h
    simpa using h
  rw [hlead]

theorem exists_fit_iff_dd_eq_zero {S : Finset F} {k : Nat} (hk : 1 ≤ k)
    (hS : S.card = k + 1) (w : F → F) :
    (∃ p : F[X], p.natDegree < k ∧ ∀ x ∈ S, p.eval x = w x) ↔ dd S w = 0 := by
  constructor
  · rintro ⟨p, hp, hagree⟩
    have hdeg : p.degree < (S.card : WithBot Nat) := by
      rw [hS]
      by_cases hp0 : p = 0
      · rw [hp0, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hp0]
        exact_mod_cast Nat.lt_succ_of_lt hp
    have hEq : p = Lagrange.interpolate S id w :=
      Lagrange.eq_interpolate_of_eval_eq w (Set.injOn_id (↑S : Set F)) hdeg hagree
    have hcoeff : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hp
    rw [hEq, coeff_interpolate_eq_dd hS] at hcoeff
    exact hcoeff
  · intro hdd
    refine ⟨Lagrange.interpolate S id w, ?_, fun x hx =>
      Lagrange.eval_interpolate_at_node w (Set.injOn_id (↑S : Set F)) hx⟩
    by_cases h0 : Lagrange.interpolate S id w = 0
    · rw [h0, natDegree_zero]
      omega
    · have hle : (Lagrange.interpolate S id w).natDegree ≤ k := by
        have h := Lagrange.degree_interpolate_lt (s := S) (v := id) w
          (Set.injOn_id (↑S : Set F))
        rw [hS] at h
        rw [degree_eq_natDegree h0] at h
        exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h)
      by_contra hlt
      push_neg at hlt
      have heq : (Lagrange.interpolate S id w).natDegree = k :=
        le_antisymm hle hlt
      have hcoeff := coeff_interpolate_eq_dd hS w
      rw [hdd] at hcoeff
      exact leadingCoeff_ne_zero.mpr h0 (by rw [leadingCoeff, heq, hcoeff])

theorem dd_affine {S : Finset F} {r : Nat} (u : Fin (r + 1) → F → F)
    (c : Fin r → F) :
    dd S (fun x => u 0 x + ∑ i, c i * u i.succ x)
      = dd S (u 0) + ∑ i, c i * dd S (u i.succ) := by
  unfold dd
  have hterm : ∀ x : F, (u 0 x + ∑ i, c i * u i.succ x)
        * (∏ y ∈ S.erase x, (x - y))⁻¹
      = u 0 x * (∏ y ∈ S.erase x, (x - y))⁻¹
        + ∑ i, c i * (u i.succ x * (∏ y ∈ S.erase x, (x - y))⁻¹) := by
    intro x
    rw [add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-- A seed is close when its affine word agrees with a degree-below-`k`
polynomial on at least `k + 1` domain points (as in merged #1611). -/
def Close (D : Finset F) (k r : Nat) (u : Fin (r + 1) → F → F)
    (c : Fin r → F) : Prop :=
  ∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧
    ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x

/-- The support equation at `S`: the seed lies on the hyperplane cut out
by the divided difference at `S`. -/
def EqAt (r : Nat) (u : Fin (r + 1) → F → F) (S : Finset F)
    (c : Fin r → F) : Prop :=
  dd S (u 0) + ∑ i, c i * dd S (u i.succ) = 0

theorem close_iff {D : Finset F} {k r : Nat} (hk : 1 ≤ k)
    (u : Fin (r + 1) → F → F) (c : Fin r → F) :
    Close D k r u c ↔
      ∃ S ∈ D.powersetCard (k + 1), EqAt r u S c := by
  constructor
  · rintro ⟨p, hp, S, hSD, hcard, hagree⟩
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSD, hcard⟩, ?_⟩
    have hfit : ∃ p : F[X], p.natDegree < k ∧
        ∀ x ∈ S, p.eval x = (fun x => u 0 x + ∑ i, c i * u i.succ x) x :=
      ⟨p, hp, hagree⟩
    rw [exists_fit_iff_dd_eq_zero hk hcard] at hfit
    rw [dd_affine] at hfit
    exact hfit
  · rintro ⟨S, hS, heq⟩
    rw [Finset.mem_powersetCard] at hS
    have hdd : dd S (fun x => u 0 x + ∑ i, c i * u i.succ x) = 0 := by
      rw [dd_affine]
      exact heq
    rw [← exists_fit_iff_dd_eq_zero hk hS.2] at hdd
    obtain ⟨p, hp, hagree⟩ := hdd
    exact ⟨p, hp, S, hS.1, hS.2, hagree⟩

/-- Solution set of the support equation at `S`. -/
noncomputable def solSet [Fintype F] {r : Nat} (u : Fin (r + 1) → F → F)
    (S : Finset F) : Finset (Fin r → F) :=
  @Finset.filter _ (fun c => EqAt r u S c) (Classical.decPred _) Finset.univ

theorem mem_solSet [Fintype F] {r : Nat} (u : Fin (r + 1) → F → F)
    (S : Finset F) (c : Fin r → F) :
    c ∈ solSet u S ↔ EqAt r u S c := by
  simp [solSet]

theorem sol_card [Fintype F] {r : Nat} (hr : 1 ≤ r) (A : F) (B : Fin r → F) :
    Nat.card {c : Fin r → F // A + ∑ i, c i * B i = 0}
      = if (∀ i, B i = 0) then (if A = 0 then (Fintype.card F) ^ r else 0)
        else (Fintype.card F) ^ (r - 1) := by
  classical
  rw [Nat.card_eq_fintype_card]
  by_cases hB : ∀ i, B i = 0
  · rw [if_pos hB]
    by_cases hA : A = 0
    · rw [if_pos hA]
      have hcard : Fintype.card {c : Fin r → F // A + ∑ i, c i * B i = 0}
          = Fintype.card (Fin r → F) := by
        refine Fintype.card_congr
          ⟨fun c => c.1, fun c => ⟨c, ?_⟩, fun _ => rfl, fun _ => rfl⟩
        simp [hA, hB]
      rw [hcard]
      simp [Fintype.card_pi]
    · rw [if_neg hA]
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun c => hA (by simpa [hB] using c.2)⟩
  · rw [if_neg hB]
    obtain ⟨i0, hi0⟩ : ∃ i, B i ≠ 0 := by
      by_contra h
      exact hB fun i => by by_contra hi; exact h ⟨i, hi⟩
    have hφ : ∀ c d : Fin r → F,
        (∑ i, (c i + d i) * B i) = (∑ i, c i * B i) + ∑ i, d i * B i := by
      intro c d
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hfiber : ∀ a : F,
        Fintype.card {c : Fin r → F // ∑ i, c i * B i = a}
          = Fintype.card {c : Fin r → F // ∑ i, c i * B i = 0} := by
      intro a
      set d : Fin r → F := Function.update 0 i0 (a / B i0) with hd
      have hdφ : ∑ i, d i * B i = a := by
        rw [Finset.sum_eq_single i0]
        · simp [hd, hi0]
        · intro j _ hj
          simp [hd, Function.update_apply, hj]
        · simp
      refine Fintype.card_congr
        ⟨fun c => ⟨c.1 - d, ?_⟩, fun c => ⟨c.1 + d, ?_⟩, ?_, ?_⟩
      · have hsub : (∑ i, (c.1 - d) i * B i)
            = (∑ i, c.1 i * B i) - ∑ i, d i * B i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Pi.sub_apply]; ring
        rw [hsub, c.2, hdφ, sub_self]
      · have hadd : (∑ i, (c.1 + d) i * B i)
            = (∑ i, c.1 i * B i) + ∑ i, d i * B i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Pi.add_apply]; ring
        rw [hadd, c.2, hdφ, zero_add]
      · intro c
        apply Subtype.ext
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, sub_add_cancel]
      · intro c
        apply Subtype.ext
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_right]
    have hsum : (Fintype.card F) ^ r
        = (Fintype.card F) * Fintype.card {c : Fin r → F // ∑ i, c i * B i = 0} := by
      have h1 : Fintype.card (Fin r → F)
          = ∑ a : F, Fintype.card {c : Fin r → F // ∑ i, c i * B i = a} := by
        show (Finset.univ : Finset (Fin r → F)).card = _
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun c : Fin r → F => ∑ i, c i * B i)
          (s := Finset.univ) (t := Finset.univ) (fun c _ => Finset.mem_univ _)]
        exact Finset.sum_congr rfl fun a _ => (Fintype.card_subtype _).symm
      have h2 : (∑ a : F, Fintype.card {c : Fin r → F // ∑ i, c i * B i = a})
          = (Fintype.card F)
            * Fintype.card {c : Fin r → F // ∑ i, c i * B i = 0} := by
        simp [hfiber, Finset.sum_const, Finset.card_univ]
      rw [← h2, ← h1]
      simp [Fintype.card_pi]
    have hsol : Fintype.card {c : Fin r → F // A + ∑ i, c i * B i = 0}
        = Fintype.card {c : Fin r → F // ∑ i, c i * B i = 0} := by
      rw [← hfiber (-A)]
      exact Fintype.card_congr
        ⟨fun c => ⟨c.1, eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact c.2)⟩,
         fun c => ⟨c.1, by rw [c.2]; exact add_neg_cancel A⟩,
         fun _ => rfl, fun _ => rfl⟩
    rw [hsol]
    have hq : 0 < Fintype.card F := Fintype.card_pos
    have hpow : (Fintype.card F) ^ r
        = (Fintype.card F) * (Fintype.card F) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr]
      rw [pow_succ]
      ring
    rw [hpow] at hsum
    exact Nat.eq_of_mul_eq_mul_left hq hsum.symm

theorem solSet_card_eq_natCard [Fintype F] {r : Nat}
    (u : Fin (r + 1) → F → F) (S : Finset F) :
    (solSet u S).card
      = Nat.card {c : Fin r → F // dd S (u 0) + ∑ i, c i * dd S (u i.succ) = 0} := by
  classical
  unfold solSet
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro c _
  exact Iff.rfl

/-- No joint support: no `(k+1)`-subset on which every generator's divided
difference vanishes together with the centre's. -/
def NoJoint (D : Finset F) (k r : Nat) (u : Fin (r + 1) → F → F) : Prop :=
  ¬ ∃ S ⊆ D, S.card = k + 1 ∧ dd S (u 0) = 0 ∧ ∀ i : Fin r, dd S (u i.succ) = 0

theorem solSet_card_le [Fintype F] {D : Finset F} {k r : Nat} (hr : 1 ≤ r)
    {u : Fin (r + 1) → F → F} (hjoint : NoJoint D k r u)
    {S : Finset F} (hS : S ∈ D.powersetCard (k + 1)) :
    (solSet u S).card ≤ (Fintype.card F) ^ (r - 1) := by
  rw [solSet_card_eq_natCard, sol_card hr]
  by_cases hB : ∀ i : Fin r, dd S (u i.succ) = 0
  · rw [if_pos hB]
    by_cases hA : dd S (u 0) = 0
    · exfalso
      rw [Finset.mem_powersetCard] at hS
      exact hjoint ⟨S, hS.1, hS.2, hA, hB⟩
    · rw [if_neg hA]
      exact Nat.zero_le _
  · rw [if_neg hB]

theorem solSet_card_eq_of_direction [Fintype F] {r : Nat} (hr : 1 ≤ r)
    {u : Fin (r + 1) → F → F} {S : Finset F}
    (hdir : ∃ i : Fin r, dd S (u i.succ) ≠ 0) :
    (solSet u S).card = (Fintype.card F) ^ (r - 1) := by
  rw [solSet_card_eq_natCard, sol_card hr, if_neg]
  push_neg
  exact hdir

/-- Equality classification for the affine-space count bound of merged
#1611, in both directions, at every `n` (in particular `n > k+1`). -/
theorem equality_iff [Fintype F] {D : Finset F} {k r : Nat} (hk : 1 ≤ k)
    (hr : 1 ≤ r) (u : Fin (r + 1) → F → F) :
    (NoJoint D k r u ∧
      Nat.card {c : Fin r → F // Close D k r u c}
        = D.card.choose (k + 1) * (Fintype.card F) ^ (r - 1))
    ↔ ((∀ S ∈ D.powersetCard (k + 1), ∃ i : Fin r, dd S (u i.succ) ≠ 0) ∧
      ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1), S ≠ T →
        ∀ c : Fin r → F, ¬ (EqAt r u S c ∧ EqAt r u T c)) := by
  classical
  set pc := D.powersetCard (k + 1) with hpc
  set closeSet : Finset (Fin r → F) :=
    Finset.univ.filter (fun c => Close D k r u c) with hcloseSet
  have hpc_card : pc.card = D.card.choose (k + 1) := Finset.card_powersetCard _ _
  have hclose_card : closeSet.card
      = Nat.card {c : Fin r → F // Close D k r u c} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbiUnion : closeSet = pc.biUnion (solSet u) := by
    ext c
    simp only [hcloseSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, mem_solSet]
    exact close_iff hk u c
  constructor
  · rintro ⟨hjoint, hcount⟩
    have hle : ∀ S ∈ pc, (solSet u S).card ≤ (Fintype.card F) ^ (r - 1) :=
      fun S hS => solSet_card_le hr hjoint hS
    have hsum_le : ∑ S ∈ pc, (solSet u S).card
        ≤ pc.card * (Fintype.card F) ^ (r - 1) := by
      calc ∑ S ∈ pc, (solSet u S).card
          ≤ ∑ _S ∈ pc, (Fintype.card F) ^ (r - 1) :=
            Finset.sum_le_sum hle
        _ = pc.card * (Fintype.card F) ^ (r - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hunion_le : closeSet.card ≤ ∑ S ∈ pc, (solSet u S).card := by
      rw [hbiUnion]
      exact Finset.card_biUnion_le
    have hclose_eq : closeSet.card
        = pc.card * (Fintype.card F) ^ (r - 1) := by
      rw [hclose_card, hcount, hpc_card]
    have hsum_eq : ∑ S ∈ pc, (solSet u S).card
        = pc.card * (Fintype.card F) ^ (r - 1) :=
      le_antisymm hsum_le (hclose_eq ▸ hunion_le)
    have heach : ∀ S ∈ pc, (solSet u S).card = (Fintype.card F) ^ (r - 1) := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨S0, hS0, hne⟩ := hcon
      have hlt : ∑ S ∈ pc, (solSet u S).card
          < pc.card * (Fintype.card F) ^ (r - 1) := by
        calc ∑ S ∈ pc, (solSet u S).card
            < ∑ _S ∈ pc, (Fintype.card F) ^ (r - 1) :=
              Finset.sum_lt_sum hle ⟨S0, hS0, lt_of_le_of_ne (hle S0 hS0) hne⟩
          _ = pc.card * (Fintype.card F) ^ (r - 1) := by
              rw [Finset.sum_const, smul_eq_mul]
      omega
    constructor
    · intro S hS
      by_contra hdir
      push_neg at hdir
      have hsol0 : (solSet u S).card = 0 := by
        rw [solSet_card_eq_natCard, sol_card hr, if_pos hdir]
        by_cases hA : dd S (u 0) = 0
        · exfalso
          rw [hpc, Finset.mem_powersetCard] at hS
          exact hjoint ⟨S, hS.1, hS.2, hA, hdir⟩
        · rw [if_neg hA]
      rw [heach S hS] at hsol0
      have hpos : 0 < (Fintype.card F) ^ (r - 1) :=
        pow_pos Fintype.card_pos _
      omega
    · intro S hS T hT hne c hc
      -- Counting pairs `(c, S)` with `c` on the hyperplane at `S`.
      have hpairs : ∑ S ∈ pc, (solSet u S).card
          = ∑ c ∈ closeSet, (pc.filter (fun S => EqAt r u S c)).card := by
        have h1 : ∀ S ∈ pc, (solSet u S).card
            = ∑ c ∈ closeSet, if EqAt r u S c then 1 else 0 := by
          intro S hS
          have hsub : solSet u S ⊆ closeSet := by
            intro c hc
            rw [mem_solSet] at hc
            simp only [hcloseSet, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [close_iff hk]
            exact ⟨S, hS, hc⟩
          rw [← Finset.card_filter]
          congr 1
          ext c
          constructor
          · intro h
            rw [mem_solSet] at h
            exact Finset.mem_filter.mpr
              ⟨hsub ((mem_solSet u S c).mpr h), h⟩
          · intro h
            obtain ⟨hc, heq⟩ := Finset.mem_filter.mp h
            exact (mem_solSet u S c).mpr heq
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.card_filter]
      have hcount_ge : ∀ c ∈ closeSet,
          1 ≤ (pc.filter (fun S => EqAt r u S c)).card := by
        intro c hc
        simp only [hcloseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [close_iff hk] at hc
        obtain ⟨S, hS, heq⟩ := hc
        exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, heq⟩⟩
      have hc_close : c ∈ closeSet := by
        simp only [hcloseSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [close_iff hk]
        exact ⟨S, hS, hc.1⟩
      have hcount_c : 2 ≤ (pc.filter (fun S => EqAt r u S c)).card := by
        have hmem : ∀ X ∈ pc, EqAt r u X c →
            X ∈ pc.filter (fun S => EqAt r u S c) :=
          fun X hX heq => Finset.mem_filter.mpr ⟨hX, heq⟩
        exact Finset.one_lt_card.mpr
          ⟨S, hmem S hS hc.1, T, hmem T hT hc.2, hne⟩
      have hsum_ge : closeSet.card + 1
          ≤ ∑ c ∈ closeSet, (pc.filter (fun S => EqAt r u S c)).card := by
        have hsplit := Finset.add_sum_erase closeSet
          (fun c => (pc.filter (fun S => EqAt r u S c)).card) hc_close
        have hdiff : (closeSet.erase c).card
            ≤ ∑ x ∈ closeSet.erase c,
                (pc.filter (fun S => EqAt r u S x)).card := by
          calc (closeSet.erase c).card
              = ∑ _x ∈ closeSet.erase c, 1 := by simp
            _ ≤ ∑ x ∈ closeSet.erase c,
                  (pc.filter (fun S => EqAt r u S x)).card :=
                Finset.sum_le_sum fun x hx =>
                  hcount_ge x (Finset.mem_erase.mp hx).2
        have hcard_diff : (closeSet.erase c).card = closeSet.card - 1 :=
          Finset.card_erase_of_mem hc_close
        have hcard_pos : 0 < closeSet.card := Finset.card_pos.mpr ⟨c, hc_close⟩
        omega
      rw [← hpairs, hsum_eq, ← hclose_eq] at hsum_ge
      omega
  · rintro ⟨hdir, hdisj⟩
    constructor
    · rintro ⟨S, hSD, hcard, _hA, hB⟩
      have hS : S ∈ pc := Finset.mem_powersetCard.mpr ⟨hSD, hcard⟩
      obtain ⟨i, hi⟩ := hdir S hS
      exact hi (hB i)
    · have hcard_biUnion : closeSet.card
          = ∑ S ∈ pc, (solSet u S).card := by
        rw [hbiUnion, Finset.card_biUnion]
        intro S hS T hT hne
        show Disjoint (solSet u S) (solSet u T)
        rw [Finset.disjoint_left]
        intro c hcS hcT
        rw [mem_solSet] at hcS hcT
        exact hdisj S hS T hT hne c ⟨hcS, hcT⟩
      rw [← hclose_card, hcard_biUnion]
      calc ∑ S ∈ pc, (solSet u S).card
          = ∑ _S ∈ pc, (Fintype.card F) ^ (r - 1) :=
            Finset.sum_congr rfl fun S hS =>
              solSet_card_eq_of_direction hr (hdir S hS)
        _ = D.card.choose (k + 1) * (Fintype.card F) ^ (r - 1) := by
            rw [Finset.sum_const, smul_eq_mul, hpc_card]

theorem dd_monomial_k {S : Finset F} {k : Nat} (hS : S.card = k + 1) :
    dd S (fun x => x ^ k) = 1 := by
  have hEq : Lagrange.interpolate S id (fun x => x ^ k) = X ^ k := by
    symm
    apply Lagrange.eq_interpolate_of_eval_eq (fun x => x ^ k)
      (Set.injOn_id (↑S : Set F))
    · rw [degree_X_pow, hS]
      exact_mod_cast Nat.lt_succ_self k
    · intro x _
      simp
  have h := coeff_interpolate_eq_dd hS (fun x => x ^ k)
  rw [hEq, coeff_X_pow] at h
  simpa using h.symm

theorem dd_monomial_k_add_one {S : Finset F} {k : Nat} (hS : S.card = k + 1) :
    dd S (fun x => x ^ (k + 1)) = ∑ x ∈ S, x := by
  have hEq : Lagrange.interpolate S id (fun x => x ^ (k + 1))
      = X ^ (k + 1) - ∏ s ∈ S, (X - C s) := by
    symm
    apply Lagrange.eq_interpolate_of_eval_eq (fun x => x ^ (k + 1))
      (Set.injOn_id (↑S : Set F))
    · have hdeg1 : (X ^ (k + 1) : F[X]).degree = ((k + 1 : Nat) : WithBot Nat) := degree_X_pow _
      have hmonic : (∏ s ∈ S, (X - C s)).Monic :=
        monic_prod_of_monic _ _ fun s _ => monic_X_sub_C s
      have hdeg2 : (∏ s ∈ S, (X - C s)).degree
          = ((k + 1 : Nat) : WithBot Nat) := by
        rw [degree_eq_natDegree hmonic.ne_zero, natDegree_prod_of_monic]
        · simp [hS]
        · intro s _
          exact monic_X_sub_C s
      have hlead1 : (X ^ (k + 1) : F[X]).leadingCoeff = 1 := by
        rw [leadingCoeff, natDegree_X_pow, coeff_X_pow]
        simp
      have hlt : (X ^ (k + 1) - ∏ s ∈ S, (X - C s)).degree
          < ((k + 1 : Nat) : WithBot Nat) := by
        have h := degree_sub_lt_left (p := X ^ (k + 1))
          (q := ∏ s ∈ S, (X - C s)) (by rw [hdeg1, hdeg2])
          (pow_ne_zero _ X_ne_zero) (by rw [hlead1, hmonic.leadingCoeff])
        rwa [hdeg1] at h
      calc (X ^ (k + 1) - ∏ s ∈ S, (X - C s)).degree
          < ((k + 1 : Nat) : WithBot Nat) := hlt
        _ = (S.card : WithBot Nat) := by rw [hS]
    · intro x hx
      simp only [eval_sub, eval_pow, eval_X, eval_prod, eval_sub, eval_C]
      have hprod : ∏ s ∈ S, (id x - s) = 0 :=
        Finset.prod_eq_zero hx (sub_self (id x))
      rw [hprod, sub_zero]
      rfl
  have h := coeff_interpolate_eq_dd hS (fun x => x ^ (k + 1))
  rw [hEq] at h
  have hcoeff : (X ^ (k + 1) - ∏ s ∈ S, (X - C s) : F[X]).coeff k
      = ∑ x ∈ S, x := by
    rw [coeff_sub, coeff_X_pow]
    have hne : ¬ k = k + 1 := by omega
    rw [if_neg hne, zero_sub]
    have hprod := prod_X_sub_C_coeff_card_pred S (fun s => s)
      (by rw [hS]; omega)
    rw [hS] at hprod
    simp only [Nat.add_sub_cancel] at hprod
    rw [hprod]
    simp
  rw [hcoeff] at h
  exact h.symm

theorem dd_zero {S : Finset F} : dd S (fun _ => (0 : F)) = 0 := by
  unfold dd
  simp

theorem sum_range_two_pow (n : Nat) :
    (∑ i ∈ range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem finset_eq_of_sum_two_pow_eq {I J : Finset Nat}
    (h : ∑ i ∈ I, 2 ^ i = ∑ i ∈ J, 2 ^ i) : I = J := by
  have hsort : ∀ A : Finset Nat,
      Nat.bitIndices (∑ i ∈ A, 2 ^ i) = A.sort (· ≤ ·) := by
    intro A
    have hsum : ((A.sort (· ≤ ·)).map (fun i => 2 ^ i)).sum
        = ∑ i ∈ A, 2 ^ i := by
      have h1 : (((A.sort (· ≤ ·)).map (fun i => 2 ^ i) : List Nat)
            : Multiset Nat)
          = A.val.map (fun i => 2 ^ i) := by
        rw [← Multiset.map_coe, Finset.sort_eq]
      exact congrArg Multiset.sum h1
    rw [← hsum]
    exact Nat.bitIndices_sum_map_two_pow
      ((Finset.pairwise_sort A (· ≤ ·)).sortedLE.sortedLT_of_nodup
        (Finset.sort_nodup _ _))
  have hlist : I.sort (· ≤ ·) = J.sort (· ≤ ·) := by
    rw [← hsort I, ← hsort J, h]
  ext a
  rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·), hlist]

/-- Sharpness of the affine-space count bound at every length, including
every `n > k+1`: the powers-of-two domain over a large prime field, with
centre `x^(k+1)` and direction `x^k`, attains the bound with pairwise
disjoint support hyperplanes. -/
theorem sharpness (n k r : Nat) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hn : k + 1 ≤ n) :
    ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (_ : Fintype F)
      (D : Finset F),
      D.card = n ∧
      ∃ u : Fin (r + 1) → F → F,
        NoJoint D k r u ∧
        Nat.card {c : Fin r → F // Close D k r u c}
          = n.choose (k + 1) * (Fintype.card F) ^ (r - 1) ∧
        ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1), S ≠ T →
          ∀ c : Fin r → F, ¬ (EqAt r u S c ∧ EqAt r u T c) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 ^ n + 1)
  have hp_gt : 2 ^ n < p := by omega
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  classical
  set D : Finset (ZMod p) :=
    (range n).image (fun i => ((2 ^ i : Nat) : ZMod p)) with hD
  have hinj : Set.InjOn (fun i => ((2 ^ i : Nat) : ZMod p)) (range n) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only at hij
    rw [ZMod.natCast_eq_natCast_iff] at hij
    have hlt : ∀ a < n, 2 ^ a < p := by
      intro a ha
      exact lt_trans (Nat.pow_lt_pow_right (by norm_num) ha) hp_gt
    have heq : 2 ^ i = 2 ^ j :=
      hij.eq_of_lt_of_lt (hlt i hi) (hlt j hj)
    exact Nat.pow_right_injective (le_refl 2) heq
  have hDcard : D.card = n := by
    rw [hD, Finset.card_image_of_injOn hinj, Finset.card_range]
  set u : Fin (r + 1) → ZMod p → ZMod p :=
    fun j x => if j.val = 0 then x ^ (k + 1)
      else if j.val = 1 then x ^ k else 0 with hu
  have hu0 : u 0 = fun x => x ^ (k + 1) := by
    funext x
    simp [hu]
  have hugen : ∀ i : Fin r, u i.succ
      = if i.val = 0 then (fun x => x ^ k) else (fun _ => 0) := by
    intro i
    funext x
    by_cases hi : i.val = 0 <;> simp [hu, hi]
  have hdir : ∀ S ∈ D.powersetCard (k + 1),
      ∃ i : Fin r, dd S (u i.succ) ≠ 0 := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨⟨0, hr⟩, ?_⟩
    rw [hugen]
    simp [dd_monomial_k hS.2]
  have heq_form : ∀ (S : Finset (ZMod p)), S.card = k + 1 →
      ∀ c : Fin r → ZMod p,
        EqAt r u S c ↔ c ⟨0, hr⟩ = -∑ x ∈ S, x := by
    intro S hcard c
    unfold EqAt
    rw [hu0, dd_monomial_k_add_one hcard]
    have hsum : ∑ i : Fin r, c i * dd S (u i.succ) = c ⟨0, hr⟩ := by
      rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
      · rw [hugen]
        simp [dd_monomial_k hcard]
      · intro i _ hi
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        rw [hugen]
        simp [hi0, dd_zero]
      · intro h
        exact absurd (Finset.mem_univ (⟨0, hr⟩ : Fin r)) h
    rw [hsum]
    constructor
    · intro h
      have := congrArg (fun y => y - ∑ x ∈ S, x) h
      simpa [add_comm] using this
    · intro h
      rw [h]
      simp [add_comm]
  have hsubset_sum_inj : ∀ S T : Finset (ZMod p), S ⊆ D → T ⊆ D →
      (∑ x ∈ S, x) = ∑ x ∈ T, x → S = T := by
    intro S T hS hT hsum
    set I := (range n).filter (fun i => ((2 ^ i : Nat) : ZMod p) ∈ S) with hI
    set J := (range n).filter (fun i => ((2 ^ i : Nat) : ZMod p) ∈ T) with hJ
    have himage : ∀ (A : Finset (ZMod p)), A ⊆ D →
        A = ((range n).filter
          (fun i => ((2 ^ i : Nat) : ZMod p) ∈ A)).image
            (fun i => ((2 ^ i : Nat) : ZMod p)) := by
      intro A hA
      ext x
      constructor
      · intro hx
        have hxD := hA hx
        rw [hD, Finset.mem_image] at hxD
        obtain ⟨i, hi, rfl⟩ := hxD
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨hi, hx⟩, rfl⟩
      · intro hx
        rw [Finset.mem_image] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact (Finset.mem_filter.mp hi).2
    have hsum_nat : ∀ (A : Finset (ZMod p)), A ⊆ D →
        (∑ x ∈ A, x)
          = (((∑ i ∈ (range n).filter
              (fun i => ((2 ^ i : Nat) : ZMod p) ∈ A), 2 ^ i) : Nat)
            : ZMod p) := by
      intro A hA
      conv_lhs => rw [himage A hA]
      rw [Finset.sum_image (fun i hi j hj hij =>
        hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1) hij)]
      rw [Nat.cast_sum]
    rw [hsum_nat S hS, hsum_nat T hT, ZMod.natCast_eq_natCast_iff] at hsum
    have hbound : ∀ A : Finset Nat, A ⊆ range n →
        (∑ i ∈ A, 2 ^ i) < p := by
      intro A hA
      have hle : ∑ i ∈ A, 2 ^ i ≤ ∑ i ∈ range n, 2 ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hA
          (fun i _ _ => Nat.zero_le _)
      have hgeom := sum_range_two_pow n
      omega
    have hI_sub : I ⊆ range n := Finset.filter_subset _ _
    have hJ_sub : J ⊆ range n := Finset.filter_subset _ _
    have hnat_eq : ∑ i ∈ I, 2 ^ i = ∑ i ∈ J, 2 ^ i :=
      hsum.eq_of_lt_of_lt (hbound I hI_sub) (hbound J hJ_sub)
    have hIJ : I = J := finset_eq_of_sum_two_pow_eq hnat_eq
    rw [himage S hS, himage T hT, ← hI, ← hJ, hIJ]
  have hdisj : ∀ S ∈ D.powersetCard (k + 1),
      ∀ T ∈ D.powersetCard (k + 1), S ≠ T →
      ∀ c : Fin r → ZMod p, ¬ (EqAt r u S c ∧ EqAt r u T c) := by
    intro S hS T hT hne c hc
    rw [Finset.mem_powersetCard] at hS hT
    rw [heq_form S hS.2 c] at hc
    rw [heq_form T hT.2 c] at hc
    have hsum : (∑ x ∈ S, x) = ∑ x ∈ T, x := by
      have h := hc.1.symm.trans hc.2
      exact neg_injective h
    exact hne (hsubset_sum_inj S T hS.1 hT.1 hsum)
  have hiff := (equality_iff (F := ZMod p) hk hr u).mpr ⟨hdir, hdisj⟩
  refine ⟨ZMod p, inferInstance, inferInstance, inferInstance, D, hDcard, u,
    hiff.1, ?_, hdisj⟩
  rw [hiff.2, hDcard]


theorem noJoint_iff_coeff {D : Finset F} {k r : Nat}
    {u : Fin (r + 1) → F → F} :
    NoJoint D k r u ↔
      ¬ ∃ S ⊆ D, S.card = k + 1 ∧
        (Lagrange.interpolate S id (u 0)).coeff k = 0 ∧
        ∀ i : Fin r, (Lagrange.interpolate S id (u i.succ)).coeff k = 0 := by
  unfold NoJoint
  constructor
  · intro h hcon
    obtain ⟨S, hSD, hcard, h0, hi⟩ := hcon
    exact h ⟨S, hSD, hcard,
      by rw [← coeff_interpolate_eq_dd hcard]; exact h0,
      fun i => by rw [← coeff_interpolate_eq_dd hcard]; exact hi i⟩
  · intro h hcon
    obtain ⟨S, hSD, hcard, h0, hi⟩ := hcon
    exact h ⟨S, hSD, hcard,
      by rw [coeff_interpolate_eq_dd hcard]; exact h0,
      fun i => by rw [coeff_interpolate_eq_dd hcard]; exact hi i⟩

theorem eqAt_iff_coeff {k r : Nat} {u : Fin (r + 1) → F → F}
    {S : Finset F} (hS : S.card = k + 1) (c : Fin r → F) :
    EqAt r u S c ↔
      (Lagrange.interpolate S id (u 0)).coeff k
        + ∑ i, c i * (Lagrange.interpolate S id (u i.succ)).coeff k = 0 := by
  unfold EqAt
  simp only [coeff_interpolate_eq_dd hS]

/-- Exact frontier: equality classification for the affine-space
agreement-(k+1) count bound at every length, and sharpness of the bound
for every `n ≥ k+1` (in particular every `n > k+1`, the case left open by
merged #1611). -/
theorem result :
    (∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
      (D : Finset F) (k r : Nat), 1 ≤ k → 1 ≤ r →
      ∀ u : Fin (r + 1) → F → F,
        ((¬ ∃ S ⊆ D, S.card = k + 1 ∧ (Lagrange.interpolate S id (u 0)).coeff k = 0 ∧ ∀ i : Fin r, (Lagrange.interpolate S id (u i.succ)).coeff k = 0) ∧
          Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
            = D.card.choose (k + 1) * (Fintype.card F) ^ (r - 1))
        ↔ ((∀ S ∈ D.powersetCard (k + 1),
              ∃ i : Fin r, (Lagrange.interpolate S id (u i.succ)).coeff k ≠ 0) ∧
          ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1),
            S ≠ T → ∀ c : Fin r → F,
              ¬ (((Lagrange.interpolate S id (u 0)).coeff k + ∑ i, c i * (Lagrange.interpolate S id (u i.succ)).coeff k = 0) ∧ ((Lagrange.interpolate T id (u 0)).coeff k + ∑ i, c i * (Lagrange.interpolate T id (u i.succ)).coeff k = 0)))) ∧
    (∀ n k r : Nat, 1 ≤ k → 1 ≤ r → k + 1 ≤ n →
      ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (_ : Fintype F)
        (D : Finset F),
        D.card = n ∧
        ∃ u : Fin (r + 1) → F → F,
          (¬ ∃ S ⊆ D, S.card = k + 1 ∧ (Lagrange.interpolate S id (u 0)).coeff k = 0 ∧ ∀ i : Fin r, (Lagrange.interpolate S id (u i.succ)).coeff k = 0) ∧
          Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
            = n.choose (k + 1) * (Fintype.card F) ^ (r - 1) ∧
          ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1),
            S ≠ T → ∀ c : Fin r → F,
              ¬ (((Lagrange.interpolate S id (u 0)).coeff k + ∑ i, c i * (Lagrange.interpolate S id (u i.succ)).coeff k = 0) ∧ ((Lagrange.interpolate T id (u 0)).coeff k + ∑ i, c i * (Lagrange.interpolate T id (u i.succ)).coeff k = 0))) := by
  refine ⟨?_, ?_⟩
  · intro F _ _ _ D k r hk hr u
    have hiff := equality_iff (F := F) (D := D) hk hr u
    constructor
    · rintro ⟨hjoint, hcount⟩
      obtain ⟨hdir, hdisj⟩ := hiff.mp ⟨noJoint_iff_coeff.mpr hjoint, hcount⟩
      refine ⟨fun S hS => ?_, fun S hS T hT hne c hc => ?_⟩
      · obtain ⟨i, hi⟩ := hdir S hS
        refine ⟨i, ?_⟩
        rw [coeff_interpolate_eq_dd (Finset.mem_powersetCard.mp hS).2]
        exact hi
      · exact hdisj S hS T hT hne c
          ⟨(eqAt_iff_coeff (Finset.mem_powersetCard.mp hS).2 c).mpr hc.1,
           (eqAt_iff_coeff (Finset.mem_powersetCard.mp hT).2 c).mpr hc.2⟩
    · rintro ⟨hdir, hdisj⟩
      have hdir' : ∀ S ∈ D.powersetCard (k + 1),
          ∃ i : Fin r, dd S (u i.succ) ≠ 0 := by
        intro S hS
        obtain ⟨i, hi⟩ := hdir S hS
        refine ⟨i, ?_⟩
        rw [← coeff_interpolate_eq_dd (Finset.mem_powersetCard.mp hS).2]
        exact hi
      have hdisj' : ∀ S ∈ D.powersetCard (k + 1),
          ∀ T ∈ D.powersetCard (k + 1), S ≠ T →
          ∀ c : Fin r → F, ¬ (EqAt r u S c ∧ EqAt r u T c) := by
        intro S hS T hT hne c hc
        exact hdisj S hS T hT hne c
          ⟨(eqAt_iff_coeff (Finset.mem_powersetCard.mp hS).2 c).mp hc.1,
           (eqAt_iff_coeff (Finset.mem_powersetCard.mp hT).2 c).mp hc.2⟩
      obtain ⟨hjoint, hcount⟩ := hiff.mpr ⟨hdir', hdisj'⟩
      exact ⟨noJoint_iff_coeff.mp hjoint, hcount⟩
  · intro n k r hk hr hn
    obtain ⟨F, hField, hDec, hFin, D, hDcard, u, hjoint, hcount, hdisj⟩ :=
      sharpness n k r hk hr hn
    letI := hField
    letI := hDec
    letI := hFin
    refine ⟨F, hField, hDec, hFin, D, hDcard, u,
      noJoint_iff_coeff.mp hjoint, hcount, ?_⟩
    intro S hS T hT hne c hc
    exact hdisj S hS T hT hne c
      ⟨(eqAt_iff_coeff (Finset.mem_powersetCard.mp hS).2 c).mpr hc.1,
       (eqAt_iff_coeff (Finset.mem_powersetCard.mp hT).2 c).mpr hc.2⟩

end Contribution

#print axioms Contribution.result

open Lean in
partial def canonSize : Expr -> Nat
  | .app f a => 7 + canonSize f + canonSize a
  | .lam _ t b _ => 10 + canonSize t + canonSize b
  | .forallE _ t b _ => 10 + canonSize t + canonSize b
  | .letE _ t v b _ => 8 + canonSize t + canonSize v + canonSize b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort l => 8
  | .lit (.natVal n) => (toString n).length
  | .lit (.strVal s) => s.length + 2
  | .proj n i e => 8 + n.toString.length + (toString i).length + canonSize e
  | .mdata _ e => canonSize e
  | _ => 4
open Lean Elab Command in
elab "#canon_size" n:ident : command => do
  let env <- getEnv
  match env.find? n.getId with
  | some info => logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
  | none => logError m!"not found {n.getId}"
#canon_size Contribution.result

theorem testCoeff : ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
    (S : Finset F) (k r : Nat) (u : Fin (r + 1) → F → F),
    (Lagrange.interpolate S id (u 0)).coeff k = 0 := by sorry
theorem testDD : ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
    (S : Finset F) (k r : Nat) (u : Fin (r + 1) → F → F),
    (∑ x ∈ S, (u 0) x * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0 := by sorry
theorem testClose : ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
    (D : Finset F) (k r : Nat) (u : Fin (r + 1) → F → F),
    Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
      = D.card.choose (k + 1) * (Fintype.card F) ^ (r - 1) := by sorry
theorem testEqAt : ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
    (S T : Finset F) (k r : Nat) (u : Fin (r + 1) → F → F) (c : Fin r → F),
    ¬ (((Lagrange.interpolate S id (u 0)).coeff k + ∑ i, c i * (Lagrange.interpolate S id (u i.succ)).coeff k = 0) ∧ ((Lagrange.interpolate T id (u 0)).coeff k + ∑ i, c i * (Lagrange.interpolate T id (u i.succ)).coeff k = 0)) := by sorry
#canon_size testCoeff
#canon_size testDD
#canon_size testClose
#canon_size testEqAt
