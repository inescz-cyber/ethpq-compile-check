import Statement.LeanSphincs
import Mathlib.Tactic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

namespace Contribution

open Finset

/-- Alternating sum over the powerset: `1` on the empty set, `0` else.
This is the inclusion-exclusion indicator. -/
private theorem alt_sum_powerset {α : Type*} [DecidableEq α] (V : Finset α) :
    ∑ S ∈ V.powerset, (-1 : ℤ) ^ S.card = if V = ∅ then 1 else 0 := by
  have h := Finset.prod_add (fun _ : α => (-1 : ℤ)) (fun _ : α => (1 : ℤ)) V
  simp only [Finset.prod_const, Finset.prod_const_one, mul_one, one_pow] at h
  by_cases hV : V = ∅
  · simp [hV]
  · rw [if_neg hV]
    have hcard : 0 < V.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hV)
    have hprod : ((-1 : ℤ) + 1) ^ V.card = 0 := by
      rw [show ((-1 : ℤ) + 1) = 0 by norm_num, zero_pow (by omega : V.card ≠ 0)]
    rw [hprod] at h
    exact h.symm

/-- Cardinality of the antidiagonal tuple finset (stars and bars), via the
finsupp antidiagonal cardinality formula. -/
private theorem card_antidiagonalTuple (n T : ℕ) :
    (Finset.Nat.antidiagonalTuple n T).card = (n + T - 1).choose T := by
  have hbij : (Finset.Nat.antidiagonalTuple n T).card =
      ((Finset.univ : Finset (Fin n)).finsuppAntidiag T).card := by
    apply Finset.card_bij (fun x _ => Finsupp.equivFunOnFinite.symm x)
    · intro x hx
      rw [Finset.Nat.mem_antidiagonalTuple] at hx
      rw [Finset.mem_finsuppAntidiag]
      constructor
      · show ∑ i, (Finsupp.equivFunOnFinite.symm x) i = T
        exact hx
      · intro i _
        exact Finset.mem_univ i
    · intro x _ y _ hxy
      exact Finsupp.equivFunOnFinite.symm.injective hxy
    · intro f hf
      refine ⟨fun i => f i, ?_, ?_⟩
      · rw [Finset.Nat.mem_antidiagonalTuple]
        rw [Finset.mem_finsuppAntidiag] at hf
        rw [← hf.1]
      · ext i
        simp [Finsupp.equivFunOnFinite]
  rw [hbij, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp

/-- Shifted antidiagonal count: tuples of sum `T` exceeding caps on `S`. -/
private theorem card_antidiagonalTuple_exceed {n : ℕ} (cap : Fin n → ℕ)
    (S : Finset (Fin n)) (T : ℕ) :
    ((Finset.Nat.antidiagonalTuple n T).filter
        (fun x => ∀ i ∈ S, cap i < x i)).card =
      if ∑ i ∈ S, (cap i + 1) ≤ T then
        (n + (T - ∑ i ∈ S, (cap i + 1)) - 1).choose (T - ∑ i ∈ S, (cap i + 1))
      else 0 := by
  set d : Fin n → ℕ := fun i => if i ∈ S then cap i + 1 else 0 with hd
  have hdsum : ∑ i, d i = ∑ i ∈ S, (cap i + 1) := by
    simp only [hd]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  by_cases hle : ∑ i ∈ S, (cap i + 1) ≤ T
  · rw [if_pos hle, ← card_antidiagonalTuple n (T - ∑ i ∈ S, (cap i + 1))]
    apply Finset.card_bij (fun x _ => fun i => x i - d i)
    · intro x hx
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hx
      rw [Finset.Nat.mem_antidiagonalTuple]
      have hpoint : ∀ i : Fin n, d i ≤ x i := by
        intro i
        by_cases hi : i ∈ S
        · simp only [hd, hi, if_true]
          exact hx.2 i hi
        · simp only [hd, hi, if_false]
          exact Nat.zero_le _
      rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hpoint i), hx.1, hdsum]
    · intro x hx y hy hxy
      rw [Finset.mem_filter] at hx hy
      funext i
      have hi := congrFun hxy i
      by_cases hiS : i ∈ S
      · have hxi : d i ≤ x i := by
          simp [hd, hiS]; exact hx.2 i hiS
        have hyi : d i ≤ y i := by
          simp [hd, hiS]; exact hy.2 i hiS
        omega
      · simp only [hd, hiS, if_false, Nat.sub_zero] at hi
        exact hi
    · intro y hy
      rw [Finset.Nat.mem_antidiagonalTuple] at hy
      refine ⟨fun i => y i + d i, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
        constructor
        · rw [Finset.sum_add_distrib, hy, hdsum]
          omega
        · intro i hi
          simp only [hd, hi, if_true]
          omega
      · funext i
        simp
  · rw [if_neg hle]
    rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
    intro x hx hcond
    rw [Finset.Nat.mem_antidiagonalTuple] at hx
    apply hle
    calc ∑ i ∈ S, (cap i + 1) ≤ ∑ i ∈ S, x i :=
          Finset.sum_le_sum (fun i hi => hcond i hi)
      _ ≤ ∑ i, x i := Finset.sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le _)
      _ = T := hx

/-- Generic inclusion-exclusion count of capped compositions. -/
private theorem capped_count_ie {n : ℕ} (cap : Fin n → ℕ) (T : ℕ) :
    (((Finset.Nat.antidiagonalTuple n T).filter
        (fun x => ∀ i, x i ≤ cap i)).card : ℤ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ S.card *
          (if ∑ i ∈ S, (cap i + 1) ≤ T then
            ((n + (T - ∑ i ∈ S, (cap i + 1)) - 1).choose
              (T - ∑ i ∈ S, (cap i + 1)) : ℤ)
          else 0) := by
  classical
  set A := Finset.Nat.antidiagonalTuple n T with hA
  set viol : (Fin n → ℕ) → Finset (Fin n) :=
    fun x => Finset.univ.filter (fun i => cap i < x i) with hviol
  have hcard : ((A.filter (fun x => ∀ i, x i ≤ cap i)).card : ℤ) =
      ∑ x ∈ A, ∑ S ∈ (viol x).powerset, (-1 : ℤ) ^ S.card := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    rw [alt_sum_powerset]
    by_cases hcap : ∀ i, x i ≤ cap i
    · have hv : viol x = ∅ := by
        show Finset.univ.filter (fun i => cap i < x i) = ∅
        rw [Finset.filter_false_of_mem]
        intro i _ hi
        exact absurd (hcap i) (not_le.mpr hi)
      simp [hcap, hv]
    · have hv : viol x ≠ ∅ := by
        push_neg at hcap
        obtain ⟨i, hi⟩ := hcap
        show Finset.univ.filter (fun i => cap i < x i) ≠ ∅
        exact Finset.nonempty_iff_ne_empty.mp
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      simp [hcap, hv]
  rw [hcard]
  have hswap : ∑ x ∈ A, ∑ S ∈ (viol x).powerset, (-1 : ℤ) ^ S.card =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ S.card *
          ((A.filter (fun x => ∀ i ∈ S, cap i < x i)).card : ℤ) := by
    have step1 : ∀ x : Fin n → ℕ,
        ∑ S ∈ (viol x).powerset, (-1 : ℤ) ^ S.card =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            if S ⊆ viol x then (-1 : ℤ) ^ S.card else 0 := by
      intro x
      symm
      calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            (if S ⊆ viol x then (-1 : ℤ) ^ S.card else 0)
          = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            (if S ∈ (viol x).powerset then (-1 : ℤ) ^ S.card else 0) := by
            apply Finset.sum_congr rfl
            intro S _
            simp [Finset.mem_powerset]
        _ = ∑ S ∈ (viol x).powerset, (-1 : ℤ) ^ S.card := by
            rw [Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr
                (Finset.powerset_mono.mpr (Finset.subset_univ _))]
    rw [Finset.sum_congr rfl (fun x _ => step1 x), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    have hcond : ∀ x : Fin n → ℕ,
        (S ⊆ viol x) ↔ (∀ i ∈ S, cap i < x i) := by
      intro x
      constructor
      · intro h i hi
        have := h hi
        rw [hviol, Finset.mem_filter] at this
        exact this.2
      · intro h i hi
        rw [hviol, Finset.mem_filter]
        exact ⟨Finset.mem_univ i, h i hi⟩
    calc ∑ x ∈ A, (if S ⊆ viol x then (-1 : ℤ) ^ S.card else 0)
        = ∑ x ∈ A, (if ∀ i ∈ S, cap i < x i then (-1 : ℤ) ^ S.card
            else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hc : ∀ i ∈ S, cap i < x i <;> simp [hc, hcond x]
      _ = ∑ _x ∈ A.filter (fun x => ∀ i ∈ S, cap i < x i),
            (-1 : ℤ) ^ S.card := (Finset.sum_filter _ _).symm
      _ = (-1 : ℤ) ^ S.card *
            ((A.filter (fun x => ∀ i ∈ S, cap i < x i)).card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro S _
  rw [card_antidiagonalTuple_exceed cap S T]
  by_cases hle : ∑ i ∈ S, (cap i + 1) ≤ T <;> simp [hle]

/-- Splitting a powerset sum over a disjoint union. -/
private theorem sum_powerset_union {α : Type*} [DecidableEq α]
    (A B : Finset α) (hdisj : Disjoint A B) (F : Finset α → ℤ) :
    ∑ S ∈ (A ∪ B).powerset, F S =
      ∑ S₀ ∈ A.powerset, ∑ S₁ ∈ B.powerset, F (S₀ ∪ S₁) := by
  symm
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun p _ => p.1 ∪ p.2)
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    rw [Finset.mem_powerset]
    exact Finset.union_subset_union hp.1 hp.2
  · intro p hp q hq hpq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp hq
    have hA : p.1 = q.1 := by
      ext i
      constructor
      · intro hi
        have hi' : i ∈ p.1 ∪ p.2 := Finset.mem_union_left _ hi
        rw [hpq] at hi'
        rcases Finset.mem_union.mp hi' with h | h
        · exact h
        · exfalso
          exact Finset.disjoint_left.mp hdisj (hp.1 hi) (hq.2 h)
      · intro hi
        have hi' : i ∈ q.1 ∪ q.2 := Finset.mem_union_left _ hi
        rw [← hpq] at hi'
        rcases Finset.mem_union.mp hi' with h | h
        · exact h
        · exfalso
          exact Finset.disjoint_left.mp hdisj (hq.1 hi) (hp.2 h)
    have hB : p.2 = q.2 := by
      ext i
      constructor
      · intro hi
        have hi' : i ∈ p.1 ∪ p.2 := Finset.mem_union_right _ hi
        rw [hpq] at hi'
        rcases Finset.mem_union.mp hi' with h | h
        · exfalso
          exact Finset.disjoint_left.mp hdisj (hq.1 h) (hp.2 hi)
        · exact h
      · intro hi
        have hi' : i ∈ q.1 ∪ q.2 := Finset.mem_union_right _ hi
        rw [← hpq] at hi'
        rcases Finset.mem_union.mp hi' with h | h
        · exfalso
          exact Finset.disjoint_left.mp hdisj (hp.1 h) (hq.2 hi)
        · exact h
    exact Prod.ext hA hB
  · intro S hS
    rw [Finset.mem_powerset] at hS
    refine ⟨(S ∩ A, S ∩ B), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · ext i
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hi, -⟩ | ⟨hi, -⟩) <;> exact hi
      · intro hi
        have := hS hi
        rcases Finset.mem_union.mp this with h | h
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, h⟩
  · intro p _
    rfl

/-- Grouping a powerset sum by subset cardinality. -/
private theorem sum_powerset_card {α : Type*} [DecidableEq α]
    (A : Finset α) (H : ℕ → ℤ) :
    ∑ S ∈ A.powerset, H S.card =
      ∑ j ∈ Finset.range (A.card + 1), (A.card.choose j : ℤ) * H j := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun S : Finset α => S.card)
    (t := Finset.range (A.card + 1)) (s := A.powerset)
    (f := fun S => H S.card)]
  · apply Finset.sum_congr rfl
    intro j _
    calc ∑ S ∈ A.powerset.filter (fun S => S.card = j), H S.card
        = ∑ _S ∈ A.powerset.filter (fun S => S.card = j), H j := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [Finset.mem_filter] at hS
          rw [hS.2]
      _ = (A.card.choose j : ℤ) * H j := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hset : (A.powerset.filter (fun S => S.card = j)) =
              Finset.powersetCard j A := by
            ext S
            simp [Finset.mem_powersetCard, Finset.mem_powerset]
          rw [hset, Finset.card_powersetCard]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_card hS)


private theorem term_grouped (z : Fin 64 → ℕ) (hz3 : ∀ i, z i ≤ 3)
    (S : Finset (Fin 64)) :
    (-1 : ℤ) ^ S.card *
        (if ∑ i ∈ S, (min (HashSig.chainLength - 1) (z i + 1) + 1) ≤ 128 then
          ((64 + (128 - ∑ i ∈ S,
              (min (HashSig.chainLength - 1) (z i + 1) + 1)) - 1).choose
            (128 - ∑ i ∈ S,
              (min (HashSig.chainLength - 1) (z i + 1) + 1)) : ℤ)
        else 0) =
      (-1 : ℤ) ^ ((S ∩ Finset.univ.filter (fun i => z i = 0)).card + (S ∩ Finset.univ.filter (fun i => z i = 1)).card + (S ∩ Finset.univ.filter (fun i => z i = 2)).card +
          (S ∩ Finset.univ.filter (fun i => z i = 3)).card) *
        (if 2 * (S ∩ Finset.univ.filter (fun i => z i = 0)).card + 3 * (S ∩ Finset.univ.filter (fun i => z i = 1)).card +
            4 * (S ∩ Finset.univ.filter (fun i => z i = 2)).card + 4 * (S ∩ Finset.univ.filter (fun i => z i = 3)).card ≤ 128 then
          ((191 - (2 * (S ∩ Finset.univ.filter (fun i => z i = 0)).card + 3 * (S ∩ Finset.univ.filter (fun i => z i = 1)).card +
              4 * (S ∩ Finset.univ.filter (fun i => z i = 2)).card + 4 * (S ∩ Finset.univ.filter (fun i => z i = 3)).card)).choose 63 : ℤ)
        else 0) := by
  classical
  have hchain : HashSig.chainLength - 1 = 3 := rfl
  set A : ℕ → Finset (Fin 64) := fun d => Finset.univ.filter (fun i => z i = d)
    with hA
  have hdisj : ∀ a b : ℕ, a ≠ b → Disjoint (A a) (A b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hab (hi.symm.trans hj)
  show (-1 : ℤ) ^ S.card *
        (if ∑ i ∈ S, (min (HashSig.chainLength - 1) (z i + 1) + 1) ≤ 128 then
          ((64 + (128 - ∑ i ∈ S,
              (min (HashSig.chainLength - 1) (z i + 1) + 1)) - 1).choose
            (128 - ∑ i ∈ S,
              (min (HashSig.chainLength - 1) (z i + 1) + 1)) : ℤ)
        else 0) =
      (-1 : ℤ) ^ ((S ∩ A 0).card + (S ∩ A 1).card + (S ∩ A 2).card +
          (S ∩ A 3).card) *
        (if 2 * (S ∩ A 0).card + 3 * (S ∩ A 1).card +
            4 * (S ∩ A 2).card + 4 * (S ∩ A 3).card ≤ 128 then
          ((191 - (2 * (S ∩ A 0).card + 3 * (S ∩ A 1).card +
              4 * (S ∩ A 2).card + 4 * (S ∩ A 3).card)).choose 63 : ℤ)
        else 0)
  have hSsplit : S = (S ∩ A 0) ∪ ((S ∩ A 1) ∪ ((S ∩ A 2) ∪ (S ∩ A 3))) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hi
      have hi3 := hz3 i
      by_cases h0 : z i = 0
      · exact Or.inl ⟨hi, by simp [hA, h0]⟩
      · by_cases h1 : z i = 1
        · exact Or.inr (Or.inl ⟨hi, by simp [hA, h1]⟩)
        · by_cases h2 : z i = 2
          · exact Or.inr (Or.inr (Or.inl ⟨hi, by simp [hA, h2]⟩))
          · have h3 : z i = 3 := by omega
            exact Or.inr (Or.inr (Or.inr ⟨hi, by simp [hA, h3]⟩))
    · rintro (⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩) <;> exact hi
  have hdisjS : ∀ a b : ℕ, a ≠ b → Disjoint (S ∩ A a) (S ∩ A b) := by
    intro a b hab
    exact Finset.disjoint_of_subset_right Finset.inter_subset_right
      (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (hdisj a b hab))
  have hdisjSU : ∀ {a : ℕ} {B C : Finset (Fin 64)},
      Disjoint (S ∩ A a) B → Disjoint (S ∩ A a) C →
      Disjoint (S ∩ A a) (B ∪ C) := by
    intro a B C hB hC
    rw [Finset.disjoint_left] at hB hC ⊢
    intro i hi hj
    rcases Finset.mem_union.mp hj with h | h
    · exact hB hi h
    · exact hC hi h
  have hd23 := hdisjS 2 3 (by norm_num)
  have hd1 : Disjoint (S ∩ A 1) ((S ∩ A 2) ∪ (S ∩ A 3)) :=
    hdisjSU (hdisjS 1 2 (by norm_num)) (hdisjS 1 3 (by norm_num))
  have hd0 : Disjoint (S ∩ A 0)
      ((S ∩ A 1) ∪ ((S ∩ A 2) ∪ (S ∩ A 3))) :=
    hdisjSU (hdisjS 0 1 (by norm_num))
      (hdisjSU (hdisjS 0 2 (by norm_num)) (hdisjS 0 3 (by norm_num)))
  have hcardS : S.card = (S ∩ A 0).card + (S ∩ A 1).card +
      (S ∩ A 2).card + (S ∩ A 3).card := by
    conv_lhs => rw [hSsplit]
    rw [Finset.card_union_of_disjoint hd0,
      Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd23]
    ring
  have hshift : ∑ i ∈ S, (min (HashSig.chainLength - 1) (z i + 1) + 1) =
      2 * (S ∩ A 0).card + 3 * (S ∩ A 1).card +
        4 * (S ∩ A 2).card + 4 * (S ∩ A 3).card := by
    have hclass : ∀ d w : ℕ, (∀ i ∈ S ∩ A d,
        min (HashSig.chainLength - 1) (z i + 1) + 1 = w) →
        ∑ i ∈ S ∩ A d, (min (HashSig.chainLength - 1) (z i + 1) + 1) =
          w * (S ∩ A d).card := by
      intro d w hw
      rw [Finset.sum_congr rfl hw, Finset.sum_const, smul_eq_mul,
        mul_comm]
    have hc0 := hclass 0 2 (by
      intro i hi
      simp only [hA, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi
      rw [hchain, hi.2]
      decide)
    have hc1 := hclass 1 3 (by
      intro i hi
      simp only [hA, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi
      rw [hchain, hi.2]
      decide)
    have hc2 := hclass 2 4 (by
      intro i hi
      simp only [hA, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi
      rw [hchain, hi.2]
      decide)
    have hc3 := hclass 3 4 (by
      intro i hi
      simp only [hA, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi
      rw [hchain, hi.2]
      decide)
    conv_lhs => rw [hSsplit]
    rw [Finset.sum_union hd0, Finset.sum_union hd1,
      Finset.sum_union hd23, hc0, hc1, hc2, hc3]
    ring
  rw [hcardS, hshift]
  by_cases hle : 2 * (S ∩ A 0).card + 3 * (S ∩ A 1).card +
      4 * (S ∩ A 2).card + 4 * (S ∩ A 3).card ≤ 128
  · rw [if_pos hle, if_pos hle]
    have hchoose : ∀ k : ℕ, k ≤ 128 →
        (64 + (128 - k) - 1).choose (128 - k) = (191 - k).choose 63 := by
      intro k hk
      rw [show 64 + (128 - k) - 1 = 191 - k by omega,
        show 128 - k = (191 - k) - 63 by omega,
        Nat.choose_symm (by omega : 63 ≤ 191 - k)]
    rw [hchoose _ hle]
  · rw [if_neg hle, if_neg hle]

/-- Grouping the subset inclusion-exclusion sum by digit class. -/
private theorem grouped_ie (z : Fin 64 → ℕ) (hz3 : ∀ i, z i ≤ 3) :
    ∑ S ∈ (Finset.univ : Finset (Fin 64)).powerset,
        (-1 : ℤ) ^ S.card *
          (if ∑ i ∈ S, (min (HashSig.chainLength - 1) (z i + 1) + 1) ≤ 128 then
            ((64 + (128 - ∑ i ∈ S,
                (min (HashSig.chainLength - 1) (z i + 1) + 1)) - 1).choose
              (128 - ∑ i ∈ S,
                (min (HashSig.chainLength - 1) (z i + 1) + 1)) : ℤ)
          else 0) =
      ∑ j₀ ∈ Finset.range ((Finset.univ.filter (fun i => z i = 0)).card + 1),
        ∑ j₁ ∈ Finset.range ((Finset.univ.filter (fun i => z i = 1)).card + 1),
          ∑ j₂ ∈ Finset.range ((Finset.univ.filter (fun i => z i = 2)).card + 1),
            ∑ j₃ ∈ Finset.range ((Finset.univ.filter (fun i => z i = 3)).card + 1),
              (-1 : ℤ) ^ (j₀ + j₁ + j₂ + j₃) *
                ((Finset.univ.filter (fun i => z i = 0)).card.choose j₀ : ℤ) *
                ((Finset.univ.filter (fun i => z i = 1)).card.choose j₁ : ℤ) *
                ((Finset.univ.filter (fun i => z i = 2)).card.choose j₂ : ℤ) *
                ((Finset.univ.filter (fun i => z i = 3)).card.choose j₃ : ℤ) *
                (if 2 * j₀ + 3 * j₁ + 4 * j₂ + 4 * j₃ ≤ 128 then
                  ((191 - (2 * j₀ + 3 * j₁ + 4 * j₂ + 4 * j₃)).choose 63 : ℤ)
                else 0) := by
  classical
  have hchain : HashSig.chainLength - 1 = 3 := rfl
  set A : ℕ → Finset (Fin 64) := fun d => Finset.univ.filter (fun i => z i = d)
    with hA
  have hpart : (Finset.univ : Finset (Fin 64)) =
      A 0 ∪ (A 1 ∪ (A 2 ∪ A 3)) := by
    ext i
    simp only [hA, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    have hi := hz3 i
    omega
  have hdisj : ∀ a b : ℕ, a ≠ b → Disjoint (A a) (A b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hab (hi.symm.trans hj)
  -- term depends only on class intersection sizes
  have hterm : ∀ S : Finset (Fin 64), _ := fun S => term_grouped z hz3 S
  rw [Finset.sum_congr rfl (fun S _ => hterm S)]
  -- split the powerset sum over the four classes and group by card
  set G : ℕ → ℕ → ℕ → ℕ → ℤ := fun a b c d =>
    (-1 : ℤ) ^ (a + b + c + d) *
      (if 2 * a + 3 * b + 4 * c + 4 * d ≤ 128 then
        ((191 - (2 * a + 3 * b + 4 * c + 4 * d)).choose 63 : ℤ)
      else 0) with hG
  have hdisjU : ∀ {a : ℕ} {B C : Finset (Fin 64)},
      Disjoint (A a) B → Disjoint (A a) C → Disjoint (A a) (B ∪ C) := by
    intro a B C hB hC
    rw [Finset.disjoint_left] at hB hC ⊢
    intro i hi hj
    rcases Finset.mem_union.mp hj with h | h
    · exact hB hi h
    · exact hC hi h
  have hdA0 : Disjoint (A 0) (A 1 ∪ (A 2 ∪ A 3)) :=
    hdisjU (hdisj 0 1 (by norm_num))
      (hdisjU (hdisj 0 2 (by norm_num)) (hdisj 0 3 (by norm_num)))
  have hdA1 : Disjoint (A 1) (A 2 ∪ A 3) :=
    hdisjU (hdisj 1 2 (by norm_num)) (hdisj 1 3 (by norm_num))
  have hdA2 : Disjoint (A 2) (A 3) := hdisj 2 3 (by norm_num)
  have htermG : ∀ S : Finset (Fin 64),
      (-1 : ℤ) ^ ((S ∩ A 0).card + (S ∩ A 1).card + (S ∩ A 2).card +
          (S ∩ A 3).card) *
        (if 2 * (S ∩ A 0).card + 3 * (S ∩ A 1).card +
            4 * (S ∩ A 2).card + 4 * (S ∩ A 3).card ≤ 128 then
          ((191 - (2 * (S ∩ A 0).card + 3 * (S ∩ A 1).card +
              4 * (S ∩ A 2).card + 4 * (S ∩ A 3).card)).choose 63 : ℤ)
        else 0) =
      G (S ∩ A 0).card (S ∩ A 1).card (S ∩ A 2).card (S ∩ A 3).card := by
    intro S
    rfl
  rw [Finset.sum_congr rfl (fun S _ => htermG S)]
  conv_lhs => rw [hpart]
  rw [sum_powerset_union (A 0) (A 1 ∪ (A 2 ∪ A 3)) hdA0]
  -- intersections of a split subset with each class
  have hinter : ∀ (S₀ S₁ S₂ S₃ : Finset (Fin 64)),
      S₀ ⊆ A 0 → S₁ ⊆ A 1 → S₂ ⊆ A 2 → S₃ ⊆ A 3 →
      G ((S₀ ∪ (S₁ ∪ (S₂ ∪ S₃))) ∩ A 0).card
          ((S₀ ∪ (S₁ ∪ (S₂ ∪ S₃))) ∩ A 1).card
          ((S₀ ∪ (S₁ ∪ (S₂ ∪ S₃))) ∩ A 2).card
          ((S₀ ∪ (S₁ ∪ (S₂ ∪ S₃))) ∩ A 3).card =
        G S₀.card S₁.card S₂.card S₃.card := by
    intro S₀ S₁ S₂ S₃ h0 h1 h2 h3
    have hdisj' : ∀ {a : ℕ} {T : Finset (Fin 64)}, T ⊆ A a →
        ∀ b : ℕ, b ≠ a → Disjoint T (A b) := by
      intro a T hT b hb
      exact Finset.disjoint_of_subset_left hT (hdisj a b (Ne.symm hb))
    have hU : ∀ {T U V : Finset (Fin 64)} {a : ℕ},
        T ⊆ A a → Disjoint U (A a) → Disjoint V (A a) →
        ((T ∪ (U ∪ V)) ∩ A a) = T := by
      intro T U V a hT hU hV
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr hT,
        Finset.disjoint_iff_inter_eq_empty.mp hU,
        Finset.disjoint_iff_inter_eq_empty.mp hV]
      simp
    have hU' : ∀ {T U V W : Finset (Fin 64)} {a : ℕ},
        Disjoint T (A a) → U ⊆ A a → Disjoint V (A a) →
        Disjoint W (A a) → ((T ∪ (U ∪ (V ∪ W))) ∩ A a) = U := by
      intro T U V W a hT hU hV hW
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp hT,
        Finset.inter_eq_left.mpr hU,
        Finset.disjoint_iff_inter_eq_empty.mp hV,
        Finset.disjoint_iff_inter_eq_empty.mp hW]
      simp
    have e0 : (S₀ ∪ (S₁ ∪ (S₂ ∪ S₃))) ∩ A 0 = S₀ :=
      hU h0 (hdisj' h1 0 (by norm_num))
        (by
          rw [Finset.disjoint_left]
          intro i hi hj
          rcases Finset.mem_union.mp hi with h | h
          · exact Finset.disjoint_left.mp (hdisj' h2 0 (by norm_num)) h hj
          · exact Finset.disjoint_left.mp (hdisj' h3 0 (by norm_num)) h hj)
    have e1 : (S₀ ∪ (S₁ ∪ (S₂ ∪ S₃))) ∩ A 1 = S₁ :=
      hU' (hdisj' h0 1 (by norm_num)) h1 (hdisj' h2 1 (by norm_num))
        (hdisj' h3 1 (by norm_num))
    have e2 : (S₀ ∪ (S₁ ∪ (S₂ ∪ S₃))) ∩ A 2 = S₂ := by
      have h := hU' (T := S₀) (U := S₂) (V := S₃) (W := ∅) (a := 2)
        (hdisj' h0 2 (by norm_num)) h2 (hdisj' h3 2 (by norm_num))
        (Finset.disjoint_empty_left _)
      -- reassociate the union to match
      have hset : S₀ ∪ (S₁ ∪ (S₂ ∪ S₃)) = S₀ ∪ (S₂ ∪ (S₃ ∪ ∅)) ∪ S₁ := by
        ext i
        simp only [Finset.mem_union, Finset.notMem_empty, or_false]
        tauto
      rw [hset, Finset.union_inter_distrib_right, h]
      have : S₁ ∩ A 2 = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj' h1 2 (by norm_num))
      rw [this]
      simp
    have e3 : (S₀ ∪ (S₁ ∪ (S₂ ∪ S₃))) ∩ A 3 = S₃ := by
      have hset : S₀ ∪ (S₁ ∪ (S₂ ∪ S₃)) = (S₀ ∪ S₁ ∪ S₂) ∪ S₃ := by
        ext i
        simp only [Finset.mem_union]
        tauto
      rw [hset, Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr h3]
      have hempty : (S₀ ∪ S₁ ∪ S₂) ∩ A 3 = ∅ := by
        rw [Finset.union_inter_distrib_right,
          Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj' h0 3 (by norm_num)),
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj' h1 3 (by norm_num)),
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj' h2 3 (by norm_num))]
        simp
      rw [hempty]
      simp
    rw [e0, e1, e2, e3]
  -- nested split, then group each class by cardinality
  have hsplit : ∑ S₀ ∈ (A 0).powerset,
        ∑ S' ∈ (A 1 ∪ (A 2 ∪ A 3)).powerset,
          G ((S₀ ∪ S') ∩ A 0).card ((S₀ ∪ S') ∩ A 1).card
            ((S₀ ∪ S') ∩ A 2).card ((S₀ ∪ S') ∩ A 3).card =
      ∑ S₀ ∈ (A 0).powerset, ∑ S₁ ∈ (A 1).powerset,
        ∑ S₂ ∈ (A 2).powerset, ∑ S₃ ∈ (A 3).powerset,
          G S₀.card S₁.card S₂.card S₃.card := by
    apply Finset.sum_congr rfl
    intro S₀ hS₀
    rw [Finset.mem_powerset] at hS₀
    rw [sum_powerset_union (A 1) (A 2 ∪ A 3) hdA1]
    apply Finset.sum_congr rfl
    intro S₁ hS₁
    rw [Finset.mem_powerset] at hS₁
    rw [sum_powerset_union (A 2) (A 3) hdA2]
    apply Finset.sum_congr rfl
    intro S₂ hS₂
    rw [Finset.mem_powerset] at hS₂
    apply Finset.sum_congr rfl
    intro S₃ hS₃
    rw [Finset.mem_powerset] at hS₃
    exact hinter S₀ S₁ S₂ S₃ hS₀ hS₁ hS₂ hS₃
  rw [hsplit]
  -- group by cardinality, innermost class first via congr
  have hgroup : ∑ S₀ ∈ (A 0).powerset, ∑ S₁ ∈ (A 1).powerset,
        ∑ S₂ ∈ (A 2).powerset, ∑ S₃ ∈ (A 3).powerset,
          G S₀.card S₁.card S₂.card S₃.card =
      ∑ j₀ ∈ Finset.range ((A 0).card + 1),
        ∑ j₁ ∈ Finset.range ((A 1).card + 1),
          ∑ j₂ ∈ Finset.range ((A 2).card + 1),
            ∑ j₃ ∈ Finset.range ((A 3).card + 1),
              ((A 0).card.choose j₀ : ℤ) * ((A 1).card.choose j₁ : ℤ) *
                ((A 2).card.choose j₂ : ℤ) * ((A 3).card.choose j₃ : ℤ) *
                G j₀ j₁ j₂ j₃ := by
    -- group class 3
    have step3 : ∀ a b c : ℕ,
        ∑ S₃ ∈ (A 3).powerset, G a b c S₃.card =
          ∑ j₃ ∈ Finset.range ((A 3).card + 1),
            ((A 3).card.choose j₃ : ℤ) * G a b c j₃ :=
      fun a b c => sum_powerset_card (A 3) (fun j₃ => G a b c j₃)
    have step2 : ∀ a b : ℕ,
        ∑ S₂ ∈ (A 2).powerset, ∑ S₃ ∈ (A 3).powerset,
            G a b S₂.card S₃.card =
          ∑ j₂ ∈ Finset.range ((A 2).card + 1),
            ∑ j₃ ∈ Finset.range ((A 3).card + 1),
              ((A 2).card.choose j₂ : ℤ) * ((A 3).card.choose j₃ : ℤ) *
                G a b j₂ j₃ := by
      intro a b
      rw [Finset.sum_congr rfl (fun S₂ _ => step3 a b S₂.card),
        sum_powerset_card (A 2)
          (fun j₂ => ∑ j₃ ∈ Finset.range ((A 3).card + 1),
            ((A 3).card.choose j₃ : ℤ) * G a b j₂ j₃)]
      apply Finset.sum_congr rfl
      intro j₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j₃ _
      ring
    have step1 : ∀ a : ℕ,
        ∑ S₁ ∈ (A 1).powerset, ∑ S₂ ∈ (A 2).powerset,
            ∑ S₃ ∈ (A 3).powerset, G a S₁.card S₂.card S₃.card =
          ∑ j₁ ∈ Finset.range ((A 1).card + 1),
            ∑ j₂ ∈ Finset.range ((A 2).card + 1),
              ∑ j₃ ∈ Finset.range ((A 3).card + 1),
                ((A 1).card.choose j₁ : ℤ) * ((A 2).card.choose j₂ : ℤ) *
                  ((A 3).card.choose j₃ : ℤ) * G a j₁ j₂ j₃ := by
      intro a
      rw [Finset.sum_congr rfl (fun S₁ _ => step2 a S₁.card),
        sum_powerset_card (A 1)
          (fun j₁ => ∑ j₂ ∈ Finset.range ((A 2).card + 1),
            ∑ j₃ ∈ Finset.range ((A 3).card + 1),
              ((A 2).card.choose j₂ : ℤ) * ((A 3).card.choose j₃ : ℤ) *
                G a j₁ j₂ j₃)]
      apply Finset.sum_congr rfl
      intro j₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j₃ _
      ring
    rw [Finset.sum_congr rfl (fun S₀ _ => step1 S₀.card),
      sum_powerset_card (A 0)
        (fun j₀ => ∑ j₁ ∈ Finset.range ((A 1).card + 1),
          ∑ j₂ ∈ Finset.range ((A 2).card + 1),
            ∑ j₃ ∈ Finset.range ((A 3).card + 1),
              ((A 1).card.choose j₁ : ℤ) * ((A 2).card.choose j₂ : ℤ) *
                ((A 3).card.choose j₃ : ℤ) * G j₀ j₁ j₂ j₃)]
    apply Finset.sum_congr rfl
    intro j₀ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j₂ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j₃ _
    ring
  rw [hgroup]
  simp only [hA, hG]
  apply Finset.sum_congr rfl
  intro j₀ _
  apply Finset.sum_congr rfl
  intro j₁ _
  apply Finset.sum_congr rfl
  intro j₂ _
  apply Finset.sum_congr rfl
  intro j₃ _
  ring


/-- Exact count of short-walk forgeable codewords at the pinned leanSPHINCS
shape, closing the limitation left open by the merged off-by-one frontier:
the exact count was not computed there. For an honest digit vector `z`
(64 chains, digits at most 3, sum 128), a codeword `x` forges under the
one-step-short walk iff `x i ≤ min 3 (z i + 1)` on every chain. The number
of such codewords, grouped by the digit profile
`n d = #{i | z i = d}`, is the four-class inclusion-exclusion sum below.
The honest codeword itself is counted, so the count is at least 1 and the
number of distinct forgeries is the count minus one. -/
theorem result :
    Sphincs.chainCount = 64 ∧ Sphincs.targetSum = 128 ∧
    ∀ z : Fin 64 → ℕ,
      (∀ i, z i ≤ HashSig.chainLength - 1) →
      ∑ i, z i = 128 →
      (((Finset.Nat.antidiagonalTuple 64 128).filter
          (fun x => ∀ i, x i ≤ min (HashSig.chainLength - 1) (z i + 1))).card : ℤ) =
        ∑ j₀ ∈ Finset.range
            ((Finset.univ.filter (fun i => z i = 0)).card + 1),
          ∑ j₁ ∈ Finset.range
              ((Finset.univ.filter (fun i => z i = 1)).card + 1),
            ∑ j₂ ∈ Finset.range
                ((Finset.univ.filter (fun i => z i = 2)).card + 1),
              ∑ j₃ ∈ Finset.range
                  ((Finset.univ.filter (fun i => z i = 3)).card + 1),
                (-1 : ℤ) ^ (j₀ + j₁ + j₂ + j₃) *
                  ((Finset.univ.filter (fun i => z i = 0)).card.choose j₀ : ℤ) *
                  ((Finset.univ.filter (fun i => z i = 1)).card.choose j₁ : ℤ) *
                  ((Finset.univ.filter (fun i => z i = 2)).card.choose j₂ : ℤ) *
                  ((Finset.univ.filter (fun i => z i = 3)).card.choose j₃ : ℤ) *
                  (if 2 * j₀ + 3 * j₁ + 4 * j₂ + 4 * j₃ ≤ 128 then
                    ((191 - (2 * j₀ + 3 * j₁ + 4 * j₂ + 4 * j₃)).choose 63 : ℤ)
                  else 0) ∧
      1 ≤ ((Finset.Nat.antidiagonalTuple 64 128).filter
          (fun x => ∀ i, x i ≤ min (HashSig.chainLength - 1) (z i + 1))).card := by
  refine ⟨rfl, rfl, ?_⟩
  intro z hdig hsum
  have hchain : HashSig.chainLength - 1 = 3 := rfl
  have hcount : Sphincs.chainCount = 64 := rfl
  have htarget : Sphincs.targetSum = 128 := rfl
  classical
  -- digit classes
  set A : ℕ → Finset (Fin 64) := fun d => Finset.univ.filter (fun i => z i = d)
    with hA
  have hz3 : ∀ i, z i ≤ 3 := by
    intro i
    have h := hdig i
    rw [hchain] at h
    exact h
  have hcap : ∀ i, min (HashSig.chainLength - 1) (z i + 1) =
      min 3 (z i + 1) := by intro i; rw [hchain]
  have hpart : (Finset.univ : Finset (Fin 64)) =
      A 0 ∪ (A 1 ∪ (A 2 ∪ A 3)) := by
    ext i
    simp only [hA, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    have hi := hz3 i
    omega
  have hdisj : ∀ a b : ℕ, a ≠ b → Disjoint (A a) (A b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hab (hi.symm.trans hj)
  -- the IE sum over subsets, then group by class intersections
  have hie := capped_count_ie (n := 64)
    (fun i => min (HashSig.chainLength - 1) (z i + 1)) 128
  constructor
  · exact hie.trans (grouped_ie z hz3)
  · -- honest codeword counted
    apply Finset.card_pos.mpr
    refine ⟨z, ?_⟩
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
    constructor
    · exact hsum
    · intro i
      have hi := hz3 i
      rw [hchain]
      omega

end Contribution

#print axioms Contribution.result
