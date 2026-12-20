import QuantumFoundations.LeftoverHash
import Mathlib.Tactic

namespace Contribution

open Finset Quantum

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

private theorem sum_pushCollision_eq_count (F : TwoUniversalHashFamily X Y)
    (p : X → ℝ) :
    (∑ i, pushCollision (F.family i) p)
      = ∑ x, ∑ x', p x * p x'
          * ((Finset.univ.filter (fun i => F.family i x' = F.family i x)).card : ℝ) := by
  simp_rw [pushCollision_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Sharpened collision engine: the diagonal contributes exactly
`collisionProb p`, and only the off-diagonal mass `1 - collisionProb p`
is charged at the `1 / |Y|` rate. Upstream `expectedCollision_le`
charges the full unit mass, giving `collisionProb p + 1 / |Y|`. -/
private theorem expectedCollision_le_sharp (F : TwoUniversalHashFamily X Y)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    expectedCollision F p
      ≤ collisionProb p + (1 - collisionProb p) / (Fintype.card Y : ℝ) := by
  classical
  have hIpos : 0 < (Fintype.card F.I : ℝ) := by
    have : 0 < Fintype.card F.I := Fintype.card_pos
    exact_mod_cast this
  have hXne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Finset.univ_eq_empty] at hsum
  have hYne : Nonempty Y :=
    Nonempty.intro (F.family (Classical.arbitrary F.I) (Classical.arbitrary X))
  have hYpos : 0 < (Fintype.card Y : ℝ) := by
    have : 0 < Fintype.card Y := Fintype.card_pos
    exact_mod_cast this
  unfold expectedCollision collisionProb
  rw [sum_pushCollision_eq_count, Finset.mul_sum]
  have step1 : ∀ x, (1 / (Fintype.card F.I : ℝ))
      * ∑ x', p x * p x'
          * ((Finset.univ.filter (fun i => F.family i x' = F.family i x)).card : ℝ)
      = ∑ x', (1 / (Fintype.card F.I : ℝ))
          * (p x * p x'
            * ((Finset.univ.filter (fun i => F.family i x' = F.family i x)).card : ℝ)) := by
    intro x; rw [Finset.mul_sum]
  simp_rw [step1]
  have term_bound : ∀ x x', (1 / (Fintype.card F.I : ℝ))
      * (p x * p x'
        * ((Finset.univ.filter (fun i => F.family i x' = F.family i x)).card : ℝ))
      ≤ p x * p x' / (Fintype.card Y : ℝ)
        + (if x = x' then (p x) ^ 2 - (p x) ^ 2 / (Fintype.card Y : ℝ) else 0) := by
    intro x x'
    have hpp : 0 ≤ p x * p x' := mul_nonneg (hp x) (hp x')
    by_cases hxx : x = x'
    · subst hxx
      have hfilt :
          (Finset.univ.filter (fun i => F.family i x = F.family i x)) = Finset.univ := by
        apply Finset.filter_true_of_mem; intro i _; rfl
      rw [ite_eq_left rfl, hfilt, Finset.card_univ]
      have hne : (Fintype.card F.I : ℝ) ≠ 0 := ne_of_gt hIpos
      have heq : (1 / (Fintype.card F.I : ℝ)) * (p x * p x * (Fintype.card F.I : ℝ))
          = p x ^ 2 := by field_simp
      rw [heq]; ring_nf; exact le_refl _
    · rw [ite_eq_right hxx, add_zero]
      have hcount :
          ((Finset.univ.filter (fun i => F.family i x' = F.family i x)).card : ℝ)
            / (Fintype.card F.I : ℝ) ≤ 1 / (Fintype.card Y : ℝ) := by
        have := F.two_universal x' x (fun h => hxx h.symm)
        simpa using this
      have key : (1 / (Fintype.card F.I : ℝ))
          * (p x * p x'
            * ((Finset.univ.filter (fun i => F.family i x' = F.family i x)).card : ℝ))
          = p x * p x'
            * (((Finset.univ.filter (fun i => F.family i x' = F.family i x)).card : ℝ)
              / (Fintype.card F.I : ℝ)) := by ring
      rw [key, div_eq_mul_one_div (p x * p x')]
      exact mul_le_mul_of_nonneg_left hcount hpp
  refine le_trans
    (Finset.sum_le_sum (fun x _ =>
      Finset.sum_le_sum (fun x' _ => term_bound x x'))) ?_
  have hdistrib :
      (∑ x, ∑ x',
        (p x * p x' / (Fintype.card Y : ℝ)
          + (if x = x' then (p x) ^ 2 - (p x) ^ 2 / (Fintype.card Y : ℝ)
            else 0)))
        = (∑ x, (p x) ^ 2)
          + (1 - ∑ x, (p x) ^ 2) / (Fintype.card Y : ℝ) := by
    have hd :
        (∑ x, ∑ x',
          (p x * p x' / (Fintype.card Y : ℝ)
            + (if x = x' then (p x) ^ 2 - (p x) ^ 2 / (Fintype.card Y : ℝ)
              else 0)))
          = (∑ x, ∑ x', p x * p x' / (Fintype.card Y : ℝ))
            + (∑ x, ∑ x',
              (if x = x' then (p x) ^ 2 - (p x) ^ 2 / (Fintype.card Y : ℝ)
                else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_add_distrib]
    rw [hd]
    have hdiag : (∑ x, ∑ x',
          (if x = x' then (p x) ^ 2 - (p x) ^ 2 / (Fintype.card Y : ℝ)
            else 0))
        = (∑ x, (p x) ^ 2) - (∑ x, (p x) ^ 2) / (Fintype.card Y : ℝ) := by
      have h1 : (∑ x, ∑ x',
            (if x = x' then (p x) ^ 2 - (p x) ^ 2 / (Fintype.card Y : ℝ)
              else 0))
          = ∑ x, ((p x) ^ 2 - (p x) ^ 2 / (Fintype.card Y : ℝ)) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_ite_eq Finset.univ x
          (fun _ => (p x) ^ 2 - (p x) ^ 2 / (Fintype.card Y : ℝ))]
        simp
      rw [h1, Finset.sum_sub_distrib, Finset.sum_div]
    have hoff : (∑ x, ∑ x', p x * p x' / (Fintype.card Y : ℝ))
        = 1 / (Fintype.card Y : ℝ) := by
      have hstep : (∑ x, ∑ x', p x * p x' / (Fintype.card Y : ℝ))
          = (∑ x, p x) * (∑ x', p x') / (Fintype.card Y : ℝ) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum, Finset.sum_div]
      rw [hstep, hsum]; ring
    rw [hdiag, hoff]
    have hYne' : (Fintype.card Y : ℝ) ≠ 0 := ne_of_gt hYpos
    field_simp
    ring
  rw [hdistrib]


/-- Sharp leftover-hash frontier. Upstream `leftover_hash_lemma` bounds
`hashStatDist F p ≤ ½√(|Y| · collisionProb p)`. That bound is never
attained: the exact frontier is `½√((|Y| - 1) · collisionProb p)`,
strictly below the upstream bound for every probability vector, and
the sharpened bound is attained (two-point source, identity/flip
family, point-mass source). -/
theorem result :
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
      (F : TwoUniversalHashFamily X Y) (p : X → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
      hashStatDist F p
        ≤ (1 / 2) * Real.sqrt (((Fintype.card Y : ℝ) - 1) * collisionProb p)
      ∧ hashStatDist F p
        < (1 / 2) * Real.sqrt ((Fintype.card Y : ℝ) * collisionProb p))
    ∧ (∃ F : TwoUniversalHashFamily (Fin 2) (Fin 2), ∃ p : Fin 2 → ℝ,
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1
      ∧ hashStatDist F p
        = (1 / 2) * Real.sqrt
            (((Fintype.card (Fin 2) : ℝ) - 1) * collisionProb p)) := by
  constructor
  · intro X Y _ _ _ F p hp hsum
    classical
    have hIpos : 0 < (Fintype.card F.I : ℝ) := by
      have : 0 < Fintype.card F.I := Fintype.card_pos
      exact_mod_cast this
    have hXne : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [Finset.univ_eq_empty] at hsum
    have hYne : Nonempty Y :=
      Nonempty.intro (F.family (Classical.arbitrary F.I) (Classical.arbitrary X))
    have hYpos : 0 < (Fintype.card Y : ℝ) := by
      have : 0 < Fintype.card Y := Fintype.card_pos
      exact_mod_cast this
    have hY1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by
      have : 1 ≤ Fintype.card Y := Fintype.card_pos
      exact_mod_cast this
    have hcollnn : 0 ≤ collisionProb p :=
      Finset.sum_nonneg (fun x _ => sq_nonneg _)
    have hcollpos : 0 < collisionProb p := by
      obtain ⟨x, hx⟩ : ∃ x, p x ≠ 0 := by
        by_contra h
        push_neg at h
        simp [h] at hsum
      have hle : (p x) ^ 2 ≤ collisionProb p :=
        Finset.single_le_sum (fun y _ => sq_nonneg (p y)) (Finset.mem_univ x)
      have : 0 < (p x) ^ 2 := sq_pos_of_ne_zero hx
      linarith
    have hL2bound : (∑ i, ∑ y, (jointDev F p i y) ^ 2)
        ≤ (1 / (Fintype.card F.I : ℝ))
          * (collisionProb p * ((Fintype.card Y : ℝ) - 1)
            / (Fintype.card Y : ℝ)) := by
      rw [sum_jointDev_sq F p hsum hIpos hYpos]
      have hEng := expectedCollision_le_sharp F p hp hsum
      have hYne' : (Fintype.card Y : ℝ) ≠ 0 := ne_of_gt hYpos
      have hle : expectedCollision F p - 1 / (Fintype.card Y : ℝ)
          ≤ collisionProb p * ((Fintype.card Y : ℝ) - 1)
            / (Fintype.card Y : ℝ) := by
        have h1 : collisionProb p + (1 - collisionProb p) / (Fintype.card Y : ℝ)
            - 1 / (Fintype.card Y : ℝ)
            = collisionProb p * ((Fintype.card Y : ℝ) - 1)
              / (Fintype.card Y : ℝ) := by
          field_simp; ring
        linarith [hEng, h1.le]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hcard : (Fintype.card (F.I × Y) : ℝ)
        = (Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ) := by
      rw [Fintype.card_prod]; push_cast; ring
    have hsumeq : (∑ z : F.I × Y, |jointDev F p z.1 z.2|)
        = ∑ i, ∑ y, |jointDev F p i y| := by
      rw [← Finset.sum_product']; rfl
    have hsumeq2 : (∑ z : F.I × Y, (jointDev F p z.1 z.2) ^ 2)
        = ∑ i, ∑ y, (jointDev F p i y) ^ 2 := by
      rw [← Finset.sum_product']; rfl
    have hcs : (∑ z : F.I × Y, |jointDev F p z.1 z.2|)
        ≤ Real.sqrt ((Fintype.card (F.I × Y) : ℝ)
            * ∑ z : F.I × Y, (jointDev F p z.1 z.2) ^ 2) := by
      have hsq : (∑ z : F.I × Y, |jointDev F p z.1 z.2|) ^ 2
          ≤ (Fintype.card (F.I × Y) : ℝ)
            * ∑ z : F.I × Y, (jointDev F p z.1 z.2) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (F.I × Y)))
          (f := fun z => |jointDev F p z.1 z.2|)
        simp only [sq_abs, Finset.card_univ] at this
        exact this
      have hnn : 0 ≤ ∑ z : F.I × Y, |jointDev F p z.1 z.2| :=
        Finset.sum_nonneg (fun z _ => abs_nonneg _)
      calc ∑ z : F.I × Y, |jointDev F p z.1 z.2|
          = Real.sqrt ((∑ z : F.I × Y, |jointDev F p z.1 z.2|) ^ 2) := by
            rw [Real.sqrt_sq hnn]
        _ ≤ _ := Real.sqrt_le_sqrt hsq
    rw [hsumeq, hsumeq2, hcard] at hcs
    have hinner : (Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ)
          * (∑ i, ∑ y, (jointDev F p i y) ^ 2)
        ≤ ((Fintype.card Y : ℝ) - 1) * collisionProb p := by
      have h1 : (Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ)
            * (∑ i, ∑ y, (jointDev F p i y) ^ 2)
          ≤ (Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ)
            * ((1 / (Fintype.card F.I : ℝ))
              * (collisionProb p * ((Fintype.card Y : ℝ) - 1)
                / (Fintype.card Y : ℝ))) :=
        mul_le_mul_of_nonneg_left hL2bound (by positivity)
      refine le_trans h1 (le_of_eq ?_)
      have hIne : (Fintype.card F.I : ℝ) ≠ 0 := ne_of_gt hIpos
      have hYne' : (Fintype.card Y : ℝ) ≠ 0 := ne_of_gt hYpos
      field_simp
    have hfinal : Real.sqrt ((Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ)
          * (∑ i, ∑ y, (jointDev F p i y) ^ 2))
        ≤ Real.sqrt (((Fintype.card Y : ℝ) - 1) * collisionProb p) :=
      Real.sqrt_le_sqrt hinner
    have hsharp : hashStatDist F p
        ≤ (1 / 2) * Real.sqrt (((Fintype.card Y : ℝ) - 1) * collisionProb p) := by
      unfold hashStatDist
      have hchain : (∑ i, ∑ y, |jointDev F p i y|)
          ≤ Real.sqrt (((Fintype.card Y : ℝ) - 1) * collisionProb p) :=
        le_trans hcs hfinal
      linarith [hchain]
    refine ⟨hsharp, ?_⟩
    have hlt : ((Fintype.card Y : ℝ) - 1) * collisionProb p
        < (Fintype.card Y : ℝ) * collisionProb p := by
      have : ((Fintype.card Y : ℝ) - 1) * collisionProb p
          = (Fintype.card Y : ℝ) * collisionProb p - collisionProb p := by ring
      linarith [hcollpos]
    have hsqrtlt : Real.sqrt (((Fintype.card Y : ℝ) - 1) * collisionProb p)
        < Real.sqrt ((Fintype.card Y : ℝ) * collisionProb p) :=
      Real.sqrt_lt_sqrt (by positivity) hlt
    linarith [hsharp, hsqrtlt]
  · -- Attainment: identity/flip family on Fin 2, point mass at 0.
    refine ⟨({ I := Fin 2, family := fun i x => i + x,
        two_universal := ?_ } : TwoUniversalHashFamily (Fin 2) (Fin 2)),
      fun x => if x = 0 then 1 else 0, ?_, ?_, ?_⟩
    · intro x x' hxx
      have hfilt : (Finset.univ.filter
          (fun i : Fin 2 => i + x = i + x')) = ∅ := by
        apply Finset.filter_false_of_mem
        intro i _
        simp only [add_left_inj]
        exact hxx
      rw [hfilt]
      simp
    · intro x
      by_cases hx : x = 0 <;> simp [hx]
    · simp [Fin.sum_univ_two]
    · norm_num [hashStatDist, jointDev, pushVec, collisionProb,
        Fin.sum_univ_two, Finset.sum_filter, Finset.filter]

end Contribution

#print axioms Contribution.result
