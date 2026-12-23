import QuantumFoundations.LeftoverHash
import Mathlib.Tactic

namespace Contribution

open Finset Quantum

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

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

/-- Exact gap decomposition of the sharpened collision engine. The
sharpened bound `collisionProb p + (1 - collisionProb p) / |Y|` exceeds
`expectedCollision F p` by exactly the sum, over off-diagonal source
pairs, of `p x * p x' * (1 / |Y| - frac x x')`, where `frac x x'` is
the collision fraction of the pair. Each summand is nonnegative by
2-universality, so the engine bound is tight iff every pair in the
support of `p` is 2-universal-tight. -/
private theorem expectedCollision_add_gap (F : TwoUniversalHashFamily X Y)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    expectedCollision F p
      + (∑ x, ∑ x', (if x = x' then 0
          else p x * p x'
            * (1 / (Fintype.card Y : ℝ)
              - ((Finset.univ.filter
                  (fun i => F.family i x = F.family i x')).card : ℝ)
                / (Fintype.card F.I : ℝ))))
      = collisionProb p + (1 - collisionProb p) / (Fintype.card Y : ℝ) := by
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
  have term_eq : ∀ x x', (1 / (Fintype.card F.I : ℝ))
        * (p x * p x'
          * ((Finset.univ.filter (fun i => F.family i x' = F.family i x)).card : ℝ))
        + (if x = x' then 0
          else p x * p x'
            * (1 / (Fintype.card Y : ℝ)
              - ((Finset.univ.filter
                  (fun i => F.family i x = F.family i x')).card : ℝ)
                / (Fintype.card F.I : ℝ)))
      = p x * p x' / (Fintype.card Y : ℝ)
        + (if x = x' then (p x) ^ 2 - (p x) ^ 2 / (Fintype.card Y : ℝ)
          else 0) := by
    intro x x'
    by_cases hxx : x = x'
    · subst hxx
      have hfilt :
          (Finset.univ.filter (fun i => F.family i x = F.family i x)) = Finset.univ := by
        apply Finset.filter_true_of_mem; intro i _; rfl
      rw [if_pos rfl, if_pos rfl, hfilt, Finset.card_univ, add_zero]
      have hne : (Fintype.card F.I : ℝ) ≠ 0 := ne_of_gt hIpos
      have heq : (1 / (Fintype.card F.I : ℝ)) * (p x * p x * (Fintype.card F.I : ℝ))
          = p x ^ 2 := by field_simp
      rw [heq]; ring
    · rw [if_neg hxx, if_neg hxx, add_zero]
      have hcount_eq :
          (Finset.univ.filter (fun i => F.family i x' = F.family i x))
            = Finset.univ.filter (fun i => F.family i x = F.family i x') := by
        apply Finset.filter_congr
        intro i _
        exact eq_comm
      rw [hcount_eq]
      have hIne : (Fintype.card F.I : ℝ) ≠ 0 := ne_of_gt hIpos
      field_simp
      ring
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
  have hTG : (∑ x, ∑ x', (1 / (Fintype.card F.I : ℝ))
        * (p x * p x'
          * ((Finset.univ.filter (fun i => F.family i x' = F.family i x)).card : ℝ)))
      + (∑ x, ∑ x', (if x = x' then 0
          else p x * p x'
            * (1 / (Fintype.card Y : ℝ)
              - ((Finset.univ.filter
                  (fun i => F.family i x = F.family i x')).card : ℝ)
                / (Fintype.card F.I : ℝ))))
      = ∑ x, ∑ x', (p x * p x' / (Fintype.card Y : ℝ)
          + (if x = x' then (p x) ^ 2 - (p x) ^ 2 / (Fintype.card Y : ℝ)
            else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x' _ => term_eq x x')
  rw [hTG, hdistrib]

private theorem gap_term_nonneg (F : TwoUniversalHashFamily X Y)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (x x' : X) :
    0 ≤ (if x = x' then 0
      else p x * p x'
        * (1 / (Fintype.card Y : ℝ)
          - ((Finset.univ.filter
              (fun i => F.family i x = F.family i x')).card : ℝ)
            / (Fintype.card F.I : ℝ))) := by
  by_cases hxx : x = x'
  · rw [if_pos hxx]
  · rw [if_neg hxx]
    have hfrac := F.two_universal x x' hxx
    exact mul_nonneg (mul_nonneg (hp x) (hp x')) (by linarith)

private theorem gap_nonneg (F : TwoUniversalHashFamily X Y)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    0 ≤ ∑ x, ∑ x', (if x = x' then 0
        else p x * p x'
          * (1 / (Fintype.card Y : ℝ)
            - ((Finset.univ.filter
                (fun i => F.family i x = F.family i x')).card : ℝ)
              / (Fintype.card F.I : ℝ))) :=
  Finset.sum_nonneg (fun x _ =>
    Finset.sum_nonneg (fun x' _ => gap_term_nonneg F p hp x x'))

private theorem pair_tight_of_gap_eq_zero (F : TwoUniversalHashFamily X Y)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hgap : (∑ x, ∑ x', (if x = x' then 0
        else p x * p x'
          * (1 / (Fintype.card Y : ℝ)
            - ((Finset.univ.filter
                (fun i => F.family i x = F.family i x')).card : ℝ)
              / (Fintype.card F.I : ℝ)))) = 0) :
    ∀ x x', x ≠ x' → p x * p x' ≠ 0 →
      ((Finset.univ.filter
          (fun i => F.family i x = F.family i x')).card : ℝ)
        / (Fintype.card F.I : ℝ)
        = 1 / (Fintype.card Y : ℝ) := by
  intro x x' hxx hpp
  have houter := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => Finset.sum_nonneg
      (fun x' _ => gap_term_nonneg F p hp x x'))).mp hgap x (Finset.mem_univ x)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x' _ => gap_term_nonneg F p hp x x')).mp houter x' (Finset.mem_univ x')
  rw [if_neg hxx] at hterm
  have hsub : 1 / (Fintype.card Y : ℝ)
      - ((Finset.univ.filter
          (fun i => F.family i x = F.family i x')).card : ℝ)
        / (Fintype.card F.I : ℝ) = 0 := by
    rcases mul_eq_zero.mp hterm with h | h
    · exact absurd h hpp
    · exact h
  linarith

private theorem gap_eq_zero_of_pair_tight (F : TwoUniversalHashFamily X Y)
    (p : X → ℝ)
    (hpair : ∀ x x', x ≠ x' → p x * p x' ≠ 0 →
      ((Finset.univ.filter
          (fun i => F.family i x = F.family i x')).card : ℝ)
        / (Fintype.card F.I : ℝ)
        = 1 / (Fintype.card Y : ℝ)) :
    (∑ x, ∑ x', (if x = x' then 0
        else p x * p x'
          * (1 / (Fintype.card Y : ℝ)
            - ((Finset.univ.filter
                (fun i => F.family i x = F.family i x')).card : ℝ)
              / (Fintype.card F.I : ℝ)))) = 0 := by
  refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun x' _ => ?_))
  by_cases hxx : x = x'
  · rw [if_pos hxx]
  · rw [if_neg hxx]
    by_cases hpp : p x * p x' = 0
    · rw [hpp, zero_mul]
    · rw [hpair x x' hxx hpp]
      simp

/-- Cauchy–Schwarz equality case, via the variance identity
`∑ z, (|a z| - m) ^ 2 = ∑ z, (a z) ^ 2 - (∑ z, |a z|) ^ 2 / |Z|`
for the mean `m`: equality in `(∑ |a|) ^ 2 ≤ |Z| * ∑ a ^ 2` forces
every `|a z|` to equal the mean. -/
private theorem const_abs_of_cs_eq {Z : Type*} [Fintype Z] [Nonempty Z]
    (a : Z → ℝ)
    (h : (∑ z, |a z|) ^ 2 = (Fintype.card Z : ℝ) * ∑ z, (a z) ^ 2) :
    ∀ z z', |a z| = |a z'| := by
  have hNpos : 0 < (Fintype.card Z : ℝ) := by
    have : 0 < Fintype.card Z := Fintype.card_pos
    exact_mod_cast this
  have hNne : (Fintype.card Z : ℝ) ≠ 0 := ne_of_gt hNpos
  set m := (∑ z, |a z|) / (Fintype.card Z : ℝ) with hmdef
  have hQ : (∑ z, (a z) ^ 2) = (∑ z, |a z|) ^ 2 / (Fintype.card Z : ℝ) := by
    rw [eq_div_iff hNne]
    rw [mul_comm]
    exact h.symm
  have hvar : (∑ z, (|a z| - m) ^ 2) = 0 := by
    have hexp : ∀ z, (|a z| - m) ^ 2 = (a z) ^ 2 - 2 * m * |a z| + m ^ 2 := by
      intro z
      rw [← sq_abs (a z)]
      ring
    rw [Finset.sum_congr rfl (fun z _ => hexp z), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hQ, hmdef]
    field_simp
    ring
  have hmean : ∀ z, |a z| = m := by
    intro z
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => sq_nonneg (|a z| - m))).mp hvar z (Finset.mem_univ z)
    have : |a z| - m = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hz
    linarith
  intro z z'
  rw [hmean z, hmean z']

private theorem cs_eq_of_const_abs {Z : Type*} [Fintype Z] [Nonempty Z]
    (a : Z → ℝ) (h : ∀ z z', |a z| = |a z'|) :
    (∑ z, |a z|) ^ 2 = (Fintype.card Z : ℝ) * ∑ z, (a z) ^ 2 := by
  obtain ⟨z0⟩ := ‹Nonempty Z›
  have hS : (∑ z, |a z|) = (Fintype.card Z : ℝ) * |a z0| := by
    calc (∑ z, |a z|) = ∑ _z : Z, |a z0| :=
          Finset.sum_congr rfl (fun z _ => h z z0)
      _ = (Fintype.card Z : ℝ) * |a z0| := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hQ : (∑ z, (a z) ^ 2) = (Fintype.card Z : ℝ) * |a z0| ^ 2 := by
    calc (∑ z, (a z) ^ 2) = ∑ _z : Z, |a z0| ^ 2 := by
          refine Finset.sum_congr rfl (fun z _ => ?_)
          rw [← sq_abs (a z), h z z0]
      _ = (Fintype.card Z : ℝ) * |a z0| ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hS, hQ]
  ring

/-- Equality classification and parity strictness for the sharp
leftover-hash frontier `hashStatDist F p ≤ ½√((|Y| - 1) · collisionProb p)`
(the sharpening of upstream `leftover_hash_lemma`, whose bound keeps
the factor `|Y|`). Equality holds iff every joint deviation has the
same absolute value (Cauchy–Schwarz equality) and every pair of
distinct sources in the support of `p` collides under exactly a
`1 / |Y|` fraction of the family (engine equality). In particular, for
odd output size `|Y| > 1` equality is impossible: per index the joint
deviations sum to zero with each term `±c`, `c > 0`, forcing equally
many positive and negative terms, so `|Y|` would be even. Hence the
sharp extraction bound is strict for every odd-sized output alphabet
with more than one symbol. -/
theorem result :
    ∀ {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
      (F : TwoUniversalHashFamily X Y) (p : X → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
      (hashStatDist F p
          = (1 / 2) * Real.sqrt
              (((Fintype.card Y : ℝ) - 1) * collisionProb p)
        ↔ (∀ i y i' y', |jointDev F p i y| = |jointDev F p i' y'|)
          ∧ ∀ x x', x ≠ x' → p x * p x' ≠ 0 →
              ((Finset.univ.filter
                  (fun i => F.family i x = F.family i x')).card : ℝ)
                / (Fintype.card F.I : ℝ)
                = 1 / (Fintype.card Y : ℝ))
      ∧ (Odd (Fintype.card Y) → 1 < Fintype.card Y →
          hashStatDist F p
            < (1 / 2) * Real.sqrt
                (((Fintype.card Y : ℝ) - 1) * collisionProb p)) := by
  intro X Y _ _ _ F p hp hsum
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
  set A := ∑ i, ∑ y, |jointDev F p i y| with hAdef
  set B := ∑ i, ∑ y, (jointDev F p i y) ^ 2 with hBdef
  set G := ∑ x, ∑ x', (if x = x' then 0
      else p x * p x'
        * (1 / (Fintype.card Y : ℝ)
          - ((Finset.univ.filter
              (fun i => F.family i x = F.family i x')).card : ℝ)
            / (Fintype.card F.I : ℝ))) with hGdef
  set T := ((Fintype.card Y : ℝ) - 1) * collisionProb p with hTdef
  have hAnn : 0 ≤ A :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun y _ => abs_nonneg _))
  have hTnn : 0 ≤ T := mul_nonneg (by linarith) hcollnn
  have hGnn : 0 ≤ G := gap_nonneg F p hp
  have hcard : (Fintype.card (F.I × Y) : ℝ)
      = (Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ) := by
    rw [Fintype.card_prod]; push_cast; ring
  have hsumeq : (∑ z : F.I × Y, |jointDev F p z.1 z.2|) = A := by
    rw [hAdef, ← Finset.sum_product']; rfl
  have hsumeq2 : (∑ z : F.I × Y, (jointDev F p z.1 z.2) ^ 2) = B := by
    rw [hBdef, ← Finset.sum_product']; rfl
  have hCSle : A ^ 2 ≤ ((Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ)) * B := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (F.I × Y)))
      (f := fun z => |jointDev F p z.1 z.2|)
    simp only [sq_abs, Finset.card_univ] at hsq
    rw [hsumeq, hsumeq2, hcard] at hsq
    exact hsq
  have hkey : ((Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ)) * B
      + (Fintype.card Y : ℝ) * G = T := by
    have hEgap := expectedCollision_add_gap F p hp hsum
    rw [← hGdef] at hEgap
    have hB : B = (1 / (Fintype.card F.I : ℝ))
        * (expectedCollision F p - 1 / (Fintype.card Y : ℝ)) :=
      sum_jointDev_sq F p hsum hIpos hYpos
    rw [hB, hTdef]
    have hIne : (Fintype.card F.I : ℝ) ≠ 0 := ne_of_gt hIpos
    have hYne' : (Fintype.card Y : ℝ) ≠ 0 := ne_of_gt hYpos
    have hE : expectedCollision F p
        = collisionProb p + (1 - collisionProb p) / (Fintype.card Y : ℝ) - G := by
      linarith [hEgap]
    rw [hE]
    field_simp
    ring
  have hhash : hashStatDist F p = A / 2 := by
    rw [hAdef]
    unfold hashStatDist
    ring
  have hAsq_le : A ^ 2 ≤ T := by
    have hYG : 0 ≤ (Fintype.card Y : ℝ) * G := mul_nonneg (le_of_lt hYpos) hGnn
    linarith [hCSle, hkey, hYG]
  have hAle : A ≤ Real.sqrt T := by
    calc A = Real.sqrt (A ^ 2) := by rw [Real.sqrt_sq hAnn]
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt hAsq_le
  have hhashle : hashStatDist F p
      ≤ (1 / 2) * Real.sqrt (((Fintype.card Y : ℝ) - 1) * collisionProb p) := by
    rw [hhash, ← hTdef]
    linarith [hAle]
  have heq_iff_sq : hashStatDist F p
        = (1 / 2) * Real.sqrt (((Fintype.card Y : ℝ) - 1) * collisionProb p)
      ↔ A ^ 2 = T := by
    constructor
    · intro h
      rw [hhash, ← hTdef] at h
      have hA : A = Real.sqrt T := by linarith [h]
      rw [hA, Real.sq_sqrt hTnn]
    · intro h
      have hA : A = Real.sqrt T := by
        calc A = Real.sqrt (A ^ 2) := by rw [Real.sqrt_sq hAnn]
          _ = Real.sqrt T := by rw [h]
      rw [hhash, ← hTdef]
      linarith [hA]
  have hforward : hashStatDist F p
        = (1 / 2) * Real.sqrt (((Fintype.card Y : ℝ) - 1) * collisionProb p)
      → (∀ i y i' y', |jointDev F p i y| = |jointDev F p i' y'|)
        ∧ ∀ x x', x ≠ x' → p x * p x' ≠ 0 →
            ((Finset.univ.filter
                (fun i => F.family i x = F.family i x')).card : ℝ)
              / (Fintype.card F.I : ℝ)
              = 1 / (Fintype.card Y : ℝ) := by
    intro h
    have hAsq : A ^ 2 = T := heq_iff_sq.mp h
    have hYGnn : 0 ≤ (Fintype.card Y : ℝ) * G :=
      mul_nonneg (le_of_lt hYpos) hGnn
    have hCSeq : A ^ 2
        = ((Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ)) * B := by
      linarith [hCSle, hkey, hYGnn, hAsq]
    have hYG0 : (Fintype.card Y : ℝ) * G = 0 := by
      linarith [hCSle, hkey, hYGnn, hAsq]
    have hG0 : G = 0 := by
      rcases mul_eq_zero.mp hYG0 with hY0 | hG0
      · exact absurd hY0 (ne_of_gt hYpos)
      · exact hG0
    have hconstZ := const_abs_of_cs_eq (fun z : F.I × Y => jointDev F p z.1 z.2)
      (by rw [hsumeq, hsumeq2, hcard]; exact hCSeq)
    refine ⟨fun i y i' y' => hconstZ (i, y) (i', y'), ?_⟩
    rw [hGdef] at hG0
    exact pair_tight_of_gap_eq_zero F p hp hG0
  have hbackward : ((∀ i y i' y', |jointDev F p i y| = |jointDev F p i' y'|)
        ∧ ∀ x x', x ≠ x' → p x * p x' ≠ 0 →
            ((Finset.univ.filter
                (fun i => F.family i x = F.family i x')).card : ℝ)
              / (Fintype.card F.I : ℝ)
              = 1 / (Fintype.card Y : ℝ))
      → hashStatDist F p
        = (1 / 2) * Real.sqrt (((Fintype.card Y : ℝ) - 1) * collisionProb p) := by
    intro h
    have hCSeq : A ^ 2
        = ((Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ)) * B := by
      have hZ := cs_eq_of_const_abs (fun z : F.I × Y => jointDev F p z.1 z.2)
        (fun z z' => h.1 z.1 z.2 z'.1 z'.2)
      rw [hsumeq, hsumeq2, hcard] at hZ
      exact hZ
    have hG0 : G = 0 := gap_eq_zero_of_pair_tight F p h.2
    apply heq_iff_sq.mpr
    rw [hG0, mul_zero, add_zero] at hkey
    rw [hCSeq]
    exact hkey
  refine ⟨⟨hforward, hbackward⟩, ?_⟩
  intro hodd hYgt
  refine lt_of_le_of_ne hhashle (fun hEq => ?_)
  obtain ⟨hconst, -⟩ := hforward hEq
  have hYgtR : (1 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast hYgt
  have hTpos : 0 < T := by
    rw [hTdef]
    exact mul_pos (by linarith) hcollpos
  have hApos : 0 < A := by
    rw [hhash] at hEq
    have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
    linarith [hEq, hsqrt]
  obtain ⟨i1, y1, hpos1⟩ : ∃ i y, 0 < |jointDev F p i y| := by
    by_contra h
    push_neg at h
    have hA0 : A = 0 := by
      refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun y _ => ?_))
      exact le_antisymm (h i y) (abs_nonneg _)
    linarith [hApos, hA0]
  set i := Classical.arbitrary F.I with hidef
  set c := |jointDev F p i1 y1| with hcdef
  have hcpos : 0 < c := hpos1
  have habs : ∀ y, |jointDev F p i y| = c := fun y => hconst i y i1 y1
  have hsumy : (∑ y, jointDev F p i y) = 0 := by
    unfold jointDev
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pushVec, hsum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hIne : (Fintype.card F.I : ℝ) ≠ 0 := ne_of_gt hIpos
    have hYne' : (Fintype.card Y : ℝ) ≠ 0 := ne_of_gt hYpos
    have hterm : (Fintype.card Y : ℝ)
        * (1 / ((Fintype.card F.I : ℝ) * (Fintype.card Y : ℝ)))
        = 1 / (Fintype.card F.I : ℝ) := by field_simp
    rw [hterm]
    ring
  set P := Finset.univ.filter (fun y => jointDev F p i y = c) with hPdef
  have hPsum : (∑ y ∈ P, jointDev F p i y) = (P.card : ℝ) * c := by
    calc (∑ y ∈ P, jointDev F p i y) = ∑ _y ∈ P, c :=
          Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2)
      _ = (P.card : ℝ) * c := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hPcsum : (∑ y ∈ Finset.univ \ P, jointDev F p i y)
      = ((Finset.univ \ P).card : ℝ) * (-c) := by
    calc (∑ y ∈ Finset.univ \ P, jointDev F p i y) = ∑ _y ∈ Finset.univ \ P, (-c) := by
          refine Finset.sum_congr rfl (fun y hy => ?_)
          have hyP : y ∉ P := (Finset.mem_sdiff.mp hy).2
          have hne : jointDev F p i y ≠ c := by
            intro hEqc
            exact hyP (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hEqc⟩)
          rcases eq_or_eq_neg_of_abs_eq (habs y) with h | h
          · exact absurd h hne
          · exact h
      _ = ((Finset.univ \ P).card : ℝ) * (-c) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : (0 : ℝ) = (P.card : ℝ) * c + ((Finset.univ \ P).card : ℝ) * (-c) := by
    have h := (Finset.sum_sdiff (Finset.subset_univ P)
      (f := fun y => jointDev F p i y)).symm
    rw [hPsum, hPcsum] at h
    rw [hsumy] at h
    linarith [h]
  have hPcardle : P.card ≤ Fintype.card Y := by
    have h := Finset.card_le_card (Finset.subset_univ P)
    rwa [Finset.card_univ] at h
  have hsdiffcard : ((Finset.univ \ P).card : ℝ)
      = (Fintype.card Y : ℝ) - (P.card : ℝ) := by
    rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ,
      Nat.cast_sub hPcardle]
  rw [hsdiffcard] at hsplit
  have hfactor : (2 * (P.card : ℝ) - (Fintype.card Y : ℝ)) * c = 0 := by
    linarith [hsplit]
  have hYeqR : (Fintype.card Y : ℝ) = 2 * (P.card : ℝ) := by
    rcases mul_eq_zero.mp hfactor with h | h
    · linarith [h]
    · exact absurd h (ne_of_gt hcpos)
  have hYeq : Fintype.card Y = 2 * P.card := by
    exact_mod_cast hYeqR
  obtain ⟨k, hk⟩ := hodd
  omega

end Contribution

#print axioms Contribution.result
