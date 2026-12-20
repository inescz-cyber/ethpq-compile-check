import QuantumFoundations.UnitaryChannel

namespace Contribution

/-- **Exact phase-fiber frontier for the pinned QuantumFoundations unitary
channel** (Summit T1.4 reusable library, QuantumFoundations pin 5ecbeec2).

Upstream `QuantumFoundations.UnitaryChannel` defines conjugation
`ρ ↦ U ρ Uᴴ` (`Quantum.UnitaryChannel.conjugate`) and the unitary channel
instrument (`Quantum.UnitaryChannel.unitaryChannel`), and proves only the
composition law `unitaryChannel_compose`. It does not classify when two
operators induce the same conjugation or the same channel, what rescaling
the operator does, or which operators induce the zero or identity channel.
This record closes that limitation exactly, for every finite index type `d`
(including the empty type, where the phase `1` witnesses the fiber):

1. Conjugation fiber: `conjugate U = conjugate V` if and only if
   `V = c • U` for some phase `c` with `‖c‖ = 1`. The zero operator is
   included: its fiber is exactly `{0}`, witnessed by `c = 1`.
2. Channel fiber: `unitaryChannel U = unitaryChannel V` for unitary
   `U, V` if and only if `V = c • U` for some phase `c`, so a unitary
   channel determines its unitary exactly up to global phase and no more.
3. Exact rescaling: `conjugate (c • U) ρ = (c * star c) • conjugate U ρ`
   for every scalar `c`, so the phase in (1) is sharp: any rescaling with
   `‖c‖ ≠ 1` changes the conjugation of a nonzero operator.
4. Zero fiber: `conjugate U = 0` if and only if `U = 0`.
5. Identity fiber: conjugation by `U` is the identity on every operator
   if and only if `U = c • 1` for some phase `c`. -/
theorem result
    {d : Type} [Fintype d] [DecidableEq d] :
    (∀ U V : Matrix d d ℂ,
      Quantum.UnitaryChannel.conjugate U =
        Quantum.UnitaryChannel.conjugate V ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ V = c • U) ∧
    (∀ U V : Matrix.unitaryGroup d ℂ,
      Quantum.UnitaryChannel.unitaryChannel U =
        Quantum.UnitaryChannel.unitaryChannel V ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧
        (V : Matrix d d ℂ) = c • (U : Matrix d d ℂ)) ∧
    (∀ (c : ℂ) (U ρ : Matrix d d ℂ),
      Quantum.UnitaryChannel.conjugate (c • U) ρ =
        (c * star c) • Quantum.UnitaryChannel.conjugate U ρ) ∧
    (∀ U : Matrix d d ℂ,
      Quantum.UnitaryChannel.conjugate U = 0 ↔ U = 0) ∧
    (∀ U : Matrix d d ℂ,
      (∀ ρ : Matrix d d ℂ, Quantum.UnitaryChannel.conjugate U ρ = ρ) ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • 1) := by
  -- Entry extraction: conjugation of the basis operator `|i⟩⟨j|` has
  -- `(a, b)` entry `U a i * star (U b j)`.
  have hentry : ∀ (U : Matrix d d ℂ) (a b i j : d),
      (Quantum.UnitaryChannel.conjugate U
        (Matrix.of fun x y => if x = i then if y = j then (1 : ℂ) else 0
          else 0)) a b = U a i * star (U b j) := by
    intro U a b i j
    simp [Quantum.UnitaryChannel.conjugate_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_ite_eq,
      Finset.sum_ite_eq']
  have hphase : ∀ c : ℂ, ‖c‖ = 1 → c * star c = 1 := by
    intro c hc
    have h : c * star c = (‖c‖ ^ 2 : ℝ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h, hc]
    norm_num
  have hscale : ∀ (c : ℂ) (U ρ : Matrix d d ℂ),
      Quantum.UnitaryChannel.conjugate (c • U) ρ =
        (c * star c) • Quantum.UnitaryChannel.conjugate U ρ := by
    intro c U ρ
    simp only [Quantum.UnitaryChannel.conjugate_apply,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (star c) c]
  have hfiber : ∀ U V : Matrix d d ℂ,
      Quantum.UnitaryChannel.conjugate U =
        Quantum.UnitaryChannel.conjugate V ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ V = c • U := by
    intro U V
    constructor
    · intro h
      have hent : ∀ a b i j : d,
          U a i * star (U b j) = V a i * star (V b j) := by
        intro a b i j
        have h1 := LinearMap.congr_fun h
          (Matrix.of fun x y => if x = i then if y = j then (1 : ℂ) else 0
            else 0)
        have h2 := congrArg (fun M : Matrix d d ℂ => M a b) h1
        rwa [hentry U a b i j, hentry V a b i j] at h2
      by_cases hU : U = 0
      · refine ⟨1, by norm_num, ?_⟩
        subst hU
        ext a i
        have h1 := hent a a i i
        simp only [Matrix.zero_apply, zero_mul] at h1
        have h2 : V a i * star (V a i) = 0 := h1.symm
        rcases mul_eq_zero.mp h2 with h3 | h3
        · simpa using h3
        · have h4 : V a i = 0 := by
            have h5 := congrArg star h3
            simpa using h5
          simpa using h4
      · obtain ⟨a, i, hai⟩ : ∃ a i, U a i ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact hU (Matrix.ext fun x y => by simpa using hcon x y)
        have hdiag := hent a a i i
        have hnormV : ‖V a i‖ = ‖U a i‖ := by
          have h1 := congrArg (fun z : ℂ => ‖z‖) hdiag
          simp only [norm_mul, norm_star] at h1
          have h2 : ‖V a i‖ ^ 2 = ‖U a i‖ ^ 2 := by
            rw [sq, sq]; exact h1.symm
          have h3 := sq_eq_sq_iff_eq_or_eq_neg.mp h2
          rcases h3 with h3 | h3
          · exact h3
          · have h4 : ‖V a i‖ + ‖U a i‖ = 0 := by linarith
            have h5 : ‖U a i‖ = 0 := by
              have h6 := norm_nonneg (V a i)
              have h7 := norm_nonneg (U a i)
              linarith
            exact absurd (norm_eq_zero.mp h5) hai
        have hVai : V a i ≠ 0 := by
          intro hcon
          rw [hcon, norm_zero] at hnormV
          exact hai (norm_eq_zero.mp hnormV.symm)
        refine ⟨V a i / U a i, ?_, ?_⟩
        · rw [norm_div, hnormV]
          exact div_self (norm_ne_zero_iff.mpr hai)
        · ext x y
          have hxy := hent x a y i
          have hcancel : (V x y * U a i) * star (V a i) =
              (V a i * U x y) * star (V a i) := by
            linear_combination -(U a i) * hxy + (U x y) * hdiag
          have hgoal : V x y * U a i = V a i * U x y :=
            mul_right_cancel₀ (by simpa using hVai) hcancel
          simp only [Matrix.smul_apply, smul_eq_mul]
          field_simp [hai]
          linear_combination hgoal
    · rintro ⟨c, hc, rfl⟩
      ext ρ
      rw [hscale c U ρ, hphase c hc, one_smul]
  refine ⟨hfiber, ?_, hscale, ?_, ?_⟩
  · intro U V
    constructor
    · intro h
      have hbranch : Quantum.UnitaryChannel.conjugate (U : Matrix d d ℂ) =
          Quantum.UnitaryChannel.conjugate (V : Matrix d d ℂ) :=
        congrArg (fun Φ => Φ.branch ()) h
      exact (hfiber (U : Matrix d d ℂ) (V : Matrix d d ℂ)).mp hbranch
    · rintro ⟨c, hc, hV⟩
      apply Quantum.QComp.ext_fun
      intro a ρ
      have h1 : Quantum.UnitaryChannel.conjugate (U : Matrix d d ℂ) =
          Quantum.UnitaryChannel.conjugate (V : Matrix d d ℂ) :=
        (hfiber (U : Matrix d d ℂ) (V : Matrix d d ℂ)).mpr ⟨c, hc, hV⟩
      show Quantum.UnitaryChannel.conjugate (U : Matrix d d ℂ) ρ =
        Quantum.UnitaryChannel.conjugate (V : Matrix d d ℂ) ρ
      exact LinearMap.congr_fun h1 ρ
  · intro U
    constructor
    · intro h
      have h0 : Quantum.UnitaryChannel.conjugate U =
          Quantum.UnitaryChannel.conjugate (0 : Matrix d d ℂ) := by
        rw [h]
        ext ρ
        simp [Quantum.UnitaryChannel.conjugate_apply]
      obtain ⟨c, hc, h1⟩ := (hfiber U 0).mp h0
      have hc0 : c ≠ 0 := by
        intro hcon
        rw [hcon, norm_zero] at hc
        exact zero_ne_one hc
      rcases smul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hc0
      · exact h2
    · intro h
      subst h
      ext ρ
      simp [Quantum.UnitaryChannel.conjugate_apply]
  · intro U
    constructor
    · intro h
      have h1 : Quantum.UnitaryChannel.conjugate U =
          Quantum.UnitaryChannel.conjugate (1 : Matrix d d ℂ) := by
        ext ρ
        rw [h ρ]
        simp [Quantum.UnitaryChannel.conjugate_apply]
      obtain ⟨c, hc, h2⟩ := (hfiber U 1).mp h1
      refine ⟨star c, by rw [norm_star]; exact hc, ?_⟩
      have h3 : star c • (1 : Matrix d d ℂ) = star c • (c • U) := by
        rw [h2]
      rw [smul_smul, mul_comm, hphase c hc, one_smul] at h3
      exact h3.symm
    · rintro ⟨c, hc, rfl⟩ ρ
      rw [hscale c 1 ρ, hphase c hc, one_smul]
      simp [Quantum.UnitaryChannel.conjugate_apply]

end Contribution

#print axioms Contribution.result
