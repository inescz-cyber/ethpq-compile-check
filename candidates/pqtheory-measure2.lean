import QuantumFoundations.Measurement
import QuantumFoundations.ForMathlib.Analysis.Matrix.PosSemidef

open scoped Matrix ComplexOrder

namespace Contribution

/-- **Exact Born-rule, measurement-operator and projective-measurement
frontier for the pinned QuantumFoundations measurement surface**
(Summit T1.4 reusable library, QuantumFoundations pin 5ecbeec2).

Upstream `QuantumFoundations.Measurement` defines POVMs
(`Quantum.Measurement.POVM`), measurement operators
(`Quantum.Measurement.MeasurementOps`, `Quantum.Measurement.measureOps`),
projective measurements (`Quantum.Measurement.ProjectiveMeasurement`,
`Quantum.Measurement.projectiveMeasure`) and the Born probability
`Quantum.Measurement.bornProb`, and proves only that the Born
probabilities sum to the trace (`bornProb_sum`). It does not say whether
Born probabilities determine the effects, when an effect is zero or the
identity, whether Born probabilities of a positive state are nonnegative
reals bounded by the trace, what the branch traces of a measurement
instrument are, whether those traces determine the Gram operators
`M_aᴴ M_a`, or whether the operators of a projective measurement are
pairwise orthogonal. This record closes that limitation exactly, for
every finite index type `d` and outcome type `α` (including empty types):

1. POVM determination: two POVMs have the same Born probabilities for
   every state and outcome if and only if their effects are equal.
2. Effect frontier: an effect is `0` iff its Born probability vanishes
   for every state; it is `1` iff its Born probability is the trace for
   every state, iff every other effect vanishes; and `1 - E_a` is always
   positive semidefinite.
3. Born positivity: for a positive semidefinite state every Born
   probability is a nonnegative real number at most the trace.
4. Measurement branches: branch `a` is `ρ ↦ M_a ρ M_aᴴ`, its trace is
   `tr (M_aᴴ M_a ρ)`, and the branch traces sum to `tr ρ`.
5. Gram determination: the branch-trace functionals determine the Gram
   operators `M_aᴴ M_a` exactly.
6. Projective frontier: the projectors sum to `1`, each is positive
   semidefinite, distinct projectors are orthogonal
   (`P_a P_b = 0` for `a ≠ b`), branch `a` is `ρ ↦ P_a ρ P_a`, and its
   trace is the Born probability `tr (P_a ρ)`. -/
theorem result
    {d : Type} [Fintype d] [DecidableEq d] {α : Type} [Fintype α] :
    (∀ E F : Quantum.Measurement.POVM d α,
      (∀ (ρ : Matrix d d ℂ) (a : α),
        Quantum.Measurement.bornProb E ρ a =
          Quantum.Measurement.bornProb F ρ a) ↔
      ∀ a : α, E.effect a = F.effect a) ∧
    (∀ (E : Quantum.Measurement.POVM d α) (a : α),
      ((∀ ρ : Matrix d d ℂ, Quantum.Measurement.bornProb E ρ a = 0) ↔
        E.effect a = 0) ∧
      ((∀ ρ : Matrix d d ℂ,
          Quantum.Measurement.bornProb E ρ a = ρ.trace) ↔
        E.effect a = 1) ∧
      (E.effect a = 1 ↔ ∀ b : α, b ≠ a → E.effect b = 0) ∧
      (1 - E.effect a).PosSemidef) ∧
    (∀ (E : Quantum.Measurement.POVM d α) (ρ : Matrix d d ℂ),
      ρ.PosSemidef → ∀ a : α,
        0 ≤ (Quantum.Measurement.bornProb E ρ a).re ∧
        (Quantum.Measurement.bornProb E ρ a).im = 0 ∧
        (Quantum.Measurement.bornProb E ρ a).re ≤ ρ.trace.re) ∧
    (∀ (M : Quantum.Measurement.MeasurementOps d α) (a : α)
        (ρ : Matrix d d ℂ),
      (Quantum.Measurement.measureOps M).branch a ρ =
        M.op a * ρ * (M.op a)ᴴ ∧
      ((Quantum.Measurement.measureOps M).branch a ρ).trace =
        ((M.op a)ᴴ * M.op a * ρ).trace) ∧
    (∀ (M : Quantum.Measurement.MeasurementOps d α) (ρ : Matrix d d ℂ),
      ∑ a : α, ((Quantum.Measurement.measureOps M).branch a ρ).trace =
        ρ.trace) ∧
    (∀ M N : Quantum.Measurement.MeasurementOps d α,
      (∀ (ρ : Matrix d d ℂ) (a : α),
        ((M.op a)ᴴ * M.op a * ρ).trace =
          ((N.op a)ᴴ * N.op a * ρ).trace) ↔
      ∀ a : α, (M.op a)ᴴ * M.op a = (N.op a)ᴴ * N.op a) ∧
    (∀ P : Quantum.Measurement.ProjectiveMeasurement d α,
      (∑ a : α, P.op a = 1) ∧
      (∀ a : α, (P.op a).PosSemidef) ∧
      (∀ a b : α, a ≠ b → P.op a * P.op b = 0) ∧
      ∀ (a : α) (ρ : Matrix d d ℂ),
        (Quantum.Measurement.projectiveMeasure P).branch a ρ =
          P.op a * ρ * P.op a ∧
        ((Quantum.Measurement.projectiveMeasure P).branch a ρ).trace =
          (P.op a * ρ).trace) := by
  classical
  -- Trace pairing against every matrix determines the matrix, entrywise
  -- through the basis operators.
  have htrace_det : ∀ A B : Matrix d d ℂ,
      (∀ ρ : Matrix d d ℂ, (A * ρ).trace = (B * ρ).trace) → A = B := by
    intro A B h
    ext i j
    have hij := h (Matrix.of fun x y =>
      if x = j then if y = i then (1 : ℂ) else 0 else 0)
    simp [Matrix.trace, Matrix.mul_apply, Matrix.of_apply,
      Finset.sum_ite_eq'] at hij
    exact hij
  -- A sum of positive semidefinite matrices is positive semidefinite.
  have hpsd_sum : ∀ (s : Finset α) (F : α → Matrix d d ℂ),
      (∀ c ∈ s, (F c).PosSemidef) → (∑ c ∈ s, F c).PosSemidef := by
    intro s F hF
    induction s using Finset.induction with
    | empty => simpa using Matrix.posSemidef_conjTranspose_mul_self (0 : Matrix d d ℂ)
    | insert c s hc ih =>
      rw [Finset.sum_insert hc]
      exact (hF c (Finset.mem_insert_self c s)).add
        (ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)))
  have hre_sum : ∀ (s : Finset α) (f : α → ℂ),
      (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc,
        Complex.add_re, ih]
  -- A vanishing sum of positive semidefinite matrices vanishes termwise,
  -- through the trace.
  have hpsd_sum_zero : ∀ (s : Finset α) (F : α → Matrix d d ℂ),
      (∀ c ∈ s, (F c).PosSemidef) → ∑ c ∈ s, F c = 0 →
      ∀ c ∈ s, F c = 0 := by
    intro s F hF hsum c hc
    have htrace_sum : ∑ x ∈ s, (F x).trace = 0 := by
      rw [← Matrix.trace_sum, hsum, Matrix.trace_zero]
    have hre : ∀ x ∈ s, 0 ≤ ((F x).trace).re :=
      fun x hx => (Complex.nonneg_iff.mp (hF x hx).trace_nonneg).1
    have him : ∀ x ∈ s, ((F x).trace).im = 0 :=
      fun x hx => (Complex.nonneg_iff.mp (hF x hx).trace_nonneg).2.symm
    have hsum_re : ∑ x ∈ s, ((F x).trace).re = 0 := by
      have h := congrArg Complex.re htrace_sum
      rwa [hre_sum] at h
    have hcre : ((F c).trace).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hre).mp hsum_re c hc
    have hctrace : (F c).trace = 0 :=
      Complex.ext hcre (him c hc)
    exact (hF c hc).trace_eq_zero_iff.mp hctrace
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E F
    constructor
    · intro h a
      exact htrace_det (E.effect a) (F.effect a) (fun ρ => h ρ a)
    · intro h ρ a
      simp only [Quantum.Measurement.bornProb, h a]
  · intro E a
    have hsplit : E.effect a +
        ∑ b ∈ Finset.univ.erase a, E.effect b = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      exact E.sum_eq_one
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · intro h
        exact htrace_det (E.effect a) 0 (fun ρ => by
          have hρ := h ρ
          simp only [Quantum.Measurement.bornProb, Matrix.zero_mul,
            Matrix.trace_zero] at hρ ⊢
          exact hρ)
      · intro h ρ
        simp only [Quantum.Measurement.bornProb, h, Matrix.zero_mul,
          Matrix.trace_zero]
    · constructor
      · intro h
        exact htrace_det (E.effect a) 1 (fun ρ => by
          have hρ := h ρ
          simp only [Quantum.Measurement.bornProb, Matrix.one_mul] at hρ ⊢
          exact hρ)
      · intro h ρ
        simp only [Quantum.Measurement.bornProb, h, Matrix.one_mul]
    · constructor
      · intro h b hb
        have herase : ∑ x ∈ Finset.univ.erase a, E.effect x = 0 := by
          rw [h] at hsplit
          simpa [add_comm] using hsplit
        exact hpsd_sum_zero (Finset.univ.erase a) E.effect
          (fun x _ => E.effect_psd x) herase b
          (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
      · intro h
        calc E.effect a = ∑ b : α, E.effect b :=
              (Finset.sum_eq_single a (fun b _ hb => h b hb)
                (fun hcon => absurd (Finset.mem_univ a) hcon)).symm
          _ = 1 := E.sum_eq_one
    · have hcomp : (1 : Matrix d d ℂ) - E.effect a =
          ∑ b ∈ Finset.univ.erase a, E.effect b :=
        eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hsplit.symm)
      rw [hcomp]
      exact hpsd_sum (Finset.univ.erase a) E.effect
        (fun x _ => E.effect_psd x)
  · intro E ρ hρ a
    have hre : ∀ b : α, 0 ≤ (Quantum.Measurement.bornProb E ρ b).re :=
      fun b => (E.effect_psd b).trace_mul_re_nonneg hρ
    have him : (Quantum.Measurement.bornProb E ρ a).im = 0 := by
      have hstar : star (Quantum.Measurement.bornProb E ρ a) =
          Quantum.Measurement.bornProb E ρ a := by
        show star (E.effect a * ρ).trace = (E.effect a * ρ).trace
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          (E.effect_psd a).isHermitian.eq, hρ.isHermitian.eq,
          Matrix.trace_mul_comm]
      have h := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    refine ⟨hre a, him, ?_⟩
    have hle := Finset.single_le_sum (fun b _ => hre b) (Finset.mem_univ a)
    have hsum := Quantum.Measurement.bornProb_sum E ρ
    have hsum_re : ∑ b : α, (Quantum.Measurement.bornProb E ρ b).re =
        ρ.trace.re := by
      rw [← hre_sum, hsum]
    rwa [hsum_re] at hle
  · intro M a ρ
    refine ⟨rfl, ?_⟩
    show (M.op a * ρ * (M.op a)ᴴ).trace = ((M.op a)ᴴ * M.op a * ρ).trace
    exact Matrix.trace_mul_cycle (M.op a) ρ (M.op a)ᴴ
  · intro M ρ
    have hbranch : ∀ a : α,
        ((Quantum.Measurement.measureOps M).branch a ρ).trace =
          ((M.op a)ᴴ * M.op a * ρ).trace :=
      fun a => Matrix.trace_mul_cycle (M.op a) ρ (M.op a)ᴴ
    simp only [hbranch]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, M.completeness,
      Matrix.one_mul]
  · intro M N
    constructor
    · intro h a
      exact htrace_det ((M.op a)ᴴ * M.op a) ((N.op a)ᴴ * N.op a)
        (fun ρ => h ρ a)
    · intro h ρ a
      rw [h a]
  · intro P
    have hgram : ∀ a : α, (P.op a)ᴴ * P.op a = P.op a :=
      fun a => by rw [P.self_adjoint a]; exact P.idempotent a
    have hsumP : ∑ a : α, P.op a = 1 := by
      rw [← P.completeness]
      exact Finset.sum_congr rfl (fun a _ => (hgram a).symm)
    have hpsdP : ∀ a : α, (P.op a).PosSemidef := by
      intro a
      have h := Matrix.posSemidef_conjTranspose_mul_self (P.op a)
      rwa [hgram a] at h
    refine ⟨hsumP, hpsdP, ?_, ?_⟩
    · intro a b hab
      -- Sandwich the completeness sum by `P_b`; the `a` term of the
      -- resulting vanishing PSD sum is `P_b P_a P_b = 0`.
      have hsand : ∑ c : α, P.op b * P.op c * P.op b = P.op b := by
        have hexpand : ∑ c : α, P.op b * P.op c * P.op b =
            P.op b * (∑ c : α, P.op c) * P.op b := by
          simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [hexpand, hsumP, Matrix.mul_one, P.idempotent b]
      have hsplit : P.op b * P.op b * P.op b +
          ∑ c ∈ Finset.univ.erase b, P.op b * P.op c * P.op b =
          P.op b := by
        have h := Finset.add_sum_erase Finset.univ
          (fun c => P.op b * P.op c * P.op b) (Finset.mem_univ b)
        rw [hsand] at h
        exact h
      have hdiag : P.op b * P.op b * P.op b = P.op b := by
        rw [P.idempotent b, P.idempotent b]
      have herase : ∑ c ∈ Finset.univ.erase b,
          P.op b * P.op c * P.op b = 0 := by
        rw [hdiag] at hsplit
        simpa [add_comm] using hsplit
      have hterm : P.op b * P.op a * P.op b = 0 := by
        refine hpsd_sum_zero (Finset.univ.erase b)
          (fun c => P.op b * P.op c * P.op b) ?_ herase a
          (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)
        intro c _
        have h := (hpsdP c).mul_mul_conjTranspose_same (P.op b)
        rwa [P.self_adjoint b] at h
      have hgram0 : ((P.op a * P.op b)ᴴ * (P.op a * P.op b)).trace = 0 := by
        have heq : (P.op a * P.op b)ᴴ * (P.op a * P.op b) =
            P.op b * P.op a * P.op b := by
          simp only [Matrix.conjTranspose_mul, P.self_adjoint]
          rw [show P.op b * P.op a * (P.op a * P.op b) =
              P.op b * (P.op a * P.op a) * P.op b from by noncomm_ring,
            P.idempotent a]
        rw [heq, hterm, Matrix.trace_zero]
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hgram0
    · intro a ρ
      have hbranch : (Quantum.Measurement.projectiveMeasure P).branch a ρ =
          P.op a * ρ * P.op a := by
        show P.op a * ρ * (P.op a)ᴴ = P.op a * ρ * P.op a
        rw [P.self_adjoint a]
      refine ⟨hbranch, ?_⟩
      rw [hbranch, Matrix.trace_mul_cycle, P.idempotent a]

end Contribution

#print axioms Contribution.result
