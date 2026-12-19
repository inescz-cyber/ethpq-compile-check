import QuantumFoundations.GentleMeasurement

namespace Contribution

open Quantum Quantum.GentleMeasurement
open Matrix
open scoped Matrix ComplexOrder

/-- Trace norm of a density matrix is exactly one: its eigenvalues are
non-negative and sum to the trace. -/
private theorem traceNormH_density {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (h : ρ.IsHermitian) :
    traceNormH ρ h = 1 := by
  have hsum : ∑ i, h.eigenvalues i = 1 := by
    have ht := h.trace_eq_sum_eigenvalues
    rw [htr] at ht
    have h2 : ((∑ i, h.eigenvalues i : ℝ) : ℂ) = 1 := by
      push_cast
      exact ht.symm
    exact_mod_cast h2
  unfold traceNormH
  rw [← hsum]
  exact Finset.sum_congr rfl fun i _ =>
    abs_of_nonneg (hρ.eigenvalues_nonneg i)

/-- **Two-sided gentle-measurement frontier.**

Upstream `QuantumFoundations.GentleMeasurement.gentle_measurement`
(pinned QuantumFoundations@5ecbeec2) proves only the upper disturbance
bound `traceNormH (ρ - PρP) ≤ 2√ε` for a projector `P` and a density
matrix `ρ` whose acceptance probability `tr(Pρ)` is at least `1 - ε`.
It states no lower bound, no equality classification, and no endpoint
values. This is the disturbance of the forgery/recording projector test
in the QROM compressed-oracle analysis of signature schemes
(Policy v7 territory 3): how much a likely-accepting test can disturb
the oracle state, and exactly when it does not disturb it at all.

With the exact failure probability `e := 1 - tr(Pρ).re`, this record
proves the exact two-sided frontier over the pinned declarations
`Projector`, `gentle_measurement`, `Projector.gentle_diff_trace`,
`Projector.trace_PρP_eq`, `Projector.trace_QρQ_eq` and `traceNormH`:

1. `0 ≤ e ≤ 1` and the disturbance has trace exactly `e`.
2. `e ≤ traceNormH (ρ - PρP) ≤ 2√e`: the failure probability itself is
   a lower bound on the disturbance, so a test that fails with
   probability `e` disturbs the state by at least `e` in trace norm,
   while upstream's gentle bound caps the disturbance at `2√e`.
3. Equality classification: the disturbance vanishes if and only if
   `e = 0`, if and only if `PρP = ρ`. A forgery test that accepts
   almost surely leaves the state untouched exactly when it accepts
   surely; any positive failure probability forces positive
   disturbance.
4. Exact endpoints: the zero projector has `e = 1` and disturbance
   exactly `1`, attaining the lower bound; the identity projector has
   `e = 0` and disturbance exactly `0`. -/
theorem result {d : Type*} [Fintype d] [DecidableEq d]
    (P : Projector d) (ρ : Matrix d d ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (0 ≤ 1 - (P.val * ρ).trace.re ∧ 1 - (P.val * ρ).trace.re ≤ 1) ∧
    ((ρ - P.val * ρ * P.val).trace =
      ((1 - (P.val * ρ).trace.re : ℝ) : ℂ)) ∧
    (1 - (P.val * ρ).trace.re ≤
      traceNormH (ρ - P.val * ρ * P.val)
        (P.gentle_diff_hermitian ρ hρ.isHermitian)) ∧
    (traceNormH (ρ - P.val * ρ * P.val)
        (P.gentle_diff_hermitian ρ hρ.isHermitian) ≤
      2 * Real.sqrt (1 - (P.val * ρ).trace.re)) ∧
    (traceNormH (ρ - P.val * ρ * P.val)
        (P.gentle_diff_hermitian ρ hρ.isHermitian) = 0 ↔
      1 - (P.val * ρ).trace.re = 0) ∧
    (1 - (P.val * ρ).trace.re = 0 ↔ P.val * ρ * P.val = ρ) ∧
    (P.val = 0 → 1 - (P.val * ρ).trace.re = 1 ∧
      traceNormH (ρ - P.val * ρ * P.val)
        (P.gentle_diff_hermitian ρ hρ.isHermitian) = 1) ∧
    (P.val = 1 → 1 - (P.val * ρ).trace.re = 0 ∧
      traceNormH (ρ - P.val * ρ * P.val)
        (P.gentle_diff_hermitian ρ hρ.isHermitian) = 0) := by
  set e : ℝ := 1 - (P.val * ρ).trace.re with he
  set X : Matrix d d ℂ := ρ - P.val * ρ * P.val with hX
  have h_herm : X.IsHermitian := P.gentle_diff_hermitian ρ hρ.isHermitian
  -- The acceptance probability is real.
  have hreal : (P.val * ρ).trace.im = 0 :=
    P.trace_Pρ_real ρ hρ.isHermitian
  -- Trace of the disturbance is exactly `e`.
  have htrace : X.trace = (e : ℂ) := by
    rw [hX, P.gentle_diff_trace, htr]
    apply Complex.ext <;> simp [he, hreal]
  -- `0 ≤ e`: the complementary sandwich is PSD with trace `e`.
  have he_nonneg : 0 ≤ e := by
    have hQ : 0 ≤ ((1 - P.val) * ρ * (1 - P.val)).trace.re :=
      trace_re_nonneg_of_psd (P.QρQ_psd ρ hρ)
    rw [P.trace_QρQ_eq] at hQ
    have hQe : ((1 - P.val) * ρ).trace.re = e := by
      rw [sub_mul, one_mul, trace_sub, htr]
      simp [he]
    rwa [hQe] at hQ
  -- `e ≤ 1`: the accepted sandwich is PSD, so acceptance is non-negative.
  have he_le_one : e ≤ 1 := by
    have hP : 0 ≤ (P.val * ρ * P.val).trace.re :=
      trace_re_nonneg_of_psd (P.PρP_psd ρ hρ)
    rw [P.trace_PρP_eq] at hP
    simp only [he]
    linarith
  -- Lower bound: eigenvalues of `X` sum to `e`, so `e ≤ ∑ |λᵢ|`.
  have hsum : ∑ i, h_herm.eigenvalues i = e := by
    have ht := h_herm.trace_eq_sum_eigenvalues
    rw [htrace] at ht
    have h2 : ((∑ i, h_herm.eigenvalues i : ℝ) : ℂ) = (e : ℂ) := by
      push_cast
      exact ht.symm
    exact_mod_cast h2
  have hlower : e ≤ traceNormH X h_herm := by
    unfold traceNormH
    rw [← hsum]
    exact (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
  -- Upper bound: upstream gentle measurement at `ε = e`.
  have hupper : traceNormH X h_herm ≤ 2 * Real.sqrt e :=
    gentle_measurement P ρ hρ htr e he_nonneg (by simp [he]) h_herm
  have hnorm_nonneg : 0 ≤ traceNormH X h_herm :=
    traceNormH_nonneg X h_herm
  -- Vanishing disturbance iff `e = 0`.
  have hnorm_zero_iff : traceNormH X h_herm = 0 ↔ e = 0 := by
    constructor
    · intro h
      linarith [hlower, he_nonneg]
    · intro h
      rw [h, Real.sqrt_zero, mul_zero] at hupper
      linarith [hnorm_nonneg, hupper]
  -- `e = 0` iff the projector leaves the state untouched.
  have he_zero_iff : e = 0 ↔ P.val * ρ * P.val = ρ := by
    constructor
    · intro h
      have hnorm : traceNormH X h_herm = 0 := hnorm_zero_iff.mpr h
      have heig : ∀ i, h_herm.eigenvalues i = 0 := by
        have hsum0 : ∑ i, |h_herm.eigenvalues i| = 0 := hnorm
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => abs_nonneg (h_herm.eigenvalues i))).mp hsum0
        intro i
        exact abs_eq_zero.mp (this i (Finset.mem_univ i))
      have hX0 : X = 0 := by
        have hdiag : diagonal (RCLike.ofReal (K := ℂ) ∘ h_herm.eigenvalues) = 0 := by
          ext i j
          by_cases hij : i = j <;> simp [diagonal, hij, heig]
        rw [h_herm.spectral_theorem, Unitary.conjStarAlgAut_apply, hdiag]
        simp
      have : ρ = P.val * ρ * P.val := by
        have h2 : ρ - P.val * ρ * P.val = 0 := hX0
        exact sub_eq_zero.mp h2
      exact this.symm
    · intro h
      have hacc : (P.val * ρ).trace.re = 1 := by
        rw [← P.trace_PρP_eq, h, htr]
        simp
      rw [he]; simp [hacc]
  refine ⟨⟨he_nonneg, he_le_one⟩, htrace, hlower, hupper,
    hnorm_zero_iff, he_zero_iff, ?_, ?_⟩
  · -- Zero projector endpoint: `e = 1`, disturbance exactly `1`.
    intro hP0
    constructor
    · rw [he]; simp [hP0]
    · have h1 : traceNormH ρ hρ.isHermitian = 1 :=
        traceNormH_density ρ hρ htr hρ.isHermitian
      simp only [hP0, zero_mul, mul_zero, sub_zero]
      exact h1
  · -- Identity projector endpoint: `e = 0`, disturbance exactly `0`.
    intro hP1
    constructor
    · have hacc : (P.val * ρ).trace.re = 1 := by
        rw [hP1, one_mul, htr]
        simp
      rw [he]; simp [hacc]
    · have h0 : traceNormH (0 : Matrix d d ℂ)
          (Matrix.isHermitian_zero) = 0 :=
        traceNormH_zero Matrix.isHermitian_zero
      simp only [hP1, one_mul, mul_one, sub_self]
      exact h0

end Contribution

#print axioms Contribution.result
