import QuantumFoundations.FuchsVanDeGraaf
import QuantumFoundations.GentleMeasurement
import Mathlib.Tactic

namespace Contribution

open Quantum Quantum.FuchsVanDeGraaf Quantum.GentleMeasurement
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The trace of a product of two Hermitian matrices is real. -/
private lemma trace_mul_im_zero {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have hconj : (A * B)ᴴ = B * A := by
    rw [Matrix.conjTranspose_mul, hA.eq, hB.eq]
  have h1 : (A * B)ᴴ.trace = starRingEnd ℂ ((A * B).trace) :=
    Matrix.trace_conjTranspose _
  rw [hconj, Matrix.trace_mul_comm] at h1
  exact Complex.conj_eq_iff_im.mp h1.symm

/-- A self-adjoint idempotent matrix is positive semidefinite. -/
private lemma projector_psd {Q : Matrix d d ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) :
    Q.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Q
  rw [hQ, hQQ] at h
  exact h

/-- Conjugation by a unitary is injective. -/
private lemma conj_inj {U A B : Matrix d d ℂ}
    (h1 : star U * U = 1) (h2 : U * star U = 1)
    (h : U * A * star U = U * B * star U) : A = B := by
  have key : ∀ M : Matrix d d ℂ, star U * (U * M * star U) * U = M := by
    intro M
    calc star U * (U * M * star U) * U
        = (star U * U) * M * (star U * U) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [h1]; simp
  have h' := congrArg (fun M => star U * M * U) h
  rw [key, key] at h'
  exact h'

/-- For a function summing to zero, the sum of positive parts equals half
the sum of absolute values. -/
private lemma sum_pos_eq_half_abs {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hsum : ∑ i, f i = 0) :
    ∑ i, (if 0 ≤ f i then f i else 0) = (1 / 2 : ℝ) * ∑ i, |f i| := by
  have h1 : ∑ i, |f i| = ∑ i, (if 0 ≤ f i then f i else 0) +
      ∑ i, (if 0 ≤ f i then 0 else -(f i)) := by
    rw [← Finset.sum_add_distrib]; congr 1; funext i
    by_cases h : 0 ≤ f i
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have h2 : ∑ i, f i = ∑ i, (if 0 ≤ f i then f i else 0) -
      ∑ i, (if 0 ≤ f i then 0 else -(f i)) := by
    rw [← Finset.sum_sub_distrib]; congr 1; funext i
    by_cases h : 0 ≤ f i
    · simp [h]
    · simp [h]
  rw [hsum] at h2
  linarith

/-- The spectral projection of a traceless Hermitian matrix onto its
nonnegative eigenspace is a projector attaining half the trace norm. -/
private lemma exists_spectral_projector (X : Matrix d d ℂ) (hX : X.IsHermitian)
    (htr : X.trace = 0) :
    ∃ E : Matrix d d ℂ, Eᴴ = E ∧ E * E = E ∧
      (E * X).trace.re = (1 / 2 : ℝ) * traceNormH X hX := by
  set U : Matrix d d ℂ := (hX.eigenvectorUnitary : Matrix d d ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  set σ : d → ℂ := fun i => if 0 ≤ hX.eigenvalues i then 1 else 0 with hσdef
  set E : Matrix d d ℂ := U * Matrix.diagonal σ * star U with hEdef
  have hσ : Matrix.diagonal σ * Matrix.diagonal σ = Matrix.diagonal σ := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; simp only [hσdef]; split_ifs <;> simp
  have hσs : star σ = σ := by
    funext i; simp only [hσdef, Pi.star_apply]; split_ifs <;> simp
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [hEdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      ← Matrix.star_eq_conjTranspose (star U), star_star,
      Matrix.diagonal_conjTranspose, hσs, Matrix.mul_assoc,
      Matrix.star_eq_conjTranspose]
  · calc E * E
        = U * (Matrix.diagonal σ * (star U * U) * Matrix.diagonal σ) * star U := by
          rw [hEdef]; simp only [Matrix.mul_assoc]
      _ = E := by rw [hUU, Matrix.mul_one, hσ, hEdef]
  · have hXspec : X = U * Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) *
        star U := by
      have h := hX.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h
    have hEX : E * X = U * (Matrix.diagonal σ *
        Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)) * star U := by
      calc E * X
          = U * (Matrix.diagonal σ * (star U * U) *
              Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)) * star U := by
            conv_lhs => rw [hEdef, hXspec]
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal σ *
              Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)) * star U := by
            rw [hUU, Matrix.mul_one]
    have htrE : (E * X).trace =
        ∑ i, σ i * (hX.eigenvalues i : ℂ) := by
      rw [hEX, Matrix.trace_mul_cycle, hUU, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      apply Finset.sum_congr rfl
      intro i _
      simp [Function.comp_apply]
    have hsum : ∑ i, hX.eigenvalues i = 0 := by
      have h := hX.trace_eq_sum_eigenvalues
      rw [htr] at h
      have h2 : ((∑ i, hX.eigenvalues i : ℝ) : ℂ) = 0 := by
        push_cast; exact h.symm
      exact_mod_cast h2
    rw [htrE, Complex.re_sum]
    have hterm : ∀ i : d, (σ i * (hX.eigenvalues i : ℂ)).re =
        if 0 ≤ hX.eigenvalues i then hX.eigenvalues i else 0 := by
      intro i
      simp only [hσdef]
      split_ifs with h
      · simp
      · simp
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    unfold traceNormH
    exact sum_pos_eq_half_abs _ hsum

/-- A positive semidefinite idempotent matrix of unit trace is a pure
state: an outer product of a single vector with itself. -/
private lemma exists_outer (P : Matrix d d ℂ) (hP : P.PosSemidef)
    (hidem : P * P = P) (hPtr : P.trace = 1) :
    ∃ ψ : d → ℂ, P = Matrix.vecMulVec ψ (star ψ) := by
  set hPh := hP.isHermitian with hPhdef
  set μ := hPh.eigenvalues with hμdef
  set U : Matrix d d ℂ := (hPh.eigenvectorUnitary : Matrix d d ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hPh.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hPh.eigenvectorUnitary
  have hμnn : ∀ i, 0 ≤ μ i := fun i => hP.eigenvalues_nonneg i
  have hμsum : ∑ i, μ i = 1 := by
    have h := hPh.trace_eq_sum_eigenvalues
    rw [hPtr] at h
    have h2 : ((∑ i, μ i : ℝ) : ℂ) = 1 := by push_cast; exact h.symm
    exact_mod_cast h2
  have hPspec : P = U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U := by
    have h := hPh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hdiag : Matrix.diagonal (fun i => (μ i : ℂ)) *
      Matrix.diagonal (fun i => (μ i : ℂ)) =
      Matrix.diagonal (fun i => (μ i : ℂ)) := by
    apply conj_inj hUU hUU'
    calc U * (Matrix.diagonal (fun i => (μ i : ℂ)) *
          Matrix.diagonal (fun i => (μ i : ℂ))) * star U
        = (U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U) *
            (U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (star U) U
            (Matrix.diagonal (fun i => (μ i : ℂ)) * star U), hUU, Matrix.one_mul]
      _ = P * P := by rw [← hPspec]
      _ = U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U := by
          rw [hidem, hPspec]
  have hμidem : ∀ i, μ i * μ i = μ i := by
    intro i
    have h := congr_fun (congr_fun hdiag i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at h
    have h2 : ((μ i * μ i : ℝ) : ℂ) = (μ i : ℂ) := by push_cast; exact h
    exact_mod_cast h2
  have hμ01 : ∀ i, μ i = 0 ∨ μ i = 1 := by
    intro i
    by_cases h : μ i = 0
    · exact Or.inl h
    · right
      have h2 : μ i * μ i = μ i * 1 := by
        rw [mul_one]; exact hμidem i
      exact mul_left_cancel₀ h h2
  obtain ⟨i0, hi0⟩ : ∃ i, μ i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    rw [Finset.sum_congr rfl (fun i _ => hcon i)] at hμsum
    simp at hμsum
  have hμi0 : μ i0 = 1 := (hμ01 i0).resolve_left hi0
  have hμother : ∀ i, i ≠ i0 → μ i = 0 := by
    intro i hi
    rcases hμ01 i with h | h
    · exact h
    · exfalso
      have hle : ∑ j ∈ ({i0, i} : Finset d), μ j ≤ ∑ j, μ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => hμnn j)
      rw [Finset.sum_pair (Ne.symm hi), hμi0, h, hμsum] at hle
      norm_num at hle
  set e : d → ℂ := Pi.single i0 1 with hedef
  have hD : Matrix.diagonal (fun i => (μ i : ℂ)) =
      Matrix.vecMulVec e (star e) := by
    ext i j
    by_cases hi : i = i0 <;> by_cases hj : j = i0
    · subst hi; subst hj
      simp [hedef, hμi0, Matrix.vecMulVec_apply]
    · subst hi
      simp [hedef, Matrix.diagonal_apply_ne _ (Ne.symm hj), Matrix.vecMulVec_apply,
        Pi.single_apply, hj]
    · subst hj
      simp [hedef, Matrix.diagonal_apply_ne _ hi, Matrix.vecMulVec_apply,
        Pi.single_apply, hi]
    · by_cases hij : i = j
      · subst hij
        simp [hedef, Matrix.vecMulVec_apply, Pi.single_apply, hi,
          hμother i hi]
      · simp [hedef, Matrix.diagonal_apply_ne _ hij, Matrix.vecMulVec_apply,
          Pi.single_apply, hi, hj]
  refine ⟨U *ᵥ e, ?_⟩
  have hstar : (star e) ᵥ* star U = star (U *ᵥ e) := by
    ext l
    simp only [hedef, Matrix.vecMul, Matrix.mulVec, dotProduct,
      Pi.star_apply, Matrix.star_apply, RCLike.star_def]
    simp [Pi.single_apply]
  calc P = U * Matrix.vecMulVec e (star e) * star U := by rw [hPspec, hD]
    _ = Matrix.vecMulVec (U *ᵥ e) (star (U *ᵥ e)) := by
        rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hstar]

/-- Sandwiching any matrix between two copies of a pure projector
collapses it to a scalar multiple of the projector. -/
private lemma sandwich_eq {P E : Matrix d d ℂ} {ψ : d → ℂ}
    (hP : P = Matrix.vecMulVec ψ (star ψ)) :
    P * E * P = (E * P).trace • P := by
  have hscalar : (E * P).trace = ((star ψ) ᵥ* E) ⬝ᵥ ψ := by
    rw [hP, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, dotProduct, Matrix.vecMul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hP, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← hscalar, hP]
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- One Cauchy–Schwarz block estimate: for a projector `Q`, a pure
projector `P` and a density matrix `ρ`,
`|tr(QPρ)|² ≤ tr(QP) · tr(Qρ) · tr(Pρ)`. -/
private lemma term_bound {P ρ Q : Matrix d d ℂ} {ψ : d → ℂ}
    (hρ : ρ.PosSemidef) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hP : P = Matrix.vecMulVec ψ (star ψ))
    (hPh : P.IsHermitian) (hρh : ρ.IsHermitian) :
    Complex.normSq (Q * P * ρ).trace ≤
      (Q * P).trace.re * (Q * ρ).trace.re * (P * ρ).trace.re := by
  have hQherm : Q.IsHermitian := hQh
  have hcs := trace_product_cs_bound (ρ := ρ) (A := Q * P) (B := Q) hρ
  rw [hQh, Matrix.conjTranspose_mul, hPh.eq, hQh] at hcs
  have hL : (Q * P * ρ * Q).trace = (Q * P * ρ).trace := by
    calc (Q * P * ρ * Q).trace = (Q * (Q * P * ρ)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Q * P * ρ).trace := by
          congr 1
          simp only [← Matrix.mul_assoc, hQQ]
  have hR2 : (Q * ρ * Q).trace = (Q * ρ).trace := by
    calc (Q * ρ * Q).trace = (ρ * Q * Q).trace := by
          rw [show Q * ρ * Q = Q * (ρ * Q) by rw [Matrix.mul_assoc]]
          exact Matrix.trace_mul_comm _ _
      _ = (ρ * Q).trace := by
          congr 1
          rw [Matrix.mul_assoc, hQQ]
      _ = (Q * ρ).trace := Matrix.trace_mul_comm _ _
  have hR1 : (Q * P * ρ * (P * Q)).trace = (Q * P).trace * (P * ρ).trace := by
    calc (Q * P * ρ * (P * Q)).trace
        = (Q * P * ρ * P).trace := by
          rw [show Q * P * ρ * (P * Q) = (Q * P * ρ * P) * Q by
            simp only [Matrix.mul_assoc]]
          calc ((Q * P * ρ * P) * Q).trace = (Q * (Q * P * ρ * P)).trace :=
                Matrix.trace_mul_comm _ _
            _ = (Q * P * ρ * P).trace := by
                congr 1
                simp only [← Matrix.mul_assoc, hQQ]
      _ = (ρ * P * Q * P).trace := by
          rw [show Q * P * ρ * P = (Q * P) * (ρ * P) by
            simp only [Matrix.mul_assoc]]
          rw [Matrix.trace_mul_comm]
          congr 1
          simp only [Matrix.mul_assoc]
      _ = ((P * Q * P) * ρ).trace := by
          rw [show ρ * P * Q * P = ρ * (P * Q * P) by
            simp only [Matrix.mul_assoc]]
          exact Matrix.trace_mul_comm _ _
      _ = (Q * P).trace * (P * ρ).trace := by
          rw [sandwich_eq hP, smul_mul_assoc, Matrix.trace_smul,
            smul_eq_mul]
  rw [hL, hR1, hR2] at hcs
  have hre : ((Q * P).trace * (P * ρ).trace).re =
      (Q * P).trace.re * (P * ρ).trace.re := by
    rw [Complex.mul_re, trace_mul_im_zero hQherm hPh,
      trace_mul_im_zero hPh hρh]
    ring
  rw [hre] at hcs
  calc Complex.normSq (Q * P * ρ).trace
      ≤ (Q * P).trace.re * (P * ρ).trace.re * (Q * ρ).trace.re := hcs
    _ = (Q * P).trace.re * (Q * ρ).trace.re * (P * ρ).trace.re := by ring


/-- Pure real algebra closing the hard direction: from
`F ≤ √F · (√a√r + √(1-a)√(1-r))` with `a, r ∈ [0,1]` and `F ≥ 0`,
`(a - r)² ≤ 1 - F` by AM–GM. -/
private lemma algebra_bound {a r F : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hF0 : 0 ≤ F)
    (hFS : F ≤ Real.sqrt F * (Real.sqrt a * Real.sqrt r +
      Real.sqrt (1 - a) * Real.sqrt (1 - r))) :
    (a - r) ^ 2 ≤ 1 - F := by
  set S : ℝ := Real.sqrt a * Real.sqrt r +
    Real.sqrt (1 - a) * Real.sqrt (1 - r) with hSdef
  have hFle : F ≤ S ^ 2 := by
    by_cases hF : F = 0
    · rw [hF]; positivity
    · have hpos : 0 < Real.sqrt F :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne hF0 (Ne.symm hF))
      have hle : Real.sqrt F ≤ S := by
        apply le_of_mul_le_mul_left _ hpos
        calc Real.sqrt F * Real.sqrt F = F := Real.mul_self_sqrt hF0
          _ ≤ Real.sqrt F * S := hFS
      calc F = (Real.sqrt F) ^ 2 := (Real.sq_sqrt hF0).symm
        _ ≤ S ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg F) hle 2
  have hprod : (Real.sqrt a * Real.sqrt r) *
      (Real.sqrt (1 - a) * Real.sqrt (1 - r)) =
      Real.sqrt (a * (1 - a)) * Real.sqrt (r * (1 - r)) := by
    rw [← Real.sqrt_mul ha0, ← Real.sqrt_mul (by linarith : (0:ℝ) ≤ 1 - a),
      ← Real.sqrt_mul (mul_nonneg ha0 hr0),
      ← Real.sqrt_mul (mul_nonneg ha0 (by linarith : (0:ℝ) ≤ 1 - a))]
    congr 1
    ring
  have hAM : 2 * ((Real.sqrt a * Real.sqrt r) *
      (Real.sqrt (1 - a) * Real.sqrt (1 - r))) ≤
      a * (1 - a) + r * (1 - r) := by
    rw [hprod]
    have h := sq_nonneg (Real.sqrt (a * (1 - a)) - Real.sqrt (r * (1 - r)))
    have hsq1 : (Real.sqrt (a * (1 - a))) ^ 2 = a * (1 - a) :=
      Real.sq_sqrt (mul_nonneg ha0 (by linarith : (0:ℝ) ≤ 1 - a))
    have hsq2 : (Real.sqrt (r * (1 - r))) ^ 2 = r * (1 - r) :=
      Real.sq_sqrt (mul_nonneg hr0 (by linarith : (0:ℝ) ≤ 1 - r))
    nlinarith [h, hsq1, hsq2]
  have hS2 : S ^ 2 = a * r + (1 - a) * (1 - r) +
      2 * ((Real.sqrt a * Real.sqrt r) *
        (Real.sqrt (1 - a) * Real.sqrt (1 - r))) := by
    rw [hSdef]
    have h1 : (Real.sqrt a * Real.sqrt r) ^ 2 = a * r := by
      rw [mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt hr0]
    have h2 : (Real.sqrt (1 - a) * Real.sqrt (1 - r)) ^ 2 =
        (1 - a) * (1 - r) := by
      rw [mul_pow, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - a),
        Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - r)]
    nlinarith [h1, h2]
  nlinarith [hFle, hAM, hS2]

/-- **Hard Fuchs–van de Graaf direction for a pure target**:
`traceDist P ρ ≤ √(1 - F(P, ρ))`. -/
private lemma hard_direction (P ρ : Matrix d d ℂ)
    (hP : P.PosSemidef) (hidem : P * P = P) (hPtr : P.trace = 1)
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hherm : (P - ρ).IsHermitian) :
    traceDist P ρ hP hρ hherm ≤ Real.sqrt (1 - fidelityPure P ρ) := by
  obtain ⟨ψ, hψ⟩ := exists_outer P hP hidem hPtr
  have htrX : (P - ρ).trace = 0 := by
    rw [Matrix.trace_sub, hPtr, hρtr, sub_self]
  obtain ⟨E, hEh, hEE, hEtr⟩ := exists_spectral_projector (P - ρ) hherm htrX
  set Q : Matrix d d ℂ := 1 - E with hQdef
  have hQh : Qᴴ = Q := by
    rw [hQdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hEh]
  have hQQ : Q * Q = Q := by
    rw [hQdef, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      hEE, sub_self, sub_zero]
  set a : ℝ := (E * P).trace.re with hadef
  set r : ℝ := (E * ρ).trace.re with hrdef
  set F : ℝ := fidelityPure P ρ with hFdef
  have hF_eq : F = (P * ρ).trace.re := rfl
  have hQP : (Q * P).trace.re = 1 - a := by
    have h : Q * P = P - E * P := by
      rw [hQdef, Matrix.sub_mul, Matrix.one_mul]
    rw [h, Matrix.trace_sub, hPtr]
    simp only [Complex.sub_re, Complex.one_re, ← hadef]
  have hQρ : (Q * ρ).trace.re = 1 - r := by
    have h : Q * ρ = ρ - E * ρ := by
      rw [hQdef, Matrix.sub_mul, Matrix.one_mul]
    rw [h, Matrix.trace_sub, hρtr]
    simp only [Complex.sub_re, Complex.one_re, ← hrdef]
  have sandwich_nonneg : ∀ (Q' M : Matrix d d ℂ), Q'ᴴ = Q' → Q' * Q' = Q' →
      M.PosSemidef → 0 ≤ (Q' * M).trace.re := by
    intro Q' M hQ'h hQ'Q' hM
    have hpsd : (Q' * M * Q').PosSemidef := by
      rw [show Q' * M * Q' = Q'ᴴ * M * Q' by rw [hQ'h]]
      exact hM.conjTranspose_mul_mul_same Q'
    have htr : (Q' * M * Q').trace = (Q' * M).trace := by
      calc (Q' * M * Q').trace = (Q' * (Q' * M)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Q' * M).trace := by
            congr 1
            simp only [← Matrix.mul_assoc, hQ'Q']
    rw [← htr]
    exact trace_re_nonneg_of_psd hpsd
  have ha0 : 0 ≤ a := sandwich_nonneg E P hEh hEE hP
  have hr0 : 0 ≤ r := sandwich_nonneg E ρ hEh hEE hρ
  have ha1 : a ≤ 1 := by
    have h := sandwich_nonneg Q P hQh hQQ hP
    rw [hQP] at h; linarith
  have hr1 : r ≤ 1 := by
    have h := sandwich_nonneg Q ρ hQh hQQ hρ
    rw [hQρ] at h; linarith
  have hF0 : 0 ≤ F := by
    rw [hF_eq]
    exact sandwich_nonneg P ρ hP.isHermitian.eq hidem hρ
  have hD : traceDist P ρ hP hρ hherm = a - r := by
    unfold traceDist
    rw [← hEtr, Matrix.mul_sub, Matrix.trace_sub]
    simp only [Complex.sub_re, ← hadef, ← hrdef]
  have ht1 : Complex.normSq (E * P * ρ).trace ≤ a * r * F :=
    term_bound hρ hEh hEE hψ hP.isHermitian hρ.isHermitian
  have ht2 : Complex.normSq (Q * P * ρ).trace ≤ (1 - a) * (1 - r) * F := by
    have h := term_bound hρ hQh hQQ hψ hP.isHermitian hρ.isHermitian
    rw [hQP, hQρ] at h
    exact h
  have ht1re : (E * P * ρ).trace.re ≤ Real.sqrt a * Real.sqrt r * Real.sqrt F := by
    have h := Complex.re_le_sqrt_of_normSq_le ht1
    rwa [Real.sqrt_mul (mul_nonneg ha0 hr0), Real.sqrt_mul ha0] at h
  have ht2re : (Q * P * ρ).trace.re ≤
      Real.sqrt (1 - a) * Real.sqrt (1 - r) * Real.sqrt F := by
    have h := Complex.re_le_sqrt_of_normSq_le ht2
    rwa [Real.sqrt_mul (mul_nonneg (by linarith) (by linarith)),
      Real.sqrt_mul (by linarith)] at h
  have hFsplit : F = (E * P * ρ).trace.re + (Q * P * ρ).trace.re := by
    have h : E * P * ρ + Q * P * ρ = P * ρ := by
      rw [← Matrix.add_mul, ← Matrix.add_mul, hQdef,
        add_comm E (1 - E), sub_add_cancel, Matrix.one_mul]
    rw [hF_eq, ← h, Matrix.trace_add, Complex.add_re]
  have hFS : F ≤ Real.sqrt F * (Real.sqrt a * Real.sqrt r +
      Real.sqrt (1 - a) * Real.sqrt (1 - r)) := by
    calc F = (E * P * ρ).trace.re + (Q * P * ρ).trace.re := hFsplit
      _ ≤ Real.sqrt a * Real.sqrt r * Real.sqrt F +
            Real.sqrt (1 - a) * Real.sqrt (1 - r) * Real.sqrt F :=
          add_le_add ht1re ht2re
      _ = Real.sqrt F * (Real.sqrt a * Real.sqrt r +
            Real.sqrt (1 - a) * Real.sqrt (1 - r)) := by ring
  have hsq : (a - r) ^ 2 ≤ 1 - F :=
    algebra_bound ha0 ha1 hr0 hr1 hF0 hFS
  rw [hD]
  exact Real.le_sqrt_of_sq_le hsq

/-- Explicit PSD check for a `2 × 2` matrix whose quadratic form is a
scaled squared modulus. -/
private lemma psd_fin_two {M : Matrix (Fin 2) (Fin 2) ℂ} {c : ℝ} {u v : ℂ}
    (hM : M = !![c * (starRingEnd ℂ u * u), c * (starRingEnd ℂ u * v);
      c * (starRingEnd ℂ v * u), c * (starRingEnd ℂ v * v)])
    (hc : 0 ≤ c) : M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hM, Matrix.conjTranspose_apply] <;> exact Or.inl (mul_comm _ _)
  · have hquad : star x ⬝ᵥ M *ᵥ x =
        ((c * Complex.normSq (u * x 0 + v * x 1) : ℝ) : ℂ) := by
      rw [hM]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Pi.star_apply, RCLike.star_def]
      rw [Complex.ext_iff]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      constructor <;> ring
    rw [hquad]
    exact_mod_cast mul_nonneg hc (Complex.normSq_nonneg _)

theorem result :
    (∀ {d : Type*} [Fintype d] [DecidableEq d]
      (P ρ : Matrix d d ℂ) (hP : P.PosSemidef) (hidem : P * P = P)
      (hPtr : P.trace = 1) (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
      (hherm : (P - ρ).IsHermitian),
      traceDist P ρ hP hρ hherm
        ≤ Real.sqrt (1 - fidelityPure P ρ))
    ∧ (∃ (P ρ : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.PosSemidef)
        (_hidem : P * P = P) (_hPtr : P.trace = 1) (hρ : ρ.PosSemidef)
        (_hρtr : ρ.trace = 1) (hherm : (P - ρ).IsHermitian),
        fidelityPure P ρ = 9 / 25
        ∧ traceDist P ρ hP hρ hherm = 4 / 5) := by
  refine ⟨fun P ρ hP hidem hPtr hρ hρtr hherm =>
    hard_direction P ρ hP hidem hPtr hρ hρtr hherm, ?_⟩
  -- Sharpness witness: `P = diag(1, 0)`, `ρ = |ψ⟩⟨ψ|`, `ψ = (3/5, 4/5)`.
  set P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0] with hPdef
  set ρ : Matrix (Fin 2) (Fin 2) ℂ := !![9/25, 12/25; 12/25, 16/25] with hρdef
  have hPpsd : P.PosSemidef := by
    apply psd_fin_two (c := 1) (u := 1) (v := 0) (hc := by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hPdef, Complex.ext_iff] <;> norm_num
  have hρpsd : ρ.PosSemidef := by
    apply psd_fin_two (c := 1/25) (u := 3) (v := 4) (hc := by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hρdef, Complex.ext_iff] <;> norm_num
  have hidem : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hPdef, Matrix.mul_apply, Fin.sum_univ_two]
  have hPtr : P.trace = 1 := by
    simp [hPdef, Matrix.trace, Fin.sum_univ_two]
  have hρtr : ρ.trace = 1 := by
    simp [hρdef, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hherm : (P - ρ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hPdef, hρdef, Matrix.conjTranspose_apply, Matrix.sub_apply] <;>
      norm_num
  have hF : fidelityPure P ρ = 9 / 25 := by
    simp [fidelityPure, hPdef, hρdef, Matrix.trace, Fin.sum_univ_two,
      Matrix.mul_apply]
  refine ⟨P, ρ, hPpsd, hidem, hPtr, hρpsd, hρtr, hherm, hF, ?_⟩
  apply le_antisymm
  · have h := hard_direction P ρ hPpsd hidem hPtr hρpsd hρtr hherm
    rw [hF] at h
    have hsqrt : Real.sqrt (1 - (9/25 : ℝ)) = 4 / 5 := by
      rw [show (1 - (9/25 : ℝ)) = (4/5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rwa [hsqrt] at h
  · -- Lower bound from the explicit Helstrom effect
    -- `E = (1/10) [[9, -3], [-3, 1]]`, the spectral projection of `P - ρ`.
    set E : Matrix (Fin 2) (Fin 2) ℂ := !![9/10, -3/10; -3/10, 1/10] with hEdef
    have hEpsd : E.PosSemidef := by
      apply psd_fin_two (c := 1/10) (u := 3) (v := -1) (hc := by norm_num)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hEdef, Complex.ext_iff] <;> norm_num
    have hQEpsd : (1 - E).PosSemidef := by
      apply psd_fin_two (c := 1/10) (u := 1) (v := 3) (hc := by norm_num)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hEdef, Matrix.sub_apply, Matrix.one_apply, Complex.ext_iff] <;> norm_num
    have htr0 : (P - ρ).trace = 0 := by
      rw [Matrix.trace_sub, hPtr, hρtr, sub_self]
    have hbound := effect_trace_le (P - ρ) hherm htr0 E ⟨hEpsd, hQEpsd⟩
    have hval : (E * (P - ρ)).trace.re = 4 / 5 := by
      simp [hEdef, hPdef, hρdef, Matrix.trace, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.sub_apply]
      norm_num
    rw [hval] at hbound
    unfold traceDist
    exact hbound

end Contribution

#print axioms Contribution.result
