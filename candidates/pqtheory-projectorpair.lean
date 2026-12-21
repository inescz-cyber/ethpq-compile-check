import QuantumFoundations.MatrixMap.ProjectorPair
import QuantumFoundations.ForMathlib.Analysis.Matrix.PosSemidef
import Mathlib.Tactic

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Contribution

/-- **Exact angle, endpoint and degenerate frontier for a pair of
projectors in fixed position** (Summit T1.4 reusable library,
QuantumFoundations pin 5ecbeec2).

Upstream `QuantumFoundations.MatrixMap.ProjectorPair` proves, for
orthogonal projections `P Q` with `P * Q * P = a • P` and
`Q * P * Q = a • Q` for a real `a`, that `‖P - Q‖ ^ 2 = |1 - a|`
under the extra hypothesis `P ≠ 0`, and `‖P - Q‖ ^ 2 = 1 - a` under
the further hypothesis `a ≤ 1`. It does not say which values `a` can
take, whether the absolute value and the hypotheses can be removed,
what the endpoints `a = 0` and `a = 1` mean, whether `a` is
determined by the pair, or what happens when one or both projectors
vanish. This record closes that limitation exactly, for every finite
index type `n` (including empty types), every pair of orthogonal
projections `P Q` and every real `a` in fixed position:

1. If at least one projector is nonzero then `0 ≤ a ≤ 1` and
   `‖P - Q‖ ^ 2 = 1 - a`, with no absolute value and no one-sided
   hypothesis: the upstream hypotheses `P ≠ 0` and `a ≤ 1` are both
   removable, and the angle parameter ranges exactly over `[0, 1]`.
2. Under the same nondegeneracy, `‖P - Q‖ ^ 2 = 1` iff `a = 0` and
   `‖P - Q‖ ^ 2 = 0` iff `P = Q`.
3. `a = 1` forces `P = Q` unconditionally, and a nonzero pair with
   `P = Q` forces `a = 1`.
4. `a = 0` forces `P * Q = 0` and `Q * P = 0` unconditionally, and
   `P * Q = 0` forces `a = 0` unless both projectors vanish.
5. If exactly one projector vanishes then `a = 0`.
6. The angle parameter is uniquely determined by any nondegenerate
   pair, while for the doubly degenerate pair `P = Q = 0` every real
   `b` satisfies both fixed-position equations: the nondegeneracy
   hypothesis is sharp, and no range or norm formula can hold
   without it. -/
theorem result
    {n : Type} [Fintype n] [DecidableEq n] :
    ∀ (P Q : Matrix n n ℂ) (a : ℝ),
      Pᴴ = P → P * P = P → Qᴴ = Q → Q * Q = Q →
      P * Q * P = (a : ℂ) • P → Q * P * Q = (a : ℂ) • Q →
      ((P ≠ 0 ∨ Q ≠ 0) → 0 ≤ a ∧ a ≤ 1 ∧ ‖P - Q‖ ^ 2 = 1 - a) ∧
      ((P ≠ 0 ∨ Q ≠ 0) →
        (‖P - Q‖ ^ 2 = 1 ↔ a = 0) ∧ (‖P - Q‖ ^ 2 = 0 ↔ P = Q)) ∧
      (a = 1 → P = Q) ∧
      (P = Q → P ≠ 0 → a = 1) ∧
      (a = 0 → P * Q = 0 ∧ Q * P = 0) ∧
      (P * Q = 0 → a = 0 ∨ (P = 0 ∧ Q = 0)) ∧
      ((P = 0 ∧ Q ≠ 0 → a = 0) ∧ (Q = 0 ∧ P ≠ 0 → a = 0)) ∧
      ((P ≠ 0 ∨ Q ≠ 0) → ∀ b : ℝ,
        P * Q * P = (b : ℂ) • P → Q * P * Q = (b : ℂ) • Q → b = a) ∧
      (P = 0 → Q = 0 → ∀ b : ℝ,
        P * Q * P = (b : ℂ) • P ∧ Q * P * Q = (b : ℂ) • Q) := by
  intro P Q a hP hPP hQ hQQ hPQP hQPQ
  -- Both projectors are positive semidefinite: `P = Pᴴ * P`.
  have hPpsd : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hP, hPP] at h
  have hQpsd : Q.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Q
    rwa [hQ, hQQ] at h
  have htP : P.trace.im = 0 ∧ 0 ≤ P.trace.re :=
    ⟨(Complex.nonneg_iff.mp hPpsd.trace_nonneg).2.symm,
     (Complex.nonneg_iff.mp hPpsd.trace_nonneg).1⟩
  have htQ : Q.trace.im = 0 ∧ 0 ≤ Q.trace.re :=
    ⟨(Complex.nonneg_iff.mp hQpsd.trace_nonneg).2.symm,
     (Complex.nonneg_iff.mp hQpsd.trace_nonneg).1⟩
  have htPpos : P ≠ 0 → 0 < P.trace.re := by
    intro hne
    have htr : P.trace ≠ 0 :=
      fun h => hne (hPpsd.trace_eq_zero_iff.mp h)
    have hre : P.trace.re ≠ 0 := by
      intro h
      exact htr (Complex.ext h htP.1)
    exact lt_of_le_of_ne htP.2 (Ne.symm hre)
  have htQpos : Q ≠ 0 → 0 < Q.trace.re := by
    intro hne
    have htr : Q.trace ≠ 0 :=
      fun h => hne (hQpsd.trace_eq_zero_iff.mp h)
    have hre : Q.trace.re ≠ 0 := by
      intro h
      exact htr (Complex.ext h htQ.1)
    exact lt_of_le_of_ne htQ.2 (Ne.symm hre)
  have htrace_smul_re : ∀ (M : Matrix n n ℂ) (b : ℝ),
      ((b : ℂ) • M).trace.re = b * M.trace.re := by
    intro M b
    simp [Matrix.trace_smul]
  -- Gram identities: `P * Q * P = (Q * P)ᴴ * (Q * P)` is PSD, and
  -- `P - P * Q * P = ((1 - Q) * P)ᴴ * ((1 - Q) * P)` is PSD.
  have hgramP : (Q * P)ᴴ * (Q * P) = P * Q * P := by
    rw [Matrix.conjTranspose_mul, hP, hQ]
    have h : P * Q * (Q * P) = P * (Q * Q) * P := by noncomm_ring
    rw [h, hQQ]
  have hgramQ : (P * Q)ᴴ * (P * Q) = Q * P * Q := by
    rw [Matrix.conjTranspose_mul, hP, hQ]
    have h : Q * P * (P * Q) = Q * (P * P) * Q := by noncomm_ring
    rw [h, hPP]
  have hPQPpsd : (P * Q * P).PosSemidef := by
    rw [← hgramP]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hQPQpsd : (Q * P * Q).PosSemidef := by
    rw [← hgramQ]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsubP : (P - P * Q * P).PosSemidef := by
    have h1Q : (1 - Q)ᴴ = 1 - Q := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ]
    have hidem : (1 - Q) * (1 - Q) = 1 - Q := by
      have h : (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
      rw [hQQ] at h
      rw [h]
      abel
    have hgram : ((1 - Q) * P)ᴴ * ((1 - Q) * P) = P - P * Q * P := by
      rw [Matrix.conjTranspose_mul, hP, h1Q]
      have h : P * (1 - Q) * ((1 - Q) * P)
          = P * ((1 - Q) * (1 - Q)) * P := by noncomm_ring
      rw [h, hidem]
      have h2 : P * (1 - Q) * P = P * P - P * Q * P := by noncomm_ring
      rw [h2, hPP]
    rw [← hgram]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsubQ : (Q - Q * P * Q).PosSemidef := by
    have h1P : (1 - P)ᴴ = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
    have hidem : (1 - P) * (1 - P) = 1 - P := by
      have h : (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      rw [hPP] at h
      rw [h]
      abel
    have hgram : ((1 - P) * Q)ᴴ * ((1 - P) * Q) = Q - Q * P * Q := by
      rw [Matrix.conjTranspose_mul, hQ, h1P]
      have h : Q * (1 - P) * ((1 - P) * Q)
          = Q * ((1 - P) * (1 - P)) * Q := by noncomm_ring
      rw [h, hidem]
      have h2 : Q * (1 - P) * Q = Q * Q - Q * P * Q := by noncomm_ring
      rw [h2, hQQ]
    rw [← hgram]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  -- Trace prices: `tr (P * Q * P) = a * tr P` with both
  -- `a * tr P ≥ 0` and `tr P - a * tr P ≥ 0`, and symmetrically.
  have htrP : a * P.trace.re = (P * Q * P).trace.re := by
    rw [hPQP, htrace_smul_re]
  have htrQ : a * Q.trace.re = (Q * P * Q).trace.re := by
    rw [hQPQ, htrace_smul_re]
  have hgeP : 0 ≤ a * P.trace.re := by
    rw [htrP]
    exact (Complex.nonneg_iff.mp hPQPpsd.trace_nonneg).1
  have hgeQ : 0 ≤ a * Q.trace.re := by
    rw [htrQ]
    exact (Complex.nonneg_iff.mp hQPQpsd.trace_nonneg).1
  have hleP : a * P.trace.re ≤ P.trace.re := by
    have h := (Complex.nonneg_iff.mp hsubP.trace_nonneg).1
    rw [Matrix.trace_sub, Complex.sub_re, ← htrP] at h
    linarith
  have hleQ : a * Q.trace.re ≤ Q.trace.re := by
    have h := (Complex.nonneg_iff.mp hsubQ.trace_nonneg).1
    rw [Matrix.trace_sub, Complex.sub_re, ← htrQ] at h
    linarith
  have hrangeP : P ≠ 0 → 0 ≤ a ∧ a ≤ 1 := by
    intro hne
    have ht := htPpos hne
    constructor
    · exact nonneg_of_mul_nonneg_right (by rw [mul_comm]; exact hgeP) ht
    · have h : a * P.trace.re ≤ 1 * P.trace.re := by
        rwa [one_mul]
      exact le_of_mul_le_mul_right h ht
  have hrangeQ : Q ≠ 0 → 0 ≤ a ∧ a ≤ 1 := by
    intro hne
    have ht := htQpos hne
    constructor
    · exact nonneg_of_mul_nonneg_right (by rw [mul_comm]; exact hgeQ) ht
    · have h : a * Q.trace.re ≤ 1 * Q.trace.re := by
        rwa [one_mul]
      exact le_of_mul_le_mul_right h ht
  have hrange : (P ≠ 0 ∨ Q ≠ 0) → 0 ≤ a ∧ a ≤ 1 := by
    rintro (h | h)
    · exact hrangeP h
    · exact hrangeQ h
  have hnorm : (P ≠ 0 ∨ Q ≠ 0) → ‖P - Q‖ ^ 2 = 1 - a := by
    intro hne
    have ha := (hrange hne).2
    rcases hne with hP0 | hQ0
    · rw [Matrix.l2_opNorm_sub_sq_eq_of_mul_mul_eq hP hPP hQ hQQ
        hPQP hQPQ hP0, abs_of_nonneg (by linarith)]
    · have h := Matrix.l2_opNorm_sub_sq_eq_of_mul_mul_eq hQ hQQ hP hPP
        hQPQ hPQP hQ0
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - a)] at h
      have hsub : P - Q = -(Q - P) := by abel
      rw [hsub, norm_neg]
      exact h
  have ha1 : a = 1 → P = Q := by
    intro ha
    by_cases hP0 : P = 0
    · subst hP0
      rw [ha] at hQPQ
      simp at hQPQ
      exact hQPQ
    · have h := hnorm (Or.inl hP0)
      rw [ha] at h
      have h0 : ‖P - Q‖ = 0 := by
        have h2 : ‖P - Q‖ ^ 2 = 0 := by rw [h]; norm_num
        exact (pow_eq_zero_iff two_ne_zero).mp h2
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hPQeq : P = Q → P ≠ 0 → a = 1 := by
    intro hPQ hP0
    subst hPQ
    rw [hPP, hPP] at hPQP
    have htr := congrArg (fun M : Matrix n n ℂ => M.trace.re) hPQP
    rw [htrace_smul_re] at htr
    have ht := htPpos hP0
    have h : a * P.trace.re = 1 * P.trace.re := by
      rw [one_mul]
      exact htr.symm
    exact mul_right_cancel₀ (ne_of_gt ht) h
  have ha0 : a = 0 → P * Q = 0 ∧ Q * P = 0 := by
    intro ha
    have hPQP0 : P * Q * P = 0 := by
      rw [hPQP, ha]
      simp
    have hQPQ0 : Q * P * Q = 0 := by
      rw [hQPQ, ha]
      simp
    constructor
    · apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [hgramQ, hQPQ0, Matrix.trace_zero]
    · apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [hgramP, hPQP0, Matrix.trace_zero]
  have hPQ0 : P * Q = 0 → a = 0 ∨ (P = 0 ∧ Q = 0) := by
    intro hPQ
    by_cases hP0 : P = 0
    · by_cases hQ0 : Q = 0
      · exact Or.inr ⟨hP0, hQ0⟩
      · left
        have h0 : Q * P * Q = 0 := by rw [hP0]; simp
        rw [hQPQ] at h0
        have htr := congrArg (fun M : Matrix n n ℂ => M.trace.re) h0
        rw [htrace_smul_re] at htr
        simp at htr
        have ht := htQpos hQ0
        rcases htr with h | h
        · exact h
        · exact absurd h (ne_of_gt ht)
    · left
      have h0 : P * Q * P = 0 := by
        have h : P * Q * P = (P * Q) * P := rfl
        rw [h, hPQ, Matrix.zero_mul]
      rw [hPQP] at h0
      have htr := congrArg (fun M : Matrix n n ℂ => M.trace.re) h0
      rw [htrace_smul_re] at htr
      simp at htr
      have ht := htPpos hP0
      rcases htr with h | h
      · exact h
      · exact absurd h (ne_of_gt ht)
  have hdeg : (P = 0 ∧ Q ≠ 0 → a = 0) ∧ (Q = 0 ∧ P ≠ 0 → a = 0) := by
    constructor
    · rintro ⟨hP0, hQ0⟩
      have h0 : Q * P * Q = 0 := by rw [hP0]; simp
      rw [hQPQ] at h0
      have htr := congrArg (fun M : Matrix n n ℂ => M.trace.re) h0
      rw [htrace_smul_re] at htr
      simp at htr
      have ht := htQpos hQ0
      rcases htr with h | h
      · exact h
      · exact absurd h (ne_of_gt ht)
    · rintro ⟨hQ0, hP0⟩
      have h0 : P * Q * P = 0 := by rw [hQ0]; simp
      rw [hPQP] at h0
      have htr := congrArg (fun M : Matrix n n ℂ => M.trace.re) h0
      rw [htrace_smul_re] at htr
      simp at htr
      have ht := htPpos hP0
      rcases htr with h | h
      · exact h
      · exact absurd h (ne_of_gt ht)
  have huniq : (P ≠ 0 ∨ Q ≠ 0) → ∀ b : ℝ,
      P * Q * P = (b : ℂ) • P → Q * P * Q = (b : ℂ) • Q → b = a := by
    intro hne b hbP hbQ
    rcases hne with hP0 | hQ0
    · have htr := congrArg (fun M : Matrix n n ℂ => M.trace.re) hbP
      rw [htrace_smul_re, ← htrP] at htr
      exact (mul_right_cancel₀ (ne_of_gt (htPpos hP0)) htr).symm
    · have htr := congrArg (fun M : Matrix n n ℂ => M.trace.re) hbQ
      rw [htrace_smul_re, ← htrQ] at htr
      exact (mul_right_cancel₀ (ne_of_gt (htQpos hQ0)) htr).symm
  refine ⟨fun hne => ⟨(hrange hne).1, (hrange hne).2, hnorm hne⟩,
    ?_, ha1, hPQeq, ha0, hPQ0, hdeg, huniq, ?_⟩
  · intro hne
    have h := hnorm hne
    constructor
    · rw [h]
      constructor <;> intro hh <;> linarith
    · rw [h]
      constructor
      · intro hh
        exact ha1 (by linarith)
      · intro hPQ
        rcases hne with hP0 | hQ0
        · have := hPQeq hPQ hP0
          linarith
        · have hP0 : P ≠ 0 := by
            rw [hPQ]
            exact hQ0
          have := hPQeq hPQ hP0
          linarith
  · intro hP0 hQ0 b
    simp [hP0, hQ0]

end Contribution

#print axioms Contribution.result

open Lean in
partial def canonSize : Expr → Nat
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
  let env ← getEnv
  match env.find? n.getId with
  | some info => logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
  | none => logError m!"not found {n.getId}"
#canon_size Contribution.result
