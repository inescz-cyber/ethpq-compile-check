-- DRAFT statement only. UNVERIFIED: not compiled (no Lean toolchain on
-- this VM), not ported to Boundary/rootPoly definitions of pq-theory
-- #113/#929. Do not submit as-is.
import Mathlib

namespace Gelombang2Theory

/-- Locator of a support, as in #929: `∏ x ∈ B, (X - x)`. -/
noncomputable def locator {F : Type*} [Field F] (B : Finset F) : Polynomial F :=
  ∏ x ∈ B, (Polynomial.X - Polynomial.C x)

/-- Three locators lie on one affine polynomial line. -/
def Collinear {F : Type*} [Field F] (R : Fin 3 → Polynomial F) : Prop :=
  ∃ P Q : Polynomial F, ∃ t : Fin 3 → F,
    ∀ i, R i = P + Polynomial.C (t i) * Q

/-- Target theorem (proof outline in README): consecutive blocks of
size `r ≥ 2` have non-collinear locators whenever `0, …, 3r-1` are
distinct in `F` and `r^3 * (r-1) ≠ 0` in `F`. Key coefficient facts:
coeff of `X^(r-1)` in the two differences is `-r^2`, `-2r^2`;
second difference of `X^(r-2)` coefficients is `r^3 (r-1)`. -/
theorem block_locators_noncollinear
    {F : Type*} [Field F] {r : ℕ} (hr : 2 ≤ r)
    (hdist : Function.Injective (fun i : Fin (3 * r) => (i.val : F)))
    (hchar : ((r : F))^3 * ((r : F) - 1) ≠ 0) :
    ¬ Collinear (fun j : Fin 3 =>
      locator (Finset.image (fun i : Fin r => ((j.val * r + i.val : ℕ) : F))
        Finset.univ)) := by
  sorry -- DRAFT: coefficient argument, see README. UNVERIFIED.

end Gelombang2Theory

#print axioms Gelombang2Theory.block_locators_noncollinear
