-- DRAFT statement only. UNVERIFIED: not compiled, EthLib chi anchor
-- (as in keccak #1686) not yet attached. Do not submit as-is.
import Mathlib

namespace Gelombang2Keccak

/-- Monomial encoding of `a : Fin k → ZMod 2` with exponents `s`. -/
noncomputable def encode {k : ℕ} (s : Fin k → ℕ) (a : Fin k → ZMod 2) :
    Polynomial (ZMod 2) :=
  ∑ i, Polynomial.C (a i) * Polynomial.X ^ (s i)

/-- Target theorem: an arbitrary (possibly nonlinear) decoder
recovering every `a i * b i` from the product exists iff `s` is
3AP-free. Necessity is the explicit collision `e_p, e_q` vs `e_i, e_i`
when `s p + s q = 2 * s i`; sufficiency reads coefficient `2 * s i`. -/
theorem arbitrary_decoder_iff_ap_free {k : ℕ} (s : Fin k → ℕ) :
    (∃ D : Polynomial (ZMod 2) → (Fin k → ZMod 2),
      ∀ a b : Fin k → ZMod 2,
        D (encode s a * encode s b) = fun i => a i * b i)
    ↔ ∀ p q i : Fin k, s p + s q = 2 * s i → p = i ∧ q = i := by
  sorry -- DRAFT: collision + coefficient argument, see README.

end Gelombang2Keccak

#print axioms Gelombang2Keccak.arbitrary_decoder_iff_ap_free
