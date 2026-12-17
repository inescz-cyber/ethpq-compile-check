import EthLib.Cryptography.Hash.Keccak
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open EthLib.Cryptography.Hash.Keccak Finset

namespace Contribution

/-- Coefficient function of the product of the two monomial encodings
`∑ p, a p • X^(s p)` and `∑ q, b q • X^(s q)` over `GF(2) = ZMod 2`:
the coefficient at exponent `e` is the sum over ordered channel pairs
with `s p + s q = e` of `a p * b q`. -/
def coeff {k : Nat} (s : Fin k → Nat) (a b : Fin k → ZMod 2) (e : Nat) :
    ZMod 2 :=
  ∑ p, ∑ q, if s p + s q = e then a p * b q else 0

/-- A monomial encoder with exponents `s` packs `k` binary channels
against an **arbitrary** decoder: some function `D` of the product
coefficient function alone (no linearity assumed) recovers every
coordinatewise product `a i * b i`. -/
def ArbitraryPacking {k : Nat} (s : Fin k → Nat) : Prop :=
  ∃ D : (Nat → ZMod 2) → Fin k → ZMod 2,
    ∀ a b : Fin k → ZMod 2, ∀ i : Fin k, D (coeff s a b) i = a i * b i

/-- No three-term arithmetic progression among the exponents, repetitions
allowed in the statement (so this also forces `s` injective). -/
def APFree {k : Nat} (s : Fin k → Nat) : Prop :=
  ∀ i p q : Fin k, s p + s q = 2 * s i → p = i ∧ q = i

/-- Coefficient function for basis inputs: a single monomial. -/
theorem coeff_single {k : Nat} (s : Fin k → Nat) (p q : Fin k) :
    coeff s (Pi.single p 1) (Pi.single q 1)
      = fun e => if s p + s q = e then 1 else 0 := by
  funext e
  unfold coeff
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'
      simp [Pi.single_eq_of_ne (Ne.symm hq')]
    · simp
  · intro p' _ hp'
    apply Finset.sum_eq_zero
    intro q' _
    simp [Pi.single_eq_of_ne (Ne.symm hp')]
  · simp

/-- **Arbitrary-decoder classification**: a monomial encoder packs its
channels against some decoder function of the product coefficients —
linear or not — iff its exponents are three-term-AP-free. Nonlinearity
of the decoder buys exactly nothing for monomial encoders. This closes
the nonlinear-decoder half of the limitation recorded in merged
keccak-proving PR #1686 ("Classification is for monomial encoders only
(exactly one term per channel) with linear decoders; it does not bound
general sparse encoders with >=2 terms per channel, nor nonlinear
decoders"). -/
theorem classification (k : Nat) (s : Fin k → Nat) :
    ArbitraryPacking s ↔ APFree s := by
  constructor
  · rintro ⟨D, hD⟩ i p q hsum
    by_contra hne
    have hcoeff : coeff s (Pi.single p 1) (Pi.single q 1)
        = coeff s (Pi.single i 1) (Pi.single i 1) := by
      rw [coeff_single, coeff_single, hsum]
      funext e
      congr 2
      omega
    have h1 := hD (Pi.single p 1) (Pi.single q 1) i
    have h2 := hD (Pi.single i 1) (Pi.single i 1) i
    rw [hcoeff] at h1
    rw [h1] at h2
    simp only [Pi.single_eq_same, mul_one] at h2
    by_cases hp : p = i
    · have hq : q ≠ i := fun h => hne ⟨hp, h⟩
      simp only [Pi.single_apply, show i ≠ q from Ne.symm hq, if_false,
        mul_zero] at h2
      exact zero_ne_one h2
    · simp only [Pi.single_apply, show i ≠ p from Ne.symm hp, if_false,
        zero_mul] at h2
      exact zero_ne_one h2
  · intro hap
    refine ⟨fun c i => c (2 * s i), fun a b i => ?_⟩
    show coeff s a b (2 * s i) = a i * b i
    unfold coeff
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · rw [if_pos (by omega : s i + s i = 2 * s i)]
      · intro q _ hq
        by_cases hsum : s i + s q = 2 * s i
        · exact absurd (hap i i q hsum).2 hq
        · simp [hsum]
      · simp
    · intro p _ hp
      apply Finset.sum_eq_zero
      intro q _
      by_cases hsum : s p + s q = 2 * s i
      · exact absurd (hap i p q hsum).1 hp
      · simp [hsum]
    · simp

/-- Any packable monomial encoder has distinct exponents, even against
an arbitrary decoder. -/
theorem packing_injective (k : Nat) (s : Fin k → Nat)
    (h : ArbitraryPacking s) : Function.Injective s := by
  intro p q hpq
  exact ((classification k s).mp h p q q (by omega)).1.symm

/-- Translation invariance against arbitrary decoders. -/
theorem packing_shift (k : Nat) (s : Fin k → Nat) (c : Nat) :
    ArbitraryPacking (fun i => s i + c) ↔ ArbitraryPacking s := by
  rw [classification, classification]
  constructor
  · intro h i p q hsum
    exact h i p q (by simp only; omega)
  · intro h i p q hsum
    simp only at hsum
    exact h i p q (by omega)

theorem result :
    (∀ A : State,
      (chi A).a0 = A.a0 ^^^ (~~~A.a1 &&& A.a2)
      ∧ (chi A).a1 = A.a1 ^^^ (~~~A.a2 &&& A.a3)
      ∧ (chi A).a2 = A.a2 ^^^ (~~~A.a3 &&& A.a4)
      ∧ (chi A).a3 = A.a3 ^^^ (~~~A.a4 &&& A.a0)
      ∧ (chi A).a4 = A.a4 ^^^ (~~~A.a0 &&& A.a1))
    ∧ (∀ (k : Nat) (s : Fin k → Nat), ArbitraryPacking s ↔ APFree s)
      ∧ ¬ ArbitraryPacking (fun i : Fin 3 => i.val)
      ∧ (∀ (k : Nat) (s : Fin k → Nat) (c : Nat),
          ArbitraryPacking (fun i => s i + c) ↔ ArbitraryPacking s)
      ∧ (∀ (k : Nat) (s : Fin k → Nat),
          ArbitraryPacking s → Function.Injective s) :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
   classification,
   fun hpack => absurd ((classification 3 _).mp hpack 1 0 2 (by decide)).1
     (by decide),
   packing_shift,
   packing_injective⟩

end Contribution

#print axioms Contribution.result
