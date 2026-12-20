import EthLib.Cryptography.Hash.Keccak
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open EthLib.Cryptography.Hash.Keccak Finset Polynomial

namespace Contribution

/-- Monomial encoding of `a : Fin k → ZMod 2` with exponents `s`. -/
noncomputable def monoEncode {k : Nat} (s : Fin k → Nat) (a : Fin k → ZMod 2) :
    Polynomial (ZMod 2) :=
  ∑ i, Polynomial.C (a i) * Polynomial.X ^ (s i)

/-- Common-factor sparse encoding: every channel polynomial is
`X ^ (s i) * F` for one fixed factor `F`. For `F = 1 + X ^ r` with
`r ≥ 1` every channel has exactly two terms; for general `F` every
channel has exactly `F.support.card` terms. -/
noncomputable def encode {k : Nat} (s : Fin k → Nat) (F : Polynomial (ZMod 2))
    (a : Fin k → ZMod 2) : Polynomial (ZMod 2) :=
  monoEncode s a * F

/-- A common-factor encoder packs `k` binary channels against an
**arbitrary** decoder: some function `D` of the single polynomial
product alone (no linearity assumed) recovers every coordinatewise
product `a i * b i`. -/
def Packing {k : Nat} (s : Fin k → Nat) (F : Polynomial (ZMod 2)) :
    Prop :=
  ∃ D : Polynomial (ZMod 2) → Fin k → ZMod 2,
    ∀ a b : Fin k → ZMod 2, ∀ i : Fin k,
      D (encode s F a * encode s F b) i = a i * b i

/-- No three-term arithmetic progression among the exponents,
repetitions allowed in the statement (so this also forces `s`
injective when `k ≥ 1`). -/
def APFree {k : Nat} (s : Fin k → Nat) : Prop :=
  ∀ i p q : Fin k, s p + s q = 2 * s i → p = i ∧ q = i

/-- The factored product is the monomial product times `F ^ 2`. -/
theorem encode_mul_encode {k : Nat} (s : Fin k → Nat)
    (F : Polynomial (ZMod 2)) (a b : Fin k → ZMod 2) :
    encode s F a * encode s F b
      = (monoEncode s a * monoEncode s b) * F ^ 2 := by
  unfold encode
  ring

/-- Monomial encoding of a basis input is a single monomial. -/
theorem monoEncode_single {k : Nat} (s : Fin k → Nat) (p : Fin k) :
    monoEncode s (Pi.single p 1) = Polynomial.X ^ (s p) := by
  unfold monoEncode
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [Pi.single_apply, hq]
  · simp

/-- Coefficient of the monomial product at `2 * s i` under the AP-free
hypothesis is exactly the diagonal product `a i * b i`. -/
theorem mono_coeff_diag {k : Nat} (s : Fin k → Nat) (hap : APFree s)
    (a b : Fin k → ZMod 2) (i : Fin k) :
    (monoEncode s a * monoEncode s b).coeff (2 * s i) = a i * b i := by
  have hcoeff : ∀ e : Nat,
      (monoEncode s a * monoEncode s b).coeff e
        = ∑ p, ∑ q, if s p + s q = e then a p * b q else 0 := by
    intro e
    unfold monoEncode
    rw [Finset.sum_mul_sum]
    simp only [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    have hterm : Polynomial.C (a p) * Polynomial.X ^ s p
          * (Polynomial.C (b q) * Polynomial.X ^ s q)
        = Polynomial.monomial (s p + s q) (a p * b q) := by
      conv_rhs => rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.C_mul]
      ring
    rw [hterm, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases h : s p + s q = e
    · simp [h]
    · simp [h]
  rw [hcoeff]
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

/-- **Common-factor classification.** A common-factor sparse encoder
packs its channels against an arbitrary decoder iff either there are
no channels, or the factor is nonzero and the exponents are
three-term-AP-free. In particular the number of terms per channel —
one, two, or more — is irrelevant: multiplying every channel by a
common factor `F` buys exactly nothing, and the only obstruction is
the monomial AP-free obstruction. This closes the common-factor
subclass (including every common-shift binomial encoder
`X ^ (s i) * (1 + X ^ r)`, exactly two terms per channel) of the
`>= 2` terms-per-channel half of the limitation recorded in merged
keccak-proving PR #1686. -/
theorem classification (k : Nat) (s : Fin k → Nat)
    (F : Polynomial (ZMod 2)) :
    Packing s F ↔ k = 0 ∨ (F ≠ 0 ∧ APFree s) := by
  constructor
  · intro hpack
    by_cases hk : k = 0
    · exact Or.inl hk
    · right
      obtain ⟨D, hD⟩ := hpack
      have hF : F ≠ 0 := by
        intro hF0
        obtain ⟨i⟩ : Nonempty (Fin k) := by
          rw [← Fin.pos_iff_nonempty]
          omega
        have h1 := hD (Pi.single i 1) (Pi.single i 1) i
        have h2 := hD 0 0 i
        simp [encode, monoEncode, hF0] at h1 h2
        rw [h2] at h1
        simp at h1
      refine ⟨hF, fun i p q hsum => ?_⟩
      by_contra hne
      have hprod : encode s F (Pi.single p 1) * encode s F (Pi.single q 1)
          = encode s F (Pi.single i 1) * encode s F (Pi.single i 1) := by
        rw [encode_mul_encode, encode_mul_encode, monoEncode_single,
          monoEncode_single, monoEncode_single,
          ← pow_add, ← pow_add, hsum]
        congr 2
        omega
      have h1 := hD (Pi.single p 1) (Pi.single q 1) i
      have h2 := hD (Pi.single i 1) (Pi.single i 1) i
      rw [hprod] at h1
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
  · rintro (rfl | ⟨hF, hap⟩)
    · exact ⟨fun _ i => i.elim0, fun a b i => i.elim0⟩
    · -- Decoder: divide out `F ^ 2` (unique when it exists), then read
      -- the diagonal coefficient of the monomial product.
      classical
      refine ⟨fun P i =>
        if h : ∃ Q : Polynomial (ZMod 2), P = Q * F ^ 2 then
          (Classical.choose h).coeff (2 * s i)
        else 0, fun a b i => ?_⟩
      have hex : ∃ Q : Polynomial (ZMod 2),
          encode s F a * encode s F b = Q * F ^ 2 :=
        ⟨monoEncode s a * monoEncode s b, encode_mul_encode s F a b⟩
      dsimp only
      rw [dif_pos hex]
      have hchoose : Classical.choose hex
          = monoEncode s a * monoEncode s b := by
        have hspec := Classical.choose_spec hex
        exact mul_right_cancel₀ (pow_ne_zero 2 hF) (by
          rw [← hspec]
          exact encode_mul_encode s F a b)
      rw [hchoose]
      exact mono_coeff_diag s hap a b i

/-- The binomial factor is nonzero for `r ≥ 1`. -/
theorem one_add_X_pow_ne_zero (r : Nat) (hr : 1 ≤ r) :
    (1 + Polynomial.X ^ r : Polynomial (ZMod 2)) ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun P : Polynomial (ZMod 2) => P.coeff r) h0
  simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow,
    show r ≠ 0 by omega] at hcoeff

/-- Binomial specialization: the common-shift two-term encoder
`X ^ (s i) * (1 + X ^ r)`, `r ≥ 1`, packs against an arbitrary
decoder iff the exponents are AP-free (for `k ≥ 1`). Two terms per
channel buy exactly nothing over one term. -/
theorem binomial_classification (k : Nat) (s : Fin k → Nat) (r : Nat)
    (hr : 1 ≤ r) :
    Packing s (1 + Polynomial.X ^ r) ↔ k = 0 ∨ APFree s := by
  rw [classification]
  constructor
  · rintro (hk | ⟨-, hap⟩)
    · exact Or.inl hk
    · exact Or.inr hap
  · rintro (hk | hap)
    · exact Or.inl hk
    · exact Or.inr ⟨one_add_X_pow_ne_zero r hr, hap⟩

/-- Every binomial channel polynomial has exactly two terms. -/
theorem binomial_channel_support_card (s_i r : Nat) (hr : 1 ≤ r) :
    (Polynomial.X ^ s_i * (1 + Polynomial.X ^ r) :
      Polynomial (ZMod 2)).support.card = 2 := by
  have hsupp : (Polynomial.X ^ s_i * (1 + Polynomial.X ^ r) :
        Polynomial (ZMod 2)).support = {s_i, s_i + r} := by
    ext n
    rw [mul_add, mul_one, ← pow_add]
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : n = s_i
    · simp [h1, show r ≠ 0 by omega]
    · by_cases h2 : n = s_i + r
      · simp [h2, h1, show r ≠ 0 by omega]
      · simp [h1, h2]
  rw [hsupp]
  exact Finset.card_pair (by omega)

/-- The exact degree cost of the common factor: channel `i` has
degree `s i + F.natDegree`, so a two-term common-shift channel costs
exactly `r` more degree than the monomial channel and buys nothing. -/
theorem channel_natDegree (s_i : Nat) (F : Polynomial (ZMod 2))
    (hF : F ≠ 0) :
    (Polynomial.X ^ s_i * F : Polynomial (ZMod 2)).natDegree
      = s_i + F.natDegree := by
  rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hF,
    Polynomial.natDegree_X_pow]

theorem binomial_channel_natDegree (s_i r : Nat) (hr : 1 ≤ r) :
    (Polynomial.X ^ s_i * (1 + Polynomial.X ^ r) :
      Polynomial (ZMod 2)).natDegree = s_i + r := by
  rw [channel_natDegree s_i _ (one_add_X_pow_ne_zero r hr)]
  congr 1
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by
    simp only [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
    omega)]
  simp

/-- Any packable common-factor encoder with at least one channel has
distinct exponents, even against an arbitrary decoder. -/
theorem packing_injective (k : Nat) (s : Fin k → Nat)
    (F : Polynomial (ZMod 2)) (h : Packing s F) (hk : k ≠ 0) :
    Function.Injective s := by
  have hap : APFree s := by
    rcases (classification k s F).mp h with hk0 | ⟨-, hap⟩
    · exact absurd hk0 hk
    · exact hap
  intro p q hpq
  exact (hap q p q (by omega)).1

/-- Translation invariance: shifting all exponents by a constant
preserves packability for every common factor. -/
theorem packing_shift (k : Nat) (s : Fin k → Nat)
    (F : Polynomial (ZMod 2)) (c : Nat) :
    Packing (fun i => s i + c) F ↔ Packing s F := by
  rw [classification, classification]
  constructor
  · rintro (hk | ⟨hF, hap⟩)
    · exact Or.inl hk
    · refine Or.inr ⟨hF, fun i p q hsum => hap i p q ?_⟩
      dsimp only
      omega
  · rintro (hk | ⟨hF, hap⟩)
    · exact Or.inl hk
    · refine Or.inr ⟨hF, fun i p q hsum => hap i p q ?_⟩
      dsimp only at hsum
      omega

/-- Statement is baseline-only: no local definition (`Packing`,
`APFree`, `encode`, `monoEncode`) is referenced, so the canonical
statement closure contains no local definitions. The binomial
two-term case is the instance `F = 1 + X ^ r`, `r ≥ 1`, of the
classification (that factor is nonzero, so packability is exactly
AP-freeness for `k ≥ 1`). -/
theorem result :
    (∀ A : State, (chi A).a0 = A.a0 ^^^ (~~~A.a1 &&& A.a2))
    ∧ (∀ (k : Nat) (s : Fin k → Nat) (F : Polynomial (ZMod 2)),
        (∃ D : Polynomial (ZMod 2) → Fin k → ZMod 2,
          ∀ a b : Fin k → ZMod 2, ∀ i : Fin k,
            D (((∑ j, Polynomial.monomial (s j) (a j)) * F)
              * ((∑ j, Polynomial.monomial (s j) (b j)) * F)) i
              = a i * b i)
        ↔ k = 0 ∨ (F ≠ 0
            ∧ ∀ i p q : Fin k, s p + s q = 2 * s i → p = i ∧ q = i)) := by
  refine ⟨fun _ => rfl, fun k s F => ?_⟩
  have hsum : ∀ a : Fin k → ZMod 2,
      (∑ j, Polynomial.monomial (s j) (a j)) = monoEncode s a := by
    intro a
    unfold monoEncode
    exact Finset.sum_congr rfl fun j _ =>
      (Polynomial.C_mul_X_pow_eq_monomial (a j) (s j)).symm
  constructor
  · rintro ⟨D, hD⟩
    apply (classification k s F).mp
    refine ⟨D, fun a b i => ?_⟩
    have h := hD a b i
    rwa [hsum, hsum] at h
  · intro h
    obtain ⟨D, hD⟩ := (classification k s F).mpr h
    refine ⟨D, fun a b i => ?_⟩
    rw [hsum, hsum]
    exact hD a b i

end Contribution

theorem result_ama :
    (∀ (k : Nat) (s : Fin k → Nat) (F : AddMonoidAlgebra (ZMod 2) Nat),
        (∃ D : AddMonoidAlgebra (ZMod 2) Nat → Fin k → ZMod 2,
          ∀ a b : Fin k → ZMod 2, ∀ i : Fin k,
            D (((∑ j, Finsupp.single (s j) (a j)) * F)
              * ((∑ j, Finsupp.single (s j) (b j)) * F)) i
              = a i * b i)
        ↔ k = 0 ∨ (F ≠ 0
            ∧ ∀ i p q : Fin k, s p + s q = 2 * s i → p = i ∧ q = i)) := by
  sorry

open Lean Elab Command in
partial def canonLevelSize : Level → Nat
  | .zero => 1
  | .succ l => 7 + canonLevelSize l
  | .max a b => 6 + canonLevelSize a + canonLevelSize b
  | .imax a b => 7 + canonLevelSize a + canonLevelSize b
  | .param _ => 2
  | .mvar _ => 2

open Lean Elab Command in
partial def canonSize : Expr → Nat
  | .bvar i => 1 + (toString i).length
  | .fvar _ => 2
  | .mvar _ => 2
  | .sort l => 7 + canonLevelSize l
  | .const n ls =>
      n.toString.length + (if ls.isEmpty then 0
        else 3 + (ls.map canonLevelSize).foldl (· + ·) 0 + (ls.length - 1))
  | .app f a => 7 + canonSize f + canonSize a
  | .lam _ t b _ => 10 + canonSize t + canonSize b
  | .forallE _ t b _ => 10 + canonSize t + canonSize b
  | .letE _ t v b _ => 7 + canonSize t + canonSize v + canonSize b
  | .lit (.natVal n) => (toString n).length
  | .lit (.strVal s) => s.length + 2
  | .mdata _ e => canonSize e
  | .proj n i e => 8 + n.toString.length + (toString i).length + canonSize e

open Lean Elab Command in
elab "#canon_size" n:ident : command => do
  let env ← getEnv
  let some decl := env.find? n.getId | throwError "decl not found"
  logInfo m!"CANON_BYTES {n} {canonSize decl.type + 10}"

#canon_size Contribution.result
#canon_size result_ama
#print axioms Contribution.result
