import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots

namespace B_a6db49f4e71e9214f82bd865f8a665c6e5f8dccc9e2137f824c3d47b40486c68

open LeanVM.Parameters

/-!
# The extension root `y` of leanVM has order exactly `2 ^ 64 + 1`

`LeanVM.Parameters.Field` at leanVM `b813e679` defines `E = GF(2^128)` as
`K[y] / (y^2 + g·y + 1)` over `K = GF(2^64)`, with `y = Ext.gen` and the single
relation `y_sq : y ^ 2 = ofK g * y + 1`. Upstream states no multiplicative
order for `y`.

`y_order_exact` closes that gap. The norm of `y` down to `K` is `1`, so
`y ^ (2 ^ 64 + 1) = 1`; and `2 ^ 64 + 1 = 274177 * 67280421310721` with both
factors prime, while neither `y ^ 274177` nor `y ^ 67280421310721` is `1`
(kernel-checked on the literal word `E.ofLimbs 0 1 = y`, the same certificate
style as upstream's `orderOf_g`). Hence `orderOf y = 2 ^ 64 + 1` exactly:
`y` generates the full norm-one subgroup of `Eˣ`, its powers below
`2 ^ 64 + 1` are pairwise distinct, the two prime-order powers
`y ^ 274177` and `y ^ 67280421310721` have orders `67280421310721` and
`274177`, and the conjugate is `y ^ (2 ^ 64) = y + ofK g`, the other root of
`y^2 + g·y + 1`. The large prime `67280421310721` is certified by a Lucas
primality witness (`3` is a primitive root modulo it), not by trial division.
-/

namespace YOrderExact

/-- Lucas primality test (Mathlib's `lucas_primality`, inlined because that
module is outside the compiled image): if `a ^ (p - 1) = 1` in `ZMod p` but
`a ^ ((p - 1) / q) ≠ 1` for every prime factor `q` of `p - 1`, then `p` is
prime, since `a` then has order `p - 1` in the unit group. -/
theorem prime_of_lucas_witness (p : ℕ) (a : ZMod p) (ha : a ^ (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  have h : p ≠ 0 ∧ p ≠ 1 := by
    constructor <;> rintro rfl <;> exact hd 2 Nat.prime_two (dvd_zero _) (pow_zero _)
  have hp1 : 1 < p := Nat.one_lt_iff_ne_zero_and_ne_one.2 h
  have : NeZero p := ⟨h.1⟩
  rw [Nat.prime_iff_card_units]
  apply (Nat.card_units_zmod_lt_sub_one hp1).antisymm
  let a' : (ZMod p)ˣ := Units.mkOfMulEqOne a _ (by rwa [← pow_succ', tsub_add_eq_add_tsub hp1])
  calc p - 1 = orderOf a := (orderOf_eq_of_pow_and_pow_div_prime ha hd).symm
    _ = orderOf a' := orderOf_injective (Units.coeHom _) Units.val_injective a'
    _ ≤ Fintype.card (ZMod p)ˣ := orderOf_le_card_univ

/-- The adjoined root is the literal word with limbs `(0, 1)`. -/
theorem y_eq_ofLimbs : y = E.ofLimbs 0 1 := by simp [ofLimbs_eq]

/-- `274177` is prime (Lucas witness `5`: `274177 - 1 = 2^8 * 3^2 * 7 * 17`). -/
theorem prime_274177 : Nat.Prime 274177 := by
  refine prime_of_lucas_witness 274177 5 (by decide +kernel) fun q hq hdvd ↦ ?_
  have hfact : 274177 - 1 = 2 ^ 8 * 3 ^ 2 * 7 * 17 := by norm_num
  rw [hfact] at hdvd
  simp only [Nat.Prime.dvd_mul hq] at hdvd
  rcases hdvd with ((h | h) | h) | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 by norm_num)).mp h]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 17 by norm_num)).mp h]
    decide +kernel

/-- `67280421310721` is prime (Lucas witness `3`:
`67280421310721 - 1 = 2^8 * 5 * 47 * 373 * 2998279`). -/
theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine prime_of_lucas_witness 67280421310721 3 (by decide +kernel) fun q hq hdvd ↦ ?_
  have hfact : 67280421310721 - 1 = 2 ^ 8 * 5 * 47 * 373 * 2998279 := by norm_num
  rw [hfact] at hdvd
  simp only [Nat.Prime.dvd_mul hq] at hdvd
  rcases hdvd with (((h | h) | h) | h) | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num)).mp h]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 47 by norm_num)).mp h]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 373 by norm_num)).mp h]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2998279 by norm_num)).mp h]
    decide +kernel

/-- `2 ^ 64 + 1` factored into its two primes. -/
theorem factorization : (2 : ℕ) ^ 64 + 1 = 274177 * 67280421310721 := by norm_num

/-- The norm-one exponent annihilates `y`. -/
theorem y_pow : y ^ (2 ^ 64 + 1) = 1 := by
  rw [y_eq_ofLimbs]; decide +kernel

/-- Neither prime cofactor exponent annihilates `y`. -/
theorem y_pow_div_primes_ne_one :
    y ^ ((2 ^ 64 + 1) / 274177) ≠ 1 ∧ y ^ ((2 ^ 64 + 1) / 67280421310721) ≠ 1 := by
  have h1 : (2 : ℕ) ^ 64 + 1 = 274177 * 67280421310721 := factorization
  rw [h1]
  norm_num only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 274177),
    Nat.mul_div_cancel _ (by norm_num : 0 < 67280421310721)]
  rw [y_eq_ofLimbs]
  constructor <;> decide +kernel

/-- `y` has order exactly `2 ^ 64 + 1`. -/
theorem orderOf_y : orderOf y = 2 ^ 64 + 1 := by
  refine orderOf_eq_of_pow_and_pow_div_prime y_pow fun p hp hdvd ↦ ?_
  rw [factorization] at hdvd
  simp only [Nat.Prime.dvd_mul hp] at hdvd
  rcases hdvd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_274177).mp h]
    exact y_pow_div_primes_ne_one.1
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_67280421310721).mp h]
    exact y_pow_div_primes_ne_one.2

/-- The conjugate root: `y ^ (2 ^ 64) = y + ofK g`, the other root of `y^2 + g·y + 1`. -/
theorem y_pow_two_pow_sixtyFour : y ^ (2 ^ 64) = y + ofK g := by
  have hmul : y * (y + ofK g) = 1 := by
    have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
    linear_combination y_sq + (y * ofK g) * h2
  have hinv : y ^ (2 ^ 64) = y⁻¹ := by
    have h := y_pow
    rw [pow_succ'] at h
    exact eq_inv_of_mul_eq_one_right h
  rw [hinv]
  exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- **The extension root, exactly**: `orderOf y = 2 ^ 64 + 1`, the two
prime-order powers have the complementary prime orders, powers below
`2 ^ 64 + 1` are pairwise distinct, and the conjugate is `y + ofK g`. -/
theorem y_order_exact :
    orderOf y = 2 ^ 64 + 1 ∧
    orderOf (y ^ 274177) = 67280421310721 ∧
    orderOf (y ^ 67280421310721) = 274177 ∧
    (∀ i j : ℕ, i < 2 ^ 64 + 1 → j < 2 ^ 64 + 1 → y ^ i = y ^ j → i = j) ∧
    y ^ (2 ^ 64) = y + ofK g ∧
    y ^ (2 ^ 64 + 1) = 1 := by
  refine ⟨orderOf_y, ?_, ?_, ?_, y_pow_two_pow_sixtyFour, y_pow⟩
  · rw [orderOf_pow' y (by norm_num), orderOf_y, factorization]
    norm_num [Nat.gcd_eq_left]
  · rw [orderOf_pow' y (by norm_num), orderOf_y, factorization]
    norm_num [Nat.gcd_eq_left]
  · intro i j hi hj h
    have hinj := pow_injOn_Iio_orderOf (x := y)
    rw [orderOf_y] at hinj
    exact hinj (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h

end YOrderExact

end B_a6db49f4e71e9214f82bd865f8a665c6e5f8dccc9e2137f824c3d47b40486c68

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open LeanVM.Parameters Polynomial

namespace Contribution

/-- **Norm-one census of the pinned extension, exactly**: with the norm
`z ↦ z ^ (2 ^ 64 + 1)` of the credited norm-fiber record, every norm-one
element of `E = GF(2^128)` is a power `y ^ i` of the pinned root with
`i < 2 ^ 64 + 1`, the norm-one fiber has cardinality exactly `2 ^ 64 + 1`,
and the powers below `2 ^ 64 + 1` are pairwise distinct. This closes the
limitation recorded in merged verified-ethereum PR #1861 ("Does not
reprove that every norm-one element is a power of `y`"). The order and
distinctness of the powers are imported from that credited record; the
new content is the counting step: the `2 ^ 64 + 1` distinct powers are
roots of `X ^ (2 ^ 64 + 1) - 1` over the field `E`, a nonzero polynomial
of degree `2 ^ 64 + 1`, so there are no further norm-one elements. -/
theorem result :
    (∀ z : E, z ^ (2 ^ 64 + 1) = 1 →
      ∃ i : ℕ, i < 2 ^ 64 + 1 ∧ z = y ^ i) ∧
    Nat.card {z : E // z ^ (2 ^ 64 + 1) = 1} = 2 ^ 64 + 1 ∧
    (∀ i j : ℕ, i < 2 ^ 64 + 1 → j < 2 ^ 64 + 1 → y ^ i = y ^ j → i = j) ∧
    y ^ (2 ^ 64 + 1) = 1 := by
  obtain ⟨-, -, -, hdistinct, -, hypow⟩ :=
    B_a6db49f4e71e9214f82bd865f8a665c6e5f8dccc9e2137f824c3d47b40486c68.YOrderExact.y_order_exact
  classical
  set n : ℕ := 2 ^ 64 + 1 with hn
  -- The powers of `y` below `n`, as norm-one elements.
  let f : Fin n → {z : E // z ^ n = 1} := fun i =>
    ⟨y ^ i.val, by rw [← pow_mul, mul_comm, pow_mul, hypow, one_pow]⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have h : y ^ i.val = y ^ j.val := congrArg Subtype.val hij
    exact Fin.ext (hdistinct i.val j.val i.isLt j.isLt h)
  -- Norm-one elements are roots of `X ^ n - 1`, so there are at most `n`.
  let P : E[X] := X ^ n - C 1
  have hn0 : n ≠ 0 := by positivity
  have hP : P ≠ 0 := (monic_X_pow_sub_C (1 : E) hn0).ne_zero
  have hmem : ∀ z : {z : E // z ^ n = 1}, z.val ∈ P.roots := by
    intro z
    rw [mem_roots hP]
    show IsRoot P z.val
    simp [P, z.property]
  letI := Fintype.ofFinite {z : E // z ^ n = 1}
  have hle : Fintype.card {z : E // z ^ n = 1} ≤ n := by
    calc Fintype.card {z : E // z ^ n = 1}
        ≤ Fintype.card {x : E // x ∈ P.roots} :=
          Fintype.card_le_of_injective (fun z => ⟨z.val, hmem z⟩)
            (fun a b hab => Subtype.ext (congrArg (fun x : {x : E // x ∈ P.roots} => x.val) hab))
      _ ≤ P.roots.card := by
          have hfin : Fintype.card {x : E // x ∈ P.roots}
              = P.roots.toFinset.card := by
            rw [Fintype.card_subtype]
            congr 1
            ext x
            simp [Polynomial.mem_roots hP, Polynomial.IsRoot]
          rw [hfin]
          exact Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ n := by
          refine (natDegree_sub_le _ _).trans ?_
          simp
  have hcard : Fintype.card {z : E // z ^ n = 1} = n := by
    apply le_antisymm hle
    have h := Fintype.card_le_of_injective f hinj
    simpa using h
  have hsurj : Function.Surjective f := by
    let e : Fin n ≃ {z : E // z ^ n = 1} :=
      (Fintype.equivFinOfCardEq hcard).symm
    have hginj : Function.Injective (e.symm ∘ f) :=
      e.symm.injective.comp hinj
    have hgsurj : Function.Surjective (e.symm ∘ f) :=
      Finite.injective_iff_surjective.mp hginj
    intro z
    obtain ⟨i, hi⟩ := hgsurj (e.symm z)
    exact ⟨i, e.symm.injective hi⟩
  refine ⟨fun z hz => ?_, ?_, hdistinct, hypow⟩
  · obtain ⟨i, hi⟩ := hsurj ⟨z, hz⟩
    exact ⟨i.val, i.isLt, (congrArg Subtype.val hi).symm⟩
  · rw [Nat.card_eq_fintype_card]
    exact hcard

end Contribution

#print axioms Contribution.result
