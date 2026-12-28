-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import Security.LeanVmCompleteness
import Spec.Prover.Columns
import CompPoly.Fields.Binary.BF64
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
Witness existence for a valid completeness choice: `c.Valid` alone makes the
honest prover's `witness?` return a value. This removes the explicit
`witness?.isSome = true` conjunct that the merged QROM prover-exhaustion
result (verified-ethereum PR #5958) had to assume, which its limitations
state verbatim: it "does not prove witness existence from c.Valid
(Prover.witness?.isSome = true is conjoined explicitly)". The consumer is
`LeanVM.Prover.prove` inside `LeanVM.completenessExperiment`
(`Security.LeanVmCompleteness`): `prove` returns `none` whenever `witness?`
does, so the conjunct weakens the bound against the configured experiment.

Adaptation note (attribution): the proof is adapted, with rewriting, from
leanVM's own formalisation at the pinned revision
`ce9d18fe2679781bd3e575182234dc4372b176ea`, whose corresponding results
live outside the policy-v7 library set (in `formal/Proofs`, not imported
here): the `K`-to-`BF64` bridge and field laws
(`Proofs/common/Common/FieldBridgeK.lean`, `FieldLaws.lean`, and the
128-bit word lemmas of `Proofs/fast/Fast/Field.lean`), the generator order
certificate (`Proofs/lean_vm/LeanVM/Parameters/Generator.lean`), the
address-index lemmas (`LeanVM/Semantics/Lemmas.lean`,
`LeanVM/Protocol/Extraction/Run.lean`), and the forward direction of
`isSome_witness?_iff` (`LeanVM/Prover/Witness.lean`), here reproved
directly against `Spec`/`Security`/`CompPoly` only. Only the forward,
existence direction is proved; the specification-witness characterisation
is not.
-/

namespace Contribution

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction
open LeanVM.Protocol.Verifier

/-! ## 128-bit words: `K.clmul` read wide

Adapted from leanVM `Proofs/fast/Fast/Field.lean` (`wide`, `clmulWide`,
`wide_clmul`) at the pinned revision; definitions are local to this bundle
so no `Fast` module is imported. -/

/-- The 128-bit word `hi·x^64 + lo`. -/
def wide (hi lo : UInt64) : BitVec 128 := hi.toBitVec ++ lo.toBitVec

/-- `K.clmul` on 128-bit vectors: `acc` plus `a`'s low `n` bits times `b`. -/
def clmulWide : Nat → BitVec 64 → BitVec 128 → BitVec 128 → BitVec 128
  | 0, _, _, acc => acc
  | n + 1, a, b, acc => clmulWide n (a >>> 1) (b <<< 1) (if a.getLsbD 0 then acc ^^^ b else acc)

theorem getLsbD_wide (h l : UInt64) (i : Nat) :
    (wide h l).getLsbD i = if i < 64 then l.toBitVec.getLsbD i else h.toBitVec.getLsbD (i - 64) :=
  BitVec.getLsbD_append

theorem wide_xor (h l h' l' : UInt64) : wide (h ^^^ h') (l ^^^ l') = wide h l ^^^ wide h' l' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [getLsbD_wide, BitVec.getLsbD_xor, UInt64.toBitVec_xor]
  split <;> rfl

theorem wide_zero : wide 0 0 = 0 := rfl

/-- The accumulator moved up `j` bits, `0 < j < 64`. -/
theorem wide_shiftLeft (hi lo s t : UInt64) {j : Nat} (hs : s.toNat = 64 - j) (ht : t.toNat = j)
    (h0 : 0 < j) (h : j < 64) :
    wide ((hi <<< t) ||| (lo >>> s)) (lo <<< t) = wide hi lo <<< j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have hs' : s.toNat % 64 = 64 - j := by omega
  have ht' : t.toNat % 64 = j := by omega
  simp only [getLsbD_wide, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  simp [hs', ht']
  by_cases h1 : i < 64
  · simp [h1, hi', show i - j < 64 by omega]
  · rw [show 64 - j + (i - 64) = i - j by omega, show i - 64 - j = i - j - 64 by omega]
    by_cases h2 : i - j < 64
    · simp [h1, hi', h2, show i - 64 < j by omega, show ¬i < j by omega]
    · simp [h1, hi', h2, show ¬i - 64 < j by omega, show ¬i < j by omega,
        show i - 64 < 64 by omega, BitVec.getLsbD_of_ge lo.toBitVec (i - j) (by omega)]

/-- `b·x^j`, `0 < j < 64`. -/
theorem wide_shiftLeft_zero (b s t : UInt64) {j : Nat} (hs : s.toNat = 64 - j)
    (ht : t.toNat = j) (h0 : 0 < j) (h : j < 64) : wide (b >>> s) (b <<< t) = wide 0 b <<< j := by
  simpa using wide_shiftLeft 0 b s t hs ht h0 h

/-- A word masked by `0 - (a &&& 1)`: kept if `a`'s bit `0` is set, else zero. -/
theorem and_mask (x a : UInt64) :
    x &&& (0 - (a &&& 1)) = if a.toBitVec.getLsbD 0 then x else 0 := by
  have h1 : a &&& 1 = if a.toBitVec.getLsbD 0 then 1 else 0 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    split <;> rename_i h <;> cases i <;> simp_all
  rw [h1]
  split
  · apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_and, show (0 - 1 : UInt64).toBitVec = BitVec.allOnes 64 by decide,
      BitVec.and_allOnes]
  · simp

/-- `K.clmul` is `clmulWide` on 128-bit words. -/
theorem wide_clmul (n : Nat) (a bhi blo hi lo : UInt64) :
    wide (K.clmul n a bhi blo hi lo).1 (K.clmul n a bhi blo hi lo).2 =
      clmulWide n a.toBitVec (wide bhi blo) (wide hi lo) := by
  induction n generalizing a bhi blo hi lo with
  | zero => rfl
  | succ n ih =>
    rw [K.clmul, ih, clmulWide, and_mask, and_mask,
      wide_shiftLeft bhi blo 63 1 (j := 1) rfl rfl (by omega) (by omega)]
    congr 1
    by_cases hc : a.toBitVec[0] = true <;> simp [hc, wide_xor]

/-! ## `K` is CompPoly's `BF64`

Adapted from leanVM `Proofs/common/Common/FieldBridgeK.lean` at the pinned
revision: `toBF` is a bijection carrying every operation of `K` to `BF64`'s.
The product is the one law with content. -/

section Bridge

open BinaryField Polynomial

/-- Polynomials of bit vectors determine them. -/
theorem bitVec_toPoly_injective {w : Nat} : Function.Injective (toPoly (w := w)) := by
  intro x y hxy
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := congrArg (fun p ↦ p.coeff k) hxy
  simp only [toPoly_coeff, hk, ↓reduceDIte] at this
  have hx : x.getLsb ⟨k, hk⟩ = x.getLsbD k := rfl
  have hy : y.getLsb ⟨k, hk⟩ = y.getLsbD k := rfl
  rw [hx, hy] at this
  cases hxk : x.getLsbD k <;> cases hyk : y.getLsbD k <;> simp_all

/-- A word, widened, is the pair `(0, b)`. -/
theorem wide_zero_left (b : UInt64) : wide 0 b = zeroExtendTo (w := 128) b.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_wide, zeroExtendTo, BitVec.getLsbD_setWidth]
  split_ifs with h1
  · simp [hk]
  · simp [BitVec.getLsbD_of_ge b.toBitVec k (by omega)]

/-- The product by the reduction constant, as shifts. -/
theorem carryLessMul_reductionConstant (h : UInt64) :
    carryLessMul (w := 128) h.toBitVec BF64.reductionConstant =
      wide (K.tailHigh h) (K.tailLow h) := by
  have hsplit : wide (K.tailHigh h) (K.tailLow h) =
      wide 0 h ^^^ wide (h >>> 63) (h <<< 1) ^^^ wide (h >>> 61) (h <<< 3) ^^^
        wide (h >>> 60) (h <<< 4) := by
    simp only [← wide_xor, K.tailHigh, K.tailLow, UInt64.zero_xor]
  rw [hsplit, wide_shiftLeft_zero h 63 1 (j := 1) rfl rfl (by omega) (by omega),
    wide_shiftLeft_zero h 61 3 (j := 3) rfl rfl (by omega) (by omega),
    wide_shiftLeft_zero h 60 4 (j := 4) rfl rfl (by omega) (by omega), wide_zero_left]
  apply bitVec_toPoly_injective
  have hlt : (zeroExtendTo (w := 128) h.toBitVec).toNat < 2 ^ 64 := by
    rw [toNat_zeroExtendTo _ (by omega)]; exact h.toBitVec.isLt
  simp only [toPoly_xor, toPoly_carryLessMul _ _ (show 64 + 64 ≤ 128 by omega),
    BF64.toPoly_reductionConstant, BF64.baseTail_eq,
    toPoly_shiftLeft_no_overflow _ hlt (show 64 + 1 ≤ 128 by omega),
    toPoly_shiftLeft_no_overflow _ hlt (show 64 + 3 ≤ 128 by omega),
    toPoly_shiftLeft_no_overflow _ hlt (show 64 + 4 ≤ 128 by omega),
    toPoly_zeroExtendTo _ (show 64 ≤ 128 by omega)]
  ring

/-- `K.reduce` is `BF64.reduce`, on the 128-bit value of the words `(hi, lo)`. -/
theorem reduce_wide (hi lo : UInt64) :
    (K.reduce hi lo).toBitVec = BF64.reduce (wide hi lo) := by
  have hhigh : ∀ hi lo : UInt64, BF64.highHalf (wide hi lo) = hi.toBitVec := fun hi lo ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [BF64.highHalf, getLsbD_wide, hk]
  have hlow : ∀ hi lo : UInt64, BF64.lowHalf (wide hi lo) = lo.toBitVec := fun hi lo ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [BF64.lowHalf, getLsbD_wide, hk]
  have hfold : ∀ hi lo : UInt64,
      BF64.foldStep (wide hi lo) = wide (K.tailHigh hi) (K.tailLow hi ^^^ lo) := fun hi lo ↦ by
    rw [BF64.foldStep, hhigh, hlow, carryLessMul_reductionConstant, ← wide_zero_left, ← wide_xor,
      UInt64.xor_zero]
  rw [BF64.reduce, hfold, hfold, hlow]
  simp only [K.reduce, UInt64.toBitVec_xor]
  ac_rfl

/-- `Fin.foldl n f x` from index `i` on: a loop with equations of its own. -/
def foldlFrom {α : Type} (n : Nat) (f : α → Fin n → α) (x : α) (i : Nat) : α :=
  if h : i < n then foldlFrom n f (f x ⟨i, h⟩) (i + 1) else x
termination_by n - i

theorem foldlFrom_lt {α : Type} {n : Nat} (f : α → Fin n → α) (x : α) {i : Nat}
    (h : i < n) :
    foldlFrom n f x i = foldlFrom n f (f x ⟨i, h⟩) (i + 1) := by
  rw [foldlFrom, dite_eq_left h]

theorem foldlFrom_self {α : Type} {n : Nat} (f : α → Fin n → α) (x : α) :
    foldlFrom n f x n = x := by
  rw [foldlFrom, dite_eq_right (Nat.lt_irrefl _)]

theorem foldlFrom_succ {α : Type} {n : Nat} (f : α → Fin (n + 1) → α) (x : α) {i : Nat}
    (h : i < n + 1) :
    foldlFrom (n + 1) f x i = foldlFrom n (fun x j ↦ f x j.succ) (f x ⟨i, h⟩) i := by
  if h' : i < n then
    rw [foldlFrom_lt _ _ h, foldlFrom_lt _ _ h', foldlFrom_succ _ _ (Nat.succ_lt_succ h')]
    rfl
  else
    cases Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.not_lt.1 h')
    rw [foldlFrom_lt, foldlFrom_self, foldlFrom_self]
termination_by n - i

/-- `Fin.foldl` is the loop from `0`. -/
theorem foldl_eq_foldlFrom {α : Type} (n : Nat) (f : α → Fin n → α) (x : α) :
    Fin.foldl n f x = foldlFrom n f x 0 := by
  induction n generalizing x with
  | zero => rw [Fin.foldl_zero, foldlFrom_self]
  | succ n ih => rw [Fin.foldl_succ, ih, foldlFrom_succ _ _ (Nat.zero_lt_succ n)]; rfl

/-- Step `j` of the fold `carryLessMul (w := 128) a b`: add `b·x^j` if bit `j`
of `a` is set. -/
def clmulStep (a b : BitVec 64) (acc : BitVec 128) (j : Fin 64) : BitVec 128 :=
  if a.getLsbD j then acc ^^^ (zeroExtendTo (w := 128) b <<< (j : Nat)) else acc

/-- The statement's loop is the fold of `carryLessMul` from bit `i`, with `n`
steps left. -/
theorem clmulWide_eq_foldlFrom (a b : BitVec 64) (n i : Nat) (hn : i + n = 64)
    (acc : BitVec 128) :
    clmulWide n (a >>> i) (zeroExtendTo (w := 128) b <<< i) acc =
      foldlFrom 64 (clmulStep a b) acc i := by
  induction n generalizing i acc with
  | zero => rw [clmulWide, show i = 64 by omega, foldlFrom_self]
  | succ n ih =>
    have hlt : i < 64 := by omega
    rw [clmulWide, ← BitVec.shiftRight_add, ← BitVec.shiftLeft_add, ih (i + 1) (by omega),
      foldlFrom_lt _ _ hlt, clmulStep, BitVec.getLsbD_ushiftRight, Nat.add_zero]

end Bridge

/-- A `K` word as CompPoly's `BF64`. -/
def toBF (a : K) : BF64 := BF64.ofBitVec a.lane.toBitVec

/-- A `BF64` word as a `K` word. -/
def ofBF (a : BF64) : K := ⟨UInt64.ofBitVec a.toBitVec⟩

@[simp] theorem ofBF_toBF (a : K) : ofBF (toBF a) = a := rfl
@[simp] theorem toBF_ofBF (a : BF64) : toBF (ofBF a) = a := rfl

theorem toBF_injective : Function.Injective toBF :=
  fun a b h ↦ by rw [← ofBF_toBF a, h, ofBF_toBF]

@[simp] theorem toBF_zero : toBF 0 = 0 := rfl
@[simp] theorem toBF_one : toBF 1 = 1 := rfl
@[simp] theorem toBF_add (a b : K) : toBF (a + b) = toBF a + toBF b := rfl
@[simp] theorem toBF_neg (a : K) : toBF (-a) = -toBF a := rfl
@[simp] theorem toBF_sub (a b : K) : toBF (a - b) = toBF a - toBF b := rfl

@[simp] theorem toBF_mul (a b : K) : toBF (a * b) = toBF a * toBF b := by
  have h := clmulWide_eq_foldlFrom a.lane.toBitVec b.lane.toBitVec 64 0 rfl 0
  rw [BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, ← wide_zero_left, ← wide_zero,
    ← wide_clmul] at h
  show BF64.ofBitVec (K.reduce (K.clmul 64 a.lane 0 b.lane 0 0).1
    (K.clmul 64 a.lane 0 b.lane 0 0).2).toBitVec = BF64.mul (toBF a) (toBF b)
  rw [reduce_wide, h, BF64.mul, BinaryField.carryLessMul, foldl_eq_foldlFrom]
  rfl

/-- Powers by squaring map to powers in any monoid, by a map of products,
with enough fuel. -/
theorem powBySquaring_map {α β : Type} [Mul α] [Monoid β] (f : α → β)
    (hmul : ∀ a b, f (a * b) = f a * f b) :
    ∀ (fuel : Nat) (b : α) (n : Nat) (acc : α), n ≤ fuel →
      f (powBySquaring fuel b n acc) = f acc * f b ^ n
  | 0, b, n, acc, h => by
    rw [Nat.le_zero.mp h, powBySquaring, pow_zero, mul_one]
  | fuel + 1, b, n, acc, h => by
    rw [powBySquaring]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, h0, pow_zero, mul_one]
    rw [ite_eq_right h0, powBySquaring_map f hmul fuel _ _ _ (by omega), hmul, ← sq, ← pow_mul]
    have hn := Nat.div_add_mod n 2
    by_cases h1 : n % 2 = 1
    · rw [ite_eq_left h1, hmul, mul_assoc, ← pow_succ']
      congr 2
      omega
    · rw [ite_eq_right h1]
      congr 2
      omega

@[simp] theorem toBF_pow (a : K) (n : Nat) : toBF (a ^ n) = toBF a ^ n := by
  rw [show a ^ n = powBySquaring n a n 1 from rfl,
    powBySquaring_map _ toBF_mul n a n 1 le_rfl, toBF_one, one_mul]

theorem toBF_powTwoPow (a : K) (k : Nat) :
    toBF (K.powTwoPow a k) = BF64.powTwoPow (toBF a) k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [K.powTwoPow, ih, toBF_mul]; rfl

/-- The statement's inverse is CompPoly's, Itoh and Tsujii's chain step for
step. -/
@[simp] theorem toBF_inv (a : K) : toBF a⁻¹ = (toBF a)⁻¹ := by
  show toBF (K.inv a) = BF64.invItohTsujii (toBF a)
  unfold K.inv BF64.invItohTsujii
  by_cases h : a = 0
  · subst h
    rfl
  · rw [ite_eq_right h,
      ite_eq_right (show ¬toBF a = 0 from
        fun h' ↦ h (toBF_injective (h'.trans toBF_zero.symm)))]
    simp only [toBF_mul, toBF_powTwoPow]

/-! ## `K` is a field, and `g` generates `Kˣ`

Adapted from leanVM `Proofs/common/Common/FieldLaws.lean` (the `K` field
instance only) and `LeanVM/Parameters/Generator.lean` at the pinned
revision. The seven order-certificate checks are kernel computations on
`K` directly, one theorem each, instead of the upstream literal table. -/

instance : NatCast K := ⟨fun n ↦ if n % 2 = 0 then 0 else 1⟩
instance : IntCast K := ⟨Int.castDef⟩
instance : Div K := ⟨fun a b ↦ a * b⁻¹⟩

/-- `K` is a field: each law is `BF64`'s, through `toBF`. -/
instance instFieldK : Field K where
  add_assoc a b c := by apply toBF_injective; simp only [toBF_add, add_assoc]
  zero_add a := by apply toBF_injective; simp only [toBF_add, toBF_zero, zero_add]
  add_zero a := by apply toBF_injective; simp only [toBF_add, toBF_zero, add_zero]
  add_comm a b := by apply toBF_injective; simp only [toBF_add, add_comm]
  neg_add_cancel a := by
    apply toBF_injective; simp only [toBF_add, toBF_neg, toBF_zero, neg_add_cancel]
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by apply toBF_injective; simp only [toBF_mul, toBF_add, mul_add]
  right_distrib a b c := by apply toBF_injective; simp only [toBF_mul, toBF_add, add_mul]
  zero_mul a := by apply toBF_injective; simp only [toBF_mul, toBF_zero, zero_mul]
  mul_zero a := by apply toBF_injective; simp only [toBF_mul, toBF_zero, mul_zero]
  mul_assoc a b c := by apply toBF_injective; simp only [toBF_mul, mul_assoc]
  one_mul a := by apply toBF_injective; simp only [toBF_mul, toBF_one, one_mul]
  mul_one a := by apply toBF_injective; simp only [toBF_mul, toBF_one, mul_one]
  mul_comm a b := by apply toBF_injective; simp only [toBF_mul, mul_comm]
  npow n a := a ^ n
  npow_zero a := by apply toBF_injective; simp only [toBF_pow, toBF_one, pow_zero]
  npow_succ n a := by apply toBF_injective; simp only [toBF_pow, toBF_mul, pow_succ]
  natCast_zero := rfl
  natCast_succ n := by
    show (if (n + 1) % 2 = 0 then (0 : K) else 1) = (if n % 2 = 0 then 0 else 1) + 1
    split_ifs <;> first | rfl | omega
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := by apply toBF_injective; simp only [toBF_inv, toBF_zero, inv_zero]
  mul_inv_cancel a h := by
    apply toBF_injective
    rw [toBF_mul, toBF_inv, toBF_one]
    exact mul_inv_cancel₀ fun h' ↦ h (toBF_injective (h'.trans toBF_zero.symm))
  qsmul := (Rat.castRec · * ·)
  nnqsmul := (NNRat.castRec · * ·)

/-- The bits of a `K` word: bit `i` is the coefficient of `x^i`. -/
def kToBitVec (a : K) : BitVec 64 := a.lane.toBitVec

/-- The `K` word of 64 bits. -/
def kOfBitVec (v : BitVec 64) : K := ⟨⟨v⟩⟩

theorem K.lane_injective : Function.Injective K.lane := fun a b h ↦ by
  cases a
  cases b
  cases h
  rfl

/-- `K` enumerated through its bits. -/
def kEquivFin : K ≃ Fin (2 ^ 64) where
  toFun a := (kToBitVec a).toFin
  invFun i := kOfBitVec (BitVec.ofFin i)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite K := Finite.of_equiv (Fin (2 ^ 64)) kEquivFin.symm

/-- A proof-only enumeration of `K`. -/
noncomputable instance instFintypeK : Fintype K := Fintype.ofFinite K

theorem K.card : Fintype.card K = 2 ^ 64 := by
  rw [Fintype.card_congr kEquivFin, Fintype.card_fin]

/-- `|Kˣ| = 2^64 - 1`, factored into its seven primes. -/
theorem card_sub_one_factorization :
    (2 : Nat) ^ 64 - 1 = 3 * 5 * 17 * 257 * 641 * 65537 * 6700417 := by norm_num

theorem g_ne_zero : g ≠ 0 := by decide

/-- Lagrange: `g^(2^64-1) = 1`. -/
theorem g_pow_card_sub_one : g ^ (2 ^ 64 - 1) = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one g g_ne_zero
  simp only [K.card] at h
  exact h

theorem g_pow_div_three_ne_one : g ^ ((2 ^ 64 - 1) / 3) ≠ 1 := by decide +kernel
theorem g_pow_div_five_ne_one : g ^ ((2 ^ 64 - 1) / 5) ≠ 1 := by decide +kernel
theorem g_pow_div_seventeen_ne_one : g ^ ((2 ^ 64 - 1) / 17) ≠ 1 := by decide +kernel
theorem g_pow_div_257_ne_one : g ^ ((2 ^ 64 - 1) / 257) ≠ 1 := by decide +kernel
theorem g_pow_div_641_ne_one : g ^ ((2 ^ 64 - 1) / 641) ≠ 1 := by decide +kernel
theorem g_pow_div_65537_ne_one : g ^ ((2 ^ 64 - 1) / 65537) ≠ 1 := by decide +kernel
theorem g_pow_div_6700417_ne_one : g ^ ((2 ^ 64 - 1) / 6700417) ≠ 1 := by decide +kernel

/-- `g` generates `Kˣ`: its order is exactly `2^64 - 1`. -/
theorem orderOf_g : orderOf g = 2 ^ 64 - 1 := by
  refine orderOf_eq_of_pow_and_pow_div_prime g_pow_card_sub_one
    fun p hp hdvd ↦ ?_
  rw [card_sub_one_factorization] at hdvd
  simp only [Nat.Prime.dvd_mul hp, or_assoc] at hdvd
  rcases hdvd with h | h | h | h | h | h | h <;>
    rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]
  exacts [g_pow_div_three_ne_one, g_pow_div_five_ne_one, g_pow_div_seventeen_ne_one,
    g_pow_div_257_ne_one, g_pow_div_641_ne_one, g_pow_div_65537_ne_one,
    g_pow_div_6700417_ne_one]

/-- Distinct indices below `2^64 - 1` are distinct addresses. -/
theorem gpow_injOn : Set.InjOn addressOfIndex (Set.Iio (2 ^ 64 - 1)) := by
  rw [← orderOf_g]
  exact pow_injOn_Iio_orderOf

/-- `0` is not an address: no power of `g` vanishes. -/
theorem gpow_ne_zero (i : Nat) : addressOfIndex i ≠ 0 := pow_ne_zero i g_ne_zero

/-! ## Address indices

Adapted from leanVM `LeanVM/Semantics/Lemmas.lean` (`gLog?_spec`,
`gLog?_eq_none_iff`, `MemoryImage.read_gpow`) and
`LeanVM/Protocol/Extraction/Run.lean` (`gLogIn_powIndex`,
`boundaryOK_iff`) at the pinned revision. -/

/-- The specification of `addressIndex?` below `2^63` cells. -/
theorem gLog?_spec {κ : Nat} (hκ : κ < 64) {a : K} {i : Fin (2 ^ κ)} :
    addressIndex? κ a = some i ↔ a = addressOfIndex i := by
  unfold addressIndex?
  split_ifs with h
  · have hc := Classical.choose_spec h
    constructor
    · intro hi
      obtain rfl := Option.some.inj hi
      exact hc
    · intro hi
      have hbound : 2 ^ κ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hj : ((Classical.choose h : Fin (2 ^ κ)) : Nat) < 2 ^ 64 - 1 := by
        have := (Classical.choose h).isLt; omega
      have hi' : (i : Nat) < 2 ^ 64 - 1 := by have := i.isLt; omega
      exact congrArg some (Fin.ext (gpow_injOn hj hi' (hc.symm.trans hi)))
  · exact ⟨fun hi ↦ (nomatch hi), fun hi ↦ absurd ⟨i, hi⟩ h⟩

/-- `addressIndex?` fails exactly on non-addresses. -/
theorem gLog?_eq_none_iff {κ : Nat} {a : K} :
    addressIndex? κ a = none ↔ ∀ i : Fin (2 ^ κ), a ≠ addressOfIndex i := by
  unfold addressIndex?
  split_ifs with h
  · exact ⟨fun hn ↦ (nomatch hn), fun hn ↦ absurd h (not_exists.mpr hn)⟩
  · exact ⟨fun _ ↦ not_exists.mp h, fun _ ↦ rfl⟩

/-- Reading at the address of index `i` gives word `i`. -/
theorem read_gpow {κ : Nat} (hκ : κ < 64) (L : MemoryImage κ) (i : Fin (2 ^ κ)) :
    L.read (addressOfIndex i) = some (L i) := by
  rw [MemoryImage.read, (gLog?_spec hκ).mpr rfl, Option.map_some]

/-- The lanes of the powers `g^j`, `j < 2^64 - 1`, are distinct. -/
theorem lane_gpow_inj {i j : Nat} (hi : i < 2 ^ 64 - 1) (hj : j < 2 ^ 64 - 1)
    (h : (addressOfIndex i).lane = (addressOfIndex j).lane) : i = j :=
  gpow_injOn hi hj (K.lane_injective h)

/-- An index built from `g^i` past the indices whose lane is `k` reads `k`
from where it started. -/
theorem powIndexFrom_of_not {k : UInt64} :
    ∀ (n i : Nat) (m : Std.HashMap UInt64 Nat),
      (∀ j, i ≤ j → j < i + n → (addressOfIndex j).lane ≠ k) →
      (powIndexFrom n i (addressOfIndex i) m)[k]? = m[k]?
  | 0, _, _, _ => rfl
  | n + 1, i, m, h => by
    rw [powIndexFrom, show addressOfIndex i * g = addressOfIndex (i + 1) from (pow_succ g i).symm,
      powIndexFrom_of_not n (i + 1) _ fun j hj hj' ↦ h j (by omega) (by omega),
      Std.HashMap.getElem?_insert]
    split
    · rename_i hk
      exact absurd (beq_iff_eq.mp hk) (h i le_rfl (by omega))
    · rfl

/-- An index built over `[i, i + n)`, below `2^64 - 1`, maps the lane of
`g^j` to `j`. -/
theorem powIndexFrom_of_mem :
    ∀ (n i : Nat) (m : Std.HashMap UInt64 Nat) {j : Nat},
      i + n ≤ 2 ^ 64 - 1 → i ≤ j → j < i + n →
      (powIndexFrom n i (addressOfIndex i) m)[(addressOfIndex j).lane]? = some j
  | 0, _, _, _, _, h₁, h₂ => absurd h₂ (by omega)
  | n + 1, i, m, j, hn, h₁, h₂ => by
    rw [powIndexFrom, show addressOfIndex i * g = addressOfIndex (i + 1) from (pow_succ g i).symm]
    rcases h₁.lt_or_eq with h₁ | rfl
    · exact powIndexFrom_of_mem n (i + 1) _ (by omega) (by omega) (by omega)
    · rw [powIndexFrom_of_not n (i + 1) _ fun j' hj hj' hl ↦ by
          have := lane_gpow_inj (by omega) (by omega) hl; omega,
        Std.HashMap.getElem?_insert_self]

/-- The index lookup is `addressIndex?` on at most `2^63` words. -/
theorem gLogIn_powIndex {κ : Nat} (hκ : κ < 64) (a : K) :
    gLogIn (powIndex κ) κ a = addressIndex? κ a := by
  have hb : 2 ^ κ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases h : ∃ i : Fin (2 ^ κ), a = addressOfIndex i
  · obtain ⟨i, rfl⟩ := h
    rw [(gLog?_spec hκ).mpr rfl, gLogIn, powIndex,
      show (1 : K) = addressOfIndex 0 from (pow_zero g).symm,
      powIndexFrom_of_mem _ 0 _ (by omega) (Nat.zero_le _) (by omega)]
    simp [i.isLt]
  · rw [gLog?_eq_none_iff.mpr fun i hi ↦ h ⟨i, hi⟩, gLogIn, powIndex,
      show (1 : K) = addressOfIndex 0 from (pow_zero g).symm,
      powIndexFrom_of_not _ 0 _ fun j _ hj hl ↦ h ⟨⟨j, by omega⟩, (K.lane_injective hl).symm⟩,
      Std.HashMap.getElem?_empty]

/-- The Boolean boundary is `HoldsPublicInput`. -/
theorem boundaryOK_iff {prog : LeanIsaProgram} (input : PublicInput) (t : Execution prog) :
    boundaryOK input t = true ↔ HoldsPublicInput input t := by
  unfold boundaryOK HoldsPublicInput
  split_ifs with h
  · have hκ : t.logMemorySize < 64 := by have := h.2; unfold maxLogMem at this; omega
    have h1 : 1 < 2 ^ t.logMemorySize :=
      Nat.one_lt_two_pow (by unfold minLogMem at h; omega)
    rw [show addressOfIndex 0 =
        addressOfIndex ((⟨0, Nat.two_pow_pos t.logMemorySize⟩ :
          Fin (2 ^ t.logMemorySize)) : Nat) from rfl,
      show addressOfIndex 1 =
        addressOfIndex ((⟨1, h1⟩ : Fin (2 ^ t.logMemorySize)) : Nat) from rfl,
      read_gpow hκ, read_gpow hκ]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq]
    exact ⟨fun h' ↦ ⟨h.1, h.2, h'⟩, fun h' ↦ h'.2.2⟩
  · simp only [false_iff]
    exact fun h' ↦ h ⟨h'.1, h'.2.1⟩

/-! ## The run through the indices, and its counts

The forward direction only: a run that reaches the final state is found by
`stepsFrom`, with the same opcode counts as `Execution.opcodeCount`, and
the rows built from those steps fit `buildLayout`'s window. Adapted in
spirit from `stepsFrom_eq`/`runSteps_eq`/`opCount_traceSteps` and
`buildLayout_trace` in leanVM `LeanVM/Prover/Witness.lean` at the pinned
revision, reproved here in the weaker form existence needs. -/

theorem run_succ {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ}
    (n : Nat) (r : Registers K) :
    run prog img (n + 1) r =
      if r = Registers.final prog then none else step prog img r >>= run prog img n :=
  rfl

/-- A successful run is found through the address indices, recording steps
whose opcode counts are the run's. -/
theorem stepsFrom_some {prog : LeanIsaProgram} {κ : Nat} (hκ : κ < 64)
    (img : MemoryImage κ) :
    ∀ (n : Nat) (r : Registers K) (acc : Array Prover.Step) (rf : Registers K),
      run prog img n r = some rf →
      ∃ acc', Prover.stepsFrom (powIndex κ) (powIndex prog.logSize) prog
          (Vector.ofFn prog.instructions) img n r acc = some (acc', rf) ∧
        acc'.size = acc.size + n ∧
        ∀ op, Prover.opCount acc' op = Prover.opCount acc op +
          opcodeCountInRun prog img op n r
  | 0, r, acc, rf, h => by
    obtain rfl : rf = r := (Option.some.inj h).symm
    exact ⟨acc, rfl, by simp, fun op ↦ by simp [opcodeCountInRun]⟩
  | n + 1, r, acc, rf, h => by
    rw [run_succ] at h
    by_cases hr : r = Registers.final prog
    · rw [ite_eq_left hr] at h; exact nomatch h
    rw [ite_eq_right hr] at h
    obtain ⟨r', hstep, hrun⟩ := Option.bind_eq_some_iff.mp h
    -- the fetched instruction and its slot
    have hfetch : ∃ ins, prog.fetch r.pc = some ins ∧ execute img r ins = some r' := by
      have hne : prog.fetch r.pc ≠ none := by
        intro hf
        unfold step at hstep
        rw [hf] at hstep
        exact nomatch hstep
      obtain ⟨ins, hf⟩ := Option.ne_none_iff_exists.mp hne
      exact ⟨ins, hf.symm, by unfold step at hstep; simpa [hf.symm] using hstep⟩
    obtain ⟨ins, hf, hexec⟩ := hfetch
    obtain ⟨i, hi, hins⟩ : ∃ i : Fin (2 ^ prog.logSize),
        r.pc = addressOfIndex i ∧ prog.instructions i = ins := by
      unfold LeanIsaProgram.fetch at hf
      obtain ⟨i, hi, hins⟩ := Option.map_eq_some_iff.mp hf
      exact ⟨i, (gLog?_spec (lt_of_le_of_lt prog.logSize_le (by decide))).mp hi, hins⟩
    have hlog : gLogIn (powIndex prog.logSize) prog.logSize r.pc = some i := by
      rw [gLogIn_powIndex (lt_of_le_of_lt prog.logSize_le (by decide)), hi]
      exact (gLog?_spec (lt_of_le_of_lt prog.logSize_le (by decide))).mpr rfl
    have hread : Prover.readIn (powIndex κ) img = img.read := by
      funext a
      unfold Prover.readIn MemoryImage.read
      rw [gLogIn_powIndex hκ]
    have hexec' : executeWith (Prover.readIn (powIndex κ) img) r
        ((Vector.ofFn prog.instructions)[i]) = some r' := by
      have hci : (Vector.ofFn prog.instructions)[i] = prog.instructions i := by simp
      rw [hci, hins, hread]
      exact hexec
    obtain ⟨acc', hsteps, hsize, hcount⟩ :=
      stepsFrom_some hκ img n r' (acc.push ⟨r.pc, r.fp, i.val, ins⟩) rf hrun
    refine ⟨acc', ?_, by rw [hsize]; simp; omega, fun op ↦ ?_⟩
    · rw [Prover.stepsFrom, ite_eq_right hr, hlog]
      simp only []
      rw [hexec', show (Vector.ofFn prog.instructions)[i] = ins from by simp [hins]]
      exact hsteps
    · rw [hcount op]
      have hpush : Prover.opCount (acc.push ⟨r.pc, r.fp, i.val, ins⟩) op =
          Prover.opCount acc op + (if ins.opcode = op then 1 else 0) := by
        unfold Prover.opCount
        rw [Array.countP_push]
        by_cases hc : ins.opcode = op <;> simp [hc]
      rw [hpush]
      have hcount_run : opcodeCountInRun prog img op (n + 1) r =
          (if ins.opcode = op then 1 else 0) + opcodeCountInRun prog img op n r' := by
        show (match prog.fetch r.pc, step prog img r with
          | some ins', some r'' =>
            (if ins'.opcode = op then 1 else 0) + opcodeCountInRun prog img op n r''
          | _, _ => 0) = _
        rw [hf, show step prog img r = some r' from hstep]
      rw [hcount_run]
      omega

/-- The six opcode counts of a successful run sum to its length. -/
theorem sum_opcodeCountInRun {prog : LeanIsaProgram} {κ : Nat} (img : MemoryImage κ) :
    ∀ (n : Nat) (r rf : Registers K), run prog img n r = some rf →
      opcodeCountInRun prog img .xor n r + opcodeCountInRun prog img .mulNative n r +
        opcodeCountInRun prog img .setConstant n r + opcodeCountInRun prog img .deref n r +
        opcodeCountInRun prog img .jump n r + opcodeCountInRun prog img .keccak n r = n
  | 0, r, rf, _ => by simp [opcodeCountInRun]
  | n + 1, r, rf, h => by
    rw [run_succ] at h
    by_cases hr : r = Registers.final prog
    · rw [ite_eq_left hr] at h; exact nomatch h
    rw [ite_eq_right hr] at h
    obtain ⟨r', hstep, hrun⟩ := Option.bind_eq_some_iff.mp h
    have hfetch : ∃ ins, prog.fetch r.pc = some ins := by
      have hne : prog.fetch r.pc ≠ none := by
        intro hf
        unfold step at hstep
        rw [hf] at hstep
        exact nomatch hstep
      obtain ⟨ins, hf⟩ := Option.ne_none_iff_exists.mp hne
      exact ⟨ins, hf.symm⟩
    obtain ⟨ins, hf⟩ := hfetch
    have hone : ∀ op, opcodeCountInRun prog img op (n + 1) r =
        (if ins.opcode = op then 1 else 0) + opcodeCountInRun prog img op n r' := by
      intro op
      show (match prog.fetch r.pc, step prog img r with
        | some ins', some r'' =>
          (if ins'.opcode = op then 1 else 0) + opcodeCountInRun prog img op n r''
        | _, _ => 0) = _
      rw [hf, show step prog img r = some r' from hstep]
    rw [hone, hone, hone, hone, hone, hone]
    have ih := sum_opcodeCountInRun img n r' rf hrun
    cases hop : ins.opcode <;> simp [hop] <;> omega

/-! ### Rows fit the layout window -/

/-- One step pushes one row on one table and leaves the rest. -/
theorem tabs_stepRows {κ : Nat} (memIdx : Std.HashMap UInt64 Nat) (img : MemoryImage κ)
    (acc : Prover.Rows) (st : Prover.Step) (hsize : acc.tabs.size = 6) :
    (Prover.stepRows memIdx img acc st).tabs.size = 6 ∧
      ∀ j, j < 6 → ((Prover.stepRows memIdx img acc st).tabs.getD j #[]).size ≤
        (acc.tabs.getD j #[]).size + 1 := by
  obtain ⟨tabs, mem, bc⟩ := acc
  simp only [] at hsize ⊢
  unfold Prover.stepRows
  simp only []
  constructor
  · simp [Array.size_modify, hsize]
  · intro j hj
    by_cases hje : j = Prover.opTableIdx st.ins.opcode
    · subst hje
      have hlt : Prover.opTableIdx st.ins.opcode < tabs.size := by
        rw [hsize]; cases st.ins.opcode <;> decide
      simp [Array.getD, hlt, hsize, Array.getElem_modify, hj]
    · have hlt : j < tabs.size := by rw [hsize]; exact hj
      have hne : ¬Prover.opTableIdx st.ins.opcode = j := fun h ↦ hje h.symm
      simp [Array.getD, hlt, hsize, hj, hne, Array.getElem_modify]
/-- After folding over a list of steps, every table holds at most one row
per step. -/
theorem tabs_foldl {κ : Nat} (memIdx : Std.HashMap UInt64 Nat) (img : MemoryImage κ) :
    ∀ (L : List Prover.Step) (acc : Prover.Rows), acc.tabs.size = 6 →
      (L.foldl (Prover.stepRows memIdx img) acc).tabs.size = 6 ∧
        ∀ j, j < 6 → ((L.foldl (Prover.stepRows memIdx img) acc).tabs.getD j #[]).size ≤
          (acc.tabs.getD j #[]).size + L.length
  | [], acc, hsize => ⟨hsize, fun j _ ↦ by simp⟩
  | st :: L, acc, hsize => by
    have h1 := tabs_stepRows memIdx img acc st hsize
    have h2 := tabs_foldl memIdx img L (Prover.stepRows memIdx img acc st) h1.1
    refine ⟨h2.1, fun j hj ↦ ?_⟩
    have := h2.2 j hj
    have := h1.2 j hj
    simp only [List.foldl_cons, List.length_cons] at *
    omega

/-- The bytecode has `16 · 2^logSize` words. -/
theorem bytecodeWords_length (prog : LeanIsaProgram) :
    (bytecodeWords prog).length = 2 ^ (prog.logSize + 4) := by
  unfold bytecodeWords
  rw [List.length_flatMap]
  simp [List.length_map, List.length_finRange, pow_add]
  ring

theorem log2Strict_two_pow (k : Nat) : log2Strict (2 ^ k) = some k := by
  unfold log2Strict
  rw [ite_eq_left]
  · congr 1
    exact?
  · constructor
    · exact Nat.two_pow_pos k
    · exact?

/-- `buildLayout` accepts sizes in its window. -/
theorem buildLayout_isSome {prog : LeanIsaProgram} {κ : Nat}
    (hmem : minLogMem ≤ κ ∧ κ ≤ maxLogMem)
    (rows : List Nat) (hrows_len : rows.length = 6)
    (hrows_le : ∀ x ∈ rows, x ≤ 2 ^ 30) :
    (buildLayout (bytecodeWords prog) κ rows).isSome = true := by
  unfold buildLayout
  rw [bytecodeWords_length, log2Strict_two_pow]
  simp only []
  rw [ite_eq_left]
  · rfl
  · refine ⟨?_, hmem.1, hmem.2, ?_, ?_, ?_⟩
    · unfold busBits; omega
    · exact List.all_eq_true.mpr fun x hx ↦ decide_eq_true (hrows_le x hx)
    · have h := prog.logSize_le
      unfold maxLogBytecode busBits at *
      omega
    · rw [hrows_len]
      rfl

/-- **Witness existence from `c.Valid`.** A valid choice's execution holds
the public input and runs to the final state within the committed-size
cap; each gate of `witness?` — boundary, indexed run, committed size,
layout — is met, so the honest prover's witness exists. This is the
conjunct PR #5958 had to assume explicitly. -/
theorem result : ∀ c : LeanVM.CompletenessChoice, c.Valid →
    (LeanVM.Prover.witness? c.program c.input c.execution).isSome = true := by
  intro c hc
  obtain ⟨⟨hholds, hrun⟩, hcap, -, -⟩ := hc
  set prog := c.program with hprog
  set t := c.execution with ht
  have hκ : t.logMemorySize < 64 := by
    have := hholds.2.1; unfold maxLogMem at this; omega
  -- the indexed run finds the steps, with the run's opcode counts
  obtain ⟨steps, hsteps, hsize, hcount⟩ :=
    stepsFrom_some hκ t.memory t.stepCount Registers.initial #[] (Registers.final prog) hrun
  have hcount' : ∀ op, Prover.opCount steps op = t.opcodeCount op := by
    intro op
    rw [hcount op]
    simp [Prover.opCount, Execution.opcodeCount]
  have hrunSteps : Prover.runSteps (powIndex t.logMemorySize) (powIndex prog.logSize)
      prog t = some steps := by
    unfold Prover.runSteps
    rw [hsteps]
    simp
  -- committed size through the counts is the execution's
  have hcommitted : Prover.committedSizeOf prog.logSize t.logMemorySize
      (Prover.opCount steps) = t.committedSize := by
    simp only [Prover.committedSizeOf, Execution.committedSize, hcount']
    rw [hprog]
  -- step count is bounded by the committed size
  have hsum : t.opcodeCount .xor + t.opcodeCount .mulNative +
        t.opcodeCount .setConstant + t.opcodeCount .deref +
        t.opcodeCount .jump + t.opcodeCount .keccak = t.stepCount :=
    sum_opcodeCountInRun t.memory t.stepCount Registers.initial (Registers.final prog) hrun
  have hheight : ∀ op, t.opcodeCount op ≤ 2 ^ log2Ceil (t.opcodeCount op) := by
    intro op
    exact?
  have hkeccakHeight : t.opcodeCount .keccak ≤
      2 ^ max (log2Ceil (t.opcodeCount .keccak)) 9 :=
    le_trans (hheight .keccak)
      (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hstep_le : t.stepCount ≤ 2 ^ 30 := by
    have hcomm : t.committedSize =
        4 * 2 ^ t.logMemorySize + 2 ^ prog.logSize +
          15 * 2 ^ log2Ceil (t.opcodeCount .xor) +
          15 * 2 ^ log2Ceil (t.opcodeCount .mulNative) +
          8 * 2 ^ log2Ceil (t.opcodeCount .setConstant) +
          15 * 2 ^ log2Ceil (t.opcodeCount .deref) +
          14 * 2 ^ log2Ceil (t.opcodeCount .jump) +
          35 * 2 ^ max (log2Ceil (t.opcodeCount .keccak)) 9 +
          2 ^ 6 * 2 ^ max (log2Ceil (t.opcodeCount .keccak)) 9 := rfl
    have h1 := hheight .xor
    have h2 := hheight .mulNative
    have h3 := hheight .setConstant
    have h4 := hheight .deref
    have h5 := hheight .jump
    rw [hcomm] at hcap
    generalize 2 ^ log2Ceil (t.opcodeCount .xor) = a at *
    generalize 2 ^ log2Ceil (t.opcodeCount .mulNative) = b at *
    generalize 2 ^ log2Ceil (t.opcodeCount .setConstant) = cc at *
    generalize 2 ^ log2Ceil (t.opcodeCount .deref) = d at *
    generalize 2 ^ log2Ceil (t.opcodeCount .jump) = e at *
    generalize 2 ^ max (log2Ceil (t.opcodeCount .keccak)) 9 = f at *
    generalize 2 ^ t.logMemorySize = gg at *
    generalize 2 ^ prog.logSize = hh at *
    omega
  -- the rows: six tables, each at most one row per step
  set acc := Prover.rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps with hacc
  have hfold : acc = steps.toList.foldl
      (Prover.stepRows (powIndex t.logMemorySize) t.memory)
      ⟨Array.replicate 6 #[], Array.replicate (2 ^ t.logMemorySize) 1,
        Array.replicate (2 ^ prog.logSize) 1⟩ := by
    rw [hacc]
    unfold Prover.rowsOf
    rw [Array.foldl_eq_foldl_toList]
  have htabs := tabs_foldl (powIndex t.logMemorySize) t.memory steps.toList
    ⟨Array.replicate 6 #[], Array.replicate (2 ^ t.logMemorySize) 1,
      Array.replicate (2 ^ prog.logSize) 1⟩ (by simp)
  rw [← hfold] at htabs
  have hrows_len : (acc.tabs.toList.map (·.size)).length = 6 := by
    simp [htabs.1]
  have hrows_le : ∀ x ∈ acc.tabs.toList.map (·.size), x ≤ 2 ^ 30 := by
    intro x hx
    obtain ⟨tab, htab, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, htabj⟩ : ∃ j, j < 6 ∧ acc.tabs.getD j #[] = tab := by
      obtain ⟨j, hjlen, hjtab⟩ := List.mem_iff_getElem.mp htab
      refine ⟨j, by simpa [htabs.1] using hjlen, ?_⟩
      have hj6 : j < acc.tabs.size := by
        rw [htabs.1]; simpa [htabs.1] using hjlen
      simp [Array.getD, hj6, ← hjtab]
    have hle := htabs.2 j hj
    rw [htabj] at hle
    have hinit : ((⟨Array.replicate 6 #[], Array.replicate (2 ^ t.logMemorySize) 1,
        Array.replicate (2 ^ prog.logSize) 1⟩ : Prover.Rows).tabs.getD j #[]).size = 0 := by
      simp [Array.getD, hj]
    rw [hinit] at hle
    have hsteps_size : steps.size = t.stepCount := by
      rw [hsize]; simp
    simp [hsteps_size] at hle
    omega
  -- assemble the gates of `witness?`
  unfold Prover.witness?
  rw [ite_eq_left ((boundaryOK_iff c.input t).mpr hholds)]
  simp only []
  rw [hrunSteps]
  simp only []
  rw [ite_eq_left (show Prover.committedSizeOf prog.logSize t.logMemorySize
      (Prover.opCount steps) ≤ Prover.maxCommitted from by
    rw [hcommitted]; exact hcap)]
  have hlayout := buildLayout_isSome (prog := prog) ⟨hholds.1, hholds.2.1⟩
    (acc.tabs.toList.map (·.size)) hrows_len hrows_le
  cases hbl : buildLayout (bytecodeWords prog) t.logMemorySize
      (acc.tabs.toList.map (·.size)) with
  | none => rw [hbl] at hlayout; exact nomatch hlayout
  | some layout => simp [hbl]

end Contribution

#print axioms Contribution.result
#print log2Ceil
#print bitLength
#check @Array.foldl_toList
#check @List.foldl_toArray
example (n : Nat) : n ≤ 2 ^ log2Ceil n := by apply?
example (k : Nat) : bitLength (2 ^ k) = k + 1 := by apply?
example (k : Nat) : 2 ^ k &&& (2 ^ k - 1) = 0 := by apply?
