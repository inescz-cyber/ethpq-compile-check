import Security.LeanVmCompleteness
import Spec.Prover.Columns
import CompPoly.Fields.Binary.BF64
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
namespace Contribution
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Protocol.Verifier

#check @log2Ceil
#check @bitLength
#check @LeanVM.Protocol.Verifier.log2Strict
#check @BF64.mul
#check @BinaryField.toPoly
#check @BinaryField.carryLessMul
#check @BF64.reduce
#check @BF64.foldStep
#check @BF64.highHalf
#check @BF64.lowHalf
#check @BF64.reductionConstant
#check @BinaryField.zeroExtendTo
#check @BinaryField.toPoly_xor
#check @BinaryField.toPoly_carryLessMul
#check @BF64.toPoly_reductionConstant
#check @BF64.baseTail_eq
#check @BinaryField.toPoly_shiftLeft_no_overflow
#check @BinaryField.toPoly_zeroExtendTo
#check @LeanVM.Protocol.Verifier.tables
#check @LeanVM.Protocol.Verifier.busBits
#check @LeanVM.Prover.buildLayout
#check @LeanVM.bytecodeWords
#check @orderOf_eq_of_pow_and_pow_div_prime
#check @pow_injOn_Iio_orderOf
#check @FiniteField.pow_card_sub_one_eq_one

example (k : Nat) : log2Strict (2 ^ k) = some k := by
  unfold log2Strict
  sorry
example (prog : LeanIsaProgram) : (bytecodeWords prog).length = 16 * 2 ^ prog.logSize := by
  unfold bytecodeWords
  sorry
example (t : Execution prog) (h : ∀ op, Prover.opCount steps op = t.opcodeCount op) :
    Prover.committedSizeOf prog.logSize t.logMemorySize (Prover.opCount steps) = t.committedSize := by
  sorry

theorem chk3 : g ^ ((2 ^ 64 - 1) / 3) ≠ 1 := by decide +kernel
theorem chk5 : g ^ ((2 ^ 64 - 1) / 5) ≠ 1 := by decide +kernel
theorem chk17 : g ^ ((2 ^ 64 - 1) / 17) ≠ 1 := by decide +kernel
theorem chk257 : g ^ ((2 ^ 64 - 1) / 257) ≠ 1 := by decide +kernel
theorem chk641 : g ^ ((2 ^ 64 - 1) / 641) ≠ 1 := by decide +kernel
theorem chk65537 : g ^ ((2 ^ 64 - 1) / 65537) ≠ 1 := by decide +kernel
theorem chk6700417 : g ^ ((2 ^ 64 - 1) / 6700417) ≠ 1 := by decide +kernel
end Contribution
