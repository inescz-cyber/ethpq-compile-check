import Spec.Verifier.Keccak
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open LeanVM.Protocol.Verifier
open LeanVM.Parameters
open LeanVM.Semantics
open LeanVM.Protocol.Compile

namespace Aux

/-- The iota sum inside `verifyKeccakLayer`, with the segment weights and
claim weights abstracted: `step` enters only through the round-constant
index `keccakDepth * (segment + 1) - step - 1`. -/
theorem iota_eq_of_ge (segs weights : List LeanVM.Parameters.E) (step : Nat)
    (hstep : 23 ≤ step) :
    sumE ((List.range keccakSegments).map fun segment =>
      segs.getD segment 0 * sumE ((List.range 64).filterMap fun z =>
        if (keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0).toNat.testBit z
        then some (weights.getD z 0) else none))
    = sumE ((List.range keccakSegments).map fun segment =>
      segs.getD segment 0 * sumE ((List.range 64).filterMap fun z =>
        if (keccakRC.getD (keccakDepth * (segment + 1) - 23 - 1) 0).toNat.testBit z
        then some (weights.getD z 0) else none)) := by
  have h0 : keccakDepth * (0 + 1) - step - 1 = 0 := by
    simp only [keccakDepth]; omega
  have h1 : keccakDepth * (1 + 1) - step - 1 = 0 := by
    simp only [keccakDepth]; omega
  have h0' : keccakDepth * (0 + 1) - 23 - 1 = 0 := by
    simp only [keccakDepth]
  have h1' : keccakDepth * (1 + 1) - 23 - 1 = 0 := by
    simp only [keccakDepth]
  have ha : 12 - step - 1 = 0 := by omega
  have hb : 24 - step - 1 = 0 := by omega
  simp only [keccakSegments, keccakDepth]
  norm_num [List.range_succ, h0, h1, h0', h1', ha, hb]

theorem layer_eq_of_ge (logSteps step : Nat) (claim : KeccakClaim)
    (hstep : 23 ≤ step) :
    verifyKeccakLayer logSteps step claim
      = verifyKeccakLayer logSteps 23 claim := by
  have h := iota_eq_of_ge (eqKernel (claim.point.drop (logSteps - 4)))
    claim.weights step hstep
  unfold verifyKeccakLayer
  first
    | rw [h]
    | simp only [h]
    | (simp only [keccakSegments, keccakDepth] at h ⊢
       rw [h])

end Aux

namespace Contribution

theorem result :
    (∀ (logSteps step : Nat) (claim : LeanVM.Protocol.Verifier.KeccakClaim),
      23 ≤ step →
      LeanVM.Protocol.Verifier.verifyKeccakLayer logSteps step claim
        = LeanVM.Protocol.Verifier.verifyKeccakLayer logSteps 23 claim)
    ∧ LeanVM.Protocol.Verifier.keccakDepth = 12
    ∧ LeanVM.Protocol.Verifier.keccakSegments = 2
    ∧ LeanVM.Parameters.keccakRC.length = 24
    ∧ LeanVM.Parameters.keccakRC.getD
        (LeanVM.Protocol.Verifier.keccakDepth * (0 + 1) - 23 - 1) 0 = 1
    ∧ LeanVM.Parameters.keccakRC.getD
        (LeanVM.Protocol.Verifier.keccakDepth * (1 + 1) - 23 - 1) 0 = 1
    ∧ LeanVM.Parameters.keccakRC.getD
        (LeanVM.Protocol.Verifier.keccakDepth * (1 + 1) - 22 - 1) 0 = 0x8082
    ∧ LeanVM.Parameters.keccakRC.getD
        (LeanVM.Protocol.Verifier.keccakDepth * (0 + 1) - 11 - 1) 0 = 1
    ∧ LeanVM.Parameters.keccakRC.getD
        (LeanVM.Protocol.Verifier.keccakDepth * (1 + 1) - 11 - 1) 0
        = 0x8000808B
    ∧ (∀ step : Nat, step < LeanVM.Protocol.Verifier.keccakDepth →
        LeanVM.Protocol.Verifier.keccakDepth * (0 + 1) - step - 1
          < LeanVM.Parameters.keccakRC.length
        ∧ 12 ≤ LeanVM.Protocol.Verifier.keccakDepth * (1 + 1) - step - 1
        ∧ LeanVM.Protocol.Verifier.keccakDepth * (1 + 1) - step - 1
          < LeanVM.Parameters.keccakRC.length)
    ∧ List.range LeanVM.Protocol.Verifier.keccakDepth
        = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by
  refine ⟨fun logSteps step claim hstep => Aux.layer_eq_of_ge logSteps step claim hstep,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro step hstep
    have hlen : keccakRC.length = 24 := rfl
    simp only [keccakDepth, hlen] at hstep ⊢
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rfl

end Contribution

#print axioms Contribution.result
