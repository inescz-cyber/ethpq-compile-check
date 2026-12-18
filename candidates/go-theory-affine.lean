import EthLib.Execution.Proofs.Evm.Instructions.LogData

namespace Contribution

open EthLib.Base EthLib.Execution.Evm
open EthLib.Execution.Blocks (Log)

/-- Exact Glamsterdam state-gas classification of `logStep`, closing the
    limitation of merged pq-evm-blueprints #718 ("Covers logStep n over
    the Nat GasMeter; does not cover Glamsterdam state-gas reservoir
    accounting").

    Under `StateGasMeter` (EIP-8037), LOGn pays only execution gas:
    the total charge is `logCost words.length size` plus the memory
    growth cost, where `logCost n size = 375 + 8 * size.toNat + 375 * n`.
    With the operands on the stack, for every fork and every frame:

    1. If `gasLeft` is below the charge, the result is exactly
       `.error .outOfGas`, even when `gasLeft + reservoir` would cover
       the charge: the reservoir never rescues an execution-gas charge
       (contrast `chargeState`, which draws the reservoir first), and
       out-of-gas precedes the static-frame error.
    2. If `gasLeft` covers the charge and the frame is static, the
       result is exactly `.error .writeInStaticContext`.
    3. If `gasLeft` covers the charge and the frame is not static, the
       step succeeds, `gasLeft` drops by exactly the charge, and the
       reservoir-side fields `reservoir`, `baseline`, `spill`,
       `committed` and `grant` are all unchanged; the stack loses the
       operands, `pc` advances by one, memory is extended by exactly
       the growth amount, and exactly the named log is appended to both
       log records.
    4. Success is equivalent to the charge being covered by `gasLeft`
       alone and the frame not being static. -/
theorem result {fork : Fork} (evm : Evm fork StateGasMeter)
    (start size : U256) (words rest : List U256)
    (stack : evm.stack.val = start :: size :: (words ++ rest)) :
    let growth := extendMemory evm.memory.size [(start, size)]
    let charge := logCost words.length size + growth.cost
    logCost words.length size = 375 + 8 * size.toNat + 375 * words.length ∧
    (evm.gas.gasLeft < charge →
      logStep words.length evm = .error .outOfGas) ∧
    (evm.gas.gasLeft < charge → charge ≤ evm.gas.gasLeft + evm.gas.reservoir →
      logStep words.length evm = .error .outOfGas) ∧
    (charge ≤ evm.gas.gasLeft → evm.message.isStatic = true →
      logStep words.length evm = .error .writeInStaticContext) ∧
    (charge ≤ evm.gas.gasLeft → evm.message.isStatic = false →
      ∃ after, logStep words.length evm = .ok after ∧
        after.gas.gasLeft = evm.gas.gasLeft - charge ∧
        after.gas.reservoir = evm.gas.reservoir ∧
        after.gas.baseline = evm.gas.baseline ∧
        after.gas.spill = evm.gas.spill ∧
        after.gas.committed = evm.gas.committed ∧
        after.gas.grant = evm.gas.grant ∧
        after.stack.val = rest ∧
        after.pc = evm.pc + 1 ∧
        after.memory = memoryExtend evm.memory growth.expandBy ∧
        after.state = evm.state ∧
        after.message = evm.message ∧
        after.code = evm.code ∧
        after.substate.logs = evm.substate.logs.push
          ⟨evm.message.currentTarget, words.map U256.toBeBytes,
            memoryReadBytes (memoryExtend evm.memory growth.expandBy)
              start.toNat size.toNat⟩ ∧
        after.substate.simulatedLogs = evm.substate.simulatedLogs.push
          ⟨evm.message.currentTarget, words.map U256.toBeBytes,
            memoryReadBytes (memoryExtend evm.memory growth.expandBy)
              start.toNat size.toNat⟩) ∧
    ((∃ after, logStep words.length evm = .ok after) ↔
      charge ≤ evm.gas.gasLeft ∧ evm.message.isStatic = false) := by
  intro growth charge
  have hcost : logCost words.length size
      = 375 + 8 * size.toNat + 375 * words.length := by
    simp [logCost, GasCosts.OPCODE_LOG_BASE, GasCosts.OPCODE_LOG_DATA_PER_BYTE,
      GasCosts.OPCODE_LOG_TOPIC]
  have hcons := logStep_cons stack
  -- The charge under the Glamsterdam meter touches `gasLeft` only.
  have hcharge : ∀ amount : Nat,
      GasMeter.charge evm.gas amount =
        if evm.gas.gasLeft < amount then .error .outOfGas
        else .ok { evm.gas with gasLeft := evm.gas.gasLeft - amount } := by
    intro amount
    simp only [GasMeter.charge, StateGasMeter.charge]
  refine ⟨hcost, ?_, ?_, ?_, ?_, ?_⟩
  · intro hlt
    rw [hcons]
    simp [hcharge, hlt, bind, Except.bind]
  · intro hlt _
    rw [hcons]
    simp [hcharge, hlt, bind, Except.bind]
  · intro hle hstatic
    rw [hcons]
    simp [hcharge, show ¬ evm.gas.gasLeft < charge by omega, hstatic,
      bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · intro hle hstatic
    refine ⟨{ evm with
      stack := ⟨rest, by
        have bounded := evm.stack.property
        rw [stack, List.length_cons, List.length_cons, List.length_append] at bounded
        omega⟩
      gas := { evm.gas with gasLeft := evm.gas.gasLeft - charge }
      memory := memoryExtend evm.memory growth.expandBy
      pc := evm.pc + 1
      substate := { evm.substate with
        logs := evm.substate.logs.push
          ⟨evm.message.currentTarget, words.map U256.toBeBytes,
            memoryReadBytes (memoryExtend evm.memory growth.expandBy)
              start.toNat size.toNat⟩
        simulatedLogs := evm.substate.simulatedLogs.push
          ⟨evm.message.currentTarget, words.map U256.toBeBytes,
            memoryReadBytes (memoryExtend evm.memory growth.expandBy)
              start.toNat size.toNat⟩ } }, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hcons]
    simp [hcharge, show ¬ evm.gas.gasLeft < charge by omega, hstatic,
      bind, Except.bind, pure, Except.pure]
  · constructor
    · rintro ⟨after, hok⟩
      by_cases hlt : evm.gas.gasLeft < charge
      · rw [hcons] at hok
        simp [hcharge, hlt, bind, Except.bind] at hok
      · refine ⟨by omega, ?_⟩
        by_cases hstatic : evm.message.isStatic = true
        · rw [hcons] at hok
          simp [hcharge, hlt, hstatic, bind, Except.bind,
            throw, throwThe, MonadExceptOf.throw] at hok
        · exact Bool.eq_false_iff.mpr (by simpa using hstatic)
    · rintro ⟨hle, hstatic⟩
      rw [hcons]
      simp [hcharge, show ¬ evm.gas.gasLeft < charge by omega, hstatic,
        bind, Except.bind, pure, Except.pure]

end Contribution

#print axioms Contribution.result
