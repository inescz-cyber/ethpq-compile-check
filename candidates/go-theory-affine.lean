import EthLib.Execution.Proofs.Evm.Instructions.LogData

namespace Contribution

open EthLib.Base EthLib.Execution.Evm
open EthLib.Execution.Blocks (Log)


/-- Popping the topic words takes them top first and keeps the frame. -/
private theorem popTopics_append {fork : Fork} {Meter : Type} [GasMeter Meter] :
    ∀ (words rest : List U256) (evm : Evm fork Meter)
      (h : evm.stack.val = words ++ rest),
      popTopics evm words.length = .ok (words.map U256.toBeBytes,
        { evm with stack := ⟨rest, by
          have := evm.stack.property
          rw [h, List.length_append] at this
          omega⟩ }) := by
  intro words
  induction words with
  | nil =>
    intro rest evm h
    have hstk : evm.stack = ⟨rest, by simpa [h] using evm.stack.property⟩ :=
      Subtype.ext h
    rw [← hstk]
    simp [popTopics, List.length_nil, List.map_nil]
  | cons w words ih =>
    intro rest evm h
    have h1 : evm.stack.val = w :: (words ++ rest) := by
      simpa [List.cons_append] using h
    have hstk : evm.stack
        = ⟨w :: (words ++ rest), h1 ▸ evm.stack.property⟩ := Subtype.ext h1
    let evm' : Evm fork Meter := { evm with
      stack := ⟨words ++ rest, by
        have := evm.stack.property
        simp only [h1, List.length_cons, List.length_append] at this ⊢
        omega⟩ }
    have hpop : popWord evm = .ok (w, evm') := by
      simp [popWord, hstk, evm', Stack.pop, bind, Except.bind, pure, Except.pure]
    have hrec := ih rest evm' rfl
    simp [popTopics, List.length_cons, hpop, hrec, evm', List.map_cons,
      bind, Except.bind, pure, Except.pure]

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
  -- Pop the operands: start, size, then the topic words.
  have hstk0 : evm.stack
      = ⟨start :: size :: (words ++ rest), stack ▸ evm.stack.property⟩ :=
    Subtype.ext stack
  let evm1 : Evm fork StateGasMeter := { evm with
    stack := ⟨size :: (words ++ rest), by
      have := evm.stack.property; rw [stack, List.length_cons] at this; omega⟩ }
  let evm2 : Evm fork StateGasMeter := { evm with
    stack := ⟨words ++ rest, by
      have := evm.stack.property
      rw [stack, List.length_cons, List.length_cons] at this; omega⟩ }
  let evm3 : Evm fork StateGasMeter := { evm with
    stack := ⟨rest, by
      have := evm.stack.property
      rw [stack, List.length_cons, List.length_cons, List.length_append] at this
      omega⟩ }
  have hp1 : popWord evm = .ok (start, evm1) := by
    simp [popWord, hstk0, Stack.pop, evm1, bind, Except.bind, pure, Except.pure]
  have hp2 : popWord evm1 = .ok (size, evm2) := by
    simp [popWord, evm1, Stack.pop, evm2, bind, Except.bind, pure, Except.pure]
  have htop : popTopics evm2 words.length
      = .ok (words.map U256.toBeBytes, evm3) := by
    have h := popTopics_append words rest evm2 rfl
    exact h
  -- The charge touches `gasLeft` only; the reservoir never pays it.
  have hch_err : evm.gas.gasLeft < charge →
      chargeGasAndMemory evm3 (logCost words.length size) [(start, size)]
        = .error .outOfGas := by
    intro hlt
    simp [chargeGasAndMemory, chargeGas, GasMeter.charge, StateGasMeter.charge,
      evm3, growth, charge, hlt, bind, Except.bind, pure, Except.pure]
  have hch_ok : charge ≤ evm.gas.gasLeft →
      chargeGasAndMemory evm3 (logCost words.length size) [(start, size)]
        = .ok { evm3 with
            gas := { evm.gas with gasLeft := evm.gas.gasLeft - charge }
            memory := memoryExtend evm.memory growth.expandBy } := by
    intro hle
    simp [chargeGasAndMemory, chargeGas, GasMeter.charge, StateGasMeter.charge,
      evm3, growth, charge, Nat.not_lt.mpr hle, bind, Except.bind, pure, Except.pure]
  have hOOG : evm.gas.gasLeft < charge →
      logStep words.length evm = .error .outOfGas := by
    intro hlt
    unfold logStep
    rw [hp1]; dsimp only [bind, Except.bind]
    rw [hp2]; dsimp only [bind, Except.bind]
    rw [htop]; dsimp only [bind, Except.bind]
    rw [hch_err hlt]
  have hStatic : charge ≤ evm.gas.gasLeft → evm.message.isStatic = true →
      logStep words.length evm = .error .writeInStaticContext := by
    intro hle hstat
    unfold logStep
    rw [hp1]; dsimp only [bind, Except.bind]
    rw [hp2]; dsimp only [bind, Except.bind]
    rw [htop]; dsimp only [bind, Except.bind]
    rw [hch_ok hle]; dsimp only [bind, Except.bind]
    rw [if_pos (by simp [evm3, hstat])]
    rfl
  have hOk : charge ≤ evm.gas.gasLeft → evm.message.isStatic = false →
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
              start.toNat size.toNat⟩ := by
    intro hle hnstat
    let log : Log := ⟨evm.message.currentTarget, words.map U256.toBeBytes,
      memoryReadBytes (memoryExtend evm.memory growth.expandBy)
        start.toNat size.toNat⟩
    have hlog : logStep words.length evm = .ok
        { evm3 with
          gas := { evm.gas with gasLeft := evm.gas.gasLeft - charge }
          pc := evm.pc + 1
          memory := memoryExtend evm.memory growth.expandBy
          substate := { evm.substate with
            logs := evm.substate.logs.push log
            simulatedLogs := evm.substate.simulatedLogs.push log } } := by
      unfold logStep
      rw [hp1]; dsimp only [bind, Except.bind]
      rw [hp2]; dsimp only [bind, Except.bind]
      rw [htop]; dsimp only [bind, Except.bind]
      rw [hch_ok hle]; dsimp only [bind, Except.bind]
      rw [if_neg (by simp [evm3, hnstat])]
      rfl
    exact ⟨_, hlog, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  refine ⟨hcost, hOOG, fun hlt _ => hOOG hlt, hStatic, hOk, ?_⟩
  constructor
  · rintro ⟨after, hok⟩
    by_cases hlt : evm.gas.gasLeft < charge
    · rw [hOOG hlt] at hok; cases hok
    · refine ⟨by omega, ?_⟩
      by_cases hstat : evm.message.isStatic = true
      · rw [hStatic (by omega) hstat] at hok; cases hok
      · exact Bool.eq_false_iff.mpr (by simpa using hstat)
  · rintro ⟨hle, hnstat⟩
    obtain ⟨after, hok, -⟩ := hOk hle hnstat
    exact ⟨after, hok⟩

end Contribution

#print axioms Contribution.result
