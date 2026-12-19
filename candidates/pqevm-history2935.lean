import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage
import EthLib.Execution.Proofs.Evm.Logic.LessGas

namespace Contribution

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.HistoryStorage

variable {fork : Fork} {message : Message fork} {gas : Nat}
  {state : EthLib.Execution.State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- A halted frame keeps its description when the gas left is renamed by an equality. -/
private theorem halted_gas {reverted : Bool} {output : ByteArray} {g g' : Nat}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate} {evm : Evm fork Nat}
    (h : g = g') (hh : Halted reverted output g st ss evm) :
    Halted reverted output g' st ss evm := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
  exact ⟨h1, h2, h3, h ▸ h4, h5, h6⟩

/-- JUMPDEST, PUSH0, PUSH0 and REVERT, at byte 66, revert with no output for exactly 5 gas. -/
private theorem revertExact {stack : List U256} (hfork : .shapella ≤ fork)
    (hstack : stack.length ≤ 4) (hgas : 5 ≤ gas) :
    SpecG fork (At CODE message 66 stack .empty gas state substate returnData)
      (Halted true .empty (gas - 5) state substate) := by
  evm_stepG [CODE, CODE_NUMBER]
  refine SpecG.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by omega)
    (by simp only [STACK_LIMIT, List.length_cons]; omega)) ?_
  refine SpecG.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by omega)
    (by simp only [STACK_LIMIT, List.length_cons]; omega)) ?_
  refine SpecG.consequence (revertG (code := CODE) (pc := 69) (gas := gas - 5) (start := 0) (size := 0) (rest := stack) (memory := .empty) (message := message) (state := state) (substate := substate) (returnData := returnData) (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_
  intro evm h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [extendMemory_of_length_eq_zero] at h3 h4
  refine ⟨h1, h2, ?_, by dsimp only at h4; omega, h5, h6⟩
  rw [h3]
  rfl

/-- PUSH0, MSTORE, PUSH1 32, PUSH0 and RETURN, at byte 60, return the word for exactly 13 gas. -/
private theorem returnExact {word : U256} (hfork : .shapella ≤ fork) (hgas : 13 ≤ gas) :
    SpecG fork (At CODE message 60 [word] .empty gas state substate returnData)
      (Halted false (wordBytes word) (gas - 13) state substate) := by
  refine SpecG.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by omega) (by simp [STACK_LIMIT])) ?_
  refine SpecG.seq (mstoreG (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER])
    (by simp only [ByteArray.size_empty, extendMemory_word]; omega)) ?_
  rw [ByteArray.size_empty, extendMemory_word]
  dsimp only
  rw [show BitVec.toNat (0 : U256) = 0 from rfl,
    memoryWrite_whole (by rw [size_memoryExtend, size_wordBytes]; rfl)]
  refine SpecG.seq (push1G (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER]) (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine SpecG.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by omega) (by simp [STACK_LIMIT])) ?_
  have hle : extendMemory (wordBytes word).size [(0, 32#256)] =
      ⟨0, 0⟩ := extendMemory_of_le (by rw [size_wordBytes]; decide)
  refine SpecG.consequence (returnG (code := CODE) (pc := 65) (gas := gas - 13) (start := 0) (size := 32#256) (rest := []) (message := message) (state := state) (substate := substate) (returnData := returnData) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER])
    (by rw [hle]; exact Nat.zero_le _)) (fun _ h => h) ?_
  intro evm h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [hle] at h3 h4
  refine ⟨h1, h2, ?_, by dsimp only at h4; omega, h5, h6⟩
  rw [h3]
  dsimp only
  rw [memoryExtend_zero]
  conv => rhs; rw [← memoryReadBytes_whole (memory := wordBytes word)]
  rw [size_wordBytes]
  rfl

/-- From byte 54, the code reads the slot of the number `n` and returns its word.

It pays 24 gas plus the SLOAD price: 100 warm, 2100 cold. -/
private theorem loadExact {n : U256} (hfork : .shapella ≤ fork)
    (hgas : 24 + (if decide (U256.toBeBytes (slot n.toNat) ∉
      substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100) ≤ gas) :
    SpecG fork (At CODE message 54 [n] .empty gas state substate returnData)
      (Halted false (wordBytes (storageOf state message.currentTarget (slot n.toNat)))
        (gas - (24 + (if decide (U256.toBeBytes (slot n.toNat) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100)))
        (state.recordStorageRead message.currentTarget (U256.toBeBytes (slot n.toNat)))
        { substate with
          accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes (slot n.toNat)))) }) := by
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  rw [mod_eq_slot]
  refine SpecG.seq (sloadG (code := CODE) (pc := 59) (gas := gas - 11) (key := slot n.toNat)
    (rest := []) (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) rfl (by omega)) ?_
  refine SpecG.consequence (returnExact hfork (by omega)) (fun _ h => h) ?_
  intro evm h
  exact halted_gas (by omega) h

/-- The exact gas of a history read, by the class of its input.

The frame pays 47 gas to revert on an input that is not 32 bytes, 79 to revert on a
number at or after the block number, 106 to revert on a number more than 8191 blocks
old, and 125 plus the SLOAD price (100 warm, 2100 cold) to return the hash. -/
private theorem specExact (hfork : .shapella ≤ fork)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hnumber : 1 ≤ message.blockEnv.number) (hbound : message.blockEnv.number < 2 ^ 256)
    (hsize : message.data.size < 2 ^ 256)
    (hgas : (if message.data.size ≠ 32 then 47
      else if message.blockEnv.number ≤ (inputWord message.data).toNat then 79
      else if (inputWord message.data).toNat + HISTORY_SERVE_WINDOW <
          message.blockEnv.number then 106
      else 125 + (if decide (U256.toBeBytes (slot (inputWord message.data).toNat) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100)) ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      (message.data.size ≠ 32 →
        Halted true .empty (gas - 47) state substate evm) ∧
      (message.data.size = 32 ∧ message.blockEnv.number ≤ (inputWord message.data).toNat →
        Halted true .empty (gas - 79) state substate evm) ∧
      (message.data.size = 32 ∧ (inputWord message.data).toNat < message.blockEnv.number ∧
          (inputWord message.data).toNat + HISTORY_SERVE_WINDOW < message.blockEnv.number →
        Halted true .empty (gas - 106) state substate evm) ∧
      (message.data.size = 32 ∧ (inputWord message.data).toNat < message.blockEnv.number ∧
          message.blockEnv.number ≤
            (inputWord message.data).toNat + HISTORY_SERVE_WINDOW →
        Halted false
          (wordBytes (storageOf state message.currentTarget
            (slot (inputWord message.data).toNat)))
          (gas - (125 + (if decide (U256.toBeBytes (slot (inputWord message.data).toNat) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100)))
          (state.recordStorageRead message.currentTarget
            (U256.toBeBytes (slot (inputWord message.data).toNat)))
          { substate with
            accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
              ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                (U256.toBeBytes (slot (inputWord message.data).toNat)))) } evm) := by
  simp only [inputWord] at hgas ⊢
  have hc : equal (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe)
      message.caller.toU256 = 0 := by
    rw [equal, if_neg]
    intro e
    apply hcaller
    apply EthLib.Base.Address.toU256_injective
    rw [← e]
    apply BitVec.eq_of_toNat_eq
    rw [SYSTEM_ADDRESS, EthLib.Base.toNat_toU256_toAddressMasked]
    rfl
  have h47 : 47 ≤ gas := by
    by_cases h1 : message.data.size ≠ 32
    · simpa [h1] using hgas
    · by_cases h2 : message.blockEnv.number ≤ (loadWord message.data 0 32).toNat
      · have := hgas; simp only [h1, ↓reduceIte, h2] at this; omega
      · by_cases h3 : (loadWord message.data 0 32).toNat + HISTORY_SERVE_WINDOW <
            message.blockEnv.number
        · have := hgas; simp only [h1, ↓reduceIte, h2, h3] at this; omega
        · have := hgas; simp only [h1, ↓reduceIte, h2, h3] at this
          split at this <;> omega
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  by_cases h : message.data.size = 32
  · have h79 : 79 ≤ gas := by
      have hne : ¬ message.data.size ≠ 32 := by omega
      by_cases h2 : message.blockEnv.number ≤ (loadWord message.data 0 32).toNat
      · have := hgas; simp only [hne, ↓reduceIte, h2] at this; omega
      · by_cases h3 : (loadWord message.data 0 32).toNat + HISTORY_SERVE_WINDOW <
            message.blockEnv.number
        · have := hgas; simp only [hne, ↓reduceIte, h2, h3] at this; omega
        · have := hgas; simp only [hne, ↓reduceIte, h2, h3] at this
          split at this <;> omega
    have hs : sub (BitVec.ofNat 256 message.data.size) 32#256 = 0 := by rw [h]; rfl
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    have hpar : (sub (BitVec.ofNat 256 message.blockEnv.number) 1#256).toNat =
        message.blockEnv.number - 1 := by
      have hn := (BitVec.ofNat 256 message.blockEnv.number).isLt
      simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
      rw [show 2 ^ 256 - 1 + message.blockEnv.number =
        (message.blockEnv.number - 1) + 2 ^ 256 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : (loadWord message.data 0 32).toNat < message.blockEnv.number
    · have h106 : 106 ≤ gas := by
        have hne : ¬ message.data.size ≠ 32 := by omega
        have h2 : ¬ message.blockEnv.number ≤ (loadWord message.data 0 32).toNat := by omega
        by_cases h3 : (loadWord message.data 0 32).toNat + HISTORY_SERVE_WINDOW <
            message.blockEnv.number
        · have := hgas; simp only [hne, ↓reduceIte, h2, h3] at this; omega
        · have := hgas; simp only [hne, ↓reduceIte, h2, h3] at this
          split at this <;> omega
      have hc1 : greaterThan (loadWord message.data 0 32)
          (sub (BitVec.ofNat 256 message.blockEnv.number) 1#256) = 0 := by
        rw [greaterThan, ite_eq_right_iff, hpar]
        intro e
        exact absurd e (by omega)
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      have hdiff : (sub (BitVec.ofNat 256 message.blockEnv.number)
          (loadWord message.data 0 32)).toNat =
          message.blockEnv.number - (loadWord message.data 0 32).toNat := by
        have hn := (loadWord message.data 0 32).isLt
        simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
        rw [show 2 ^ 256 - (loadWord message.data 0 32).toNat + message.blockEnv.number =
          (message.blockEnv.number - (loadWord message.data 0 32).toNat) + 2 ^ 256 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases hle : message.blockEnv.number ≤
          (loadWord message.data 0 32).toNat + HISTORY_SERVE_WINDOW
      · have hsucc : 125 + (if decide (U256.toBeBytes (slot (loadWord message.data 0 32).toNat) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100) ≤ gas := by
          have hne : ¬ message.data.size ≠ 32 := by omega
          have h2 : ¬ message.blockEnv.number ≤ (loadWord message.data 0 32).toNat := by omega
          have h3 : ¬ (loadWord message.data 0 32).toNat + HISTORY_SERVE_WINDOW <
              message.blockEnv.number := by omega
          have := hgas; simp only [hne, h2, h3, ↓reduceIte] at this; exact this
        have hc2 : greaterThan (sub (BitVec.ofNat 256 message.blockEnv.number)
            (loadWord message.data 0 32)) 8191#256 = 0 := by
          rw [greaterThan, ite_eq_right_iff, hdiff]
          simp only [BitVec.toNat_ofNat, HISTORY_SERVE_WINDOW] at hle ⊢
          omega
        evm_stepG [CODE, CODE_NUMBER]
        refine SpecG.consequence (loadExact (gas := gas - 101) hfork (by omega)) (fun _ hh => hh) ?_
        intro evm hh
        refine ⟨fun hne => absurd h hne, fun hh2 => absurd hh2.2 (by omega),
          fun hh3 => absurd hh3.2.2 (by omega), fun _ => ?_⟩
        refine halted_gas ?_ hh
        rw [Nat.sub_sub]
        congr 1
        by_cases hc : U256.toBeBytes (slot (loadWord message.data 0 32).toNat) ∈
            substate.accessedStorageKeys.getD message.currentTarget ∅ <;> simp [hc]
      · have hc2 : greaterThan (sub (BitVec.ofNat 256 message.blockEnv.number)
            (loadWord message.data 0 32)) 8191#256 ≠ 0 := by
          rw [greaterThan, hdiff]
          simp only [BitVec.toNat_ofNat, HISTORY_SERVE_WINDOW] at hle ⊢
          have hgt : message.blockEnv.number - (loadWord message.data 0 32).toNat >
              8191 % 2 ^ 256 := by omega
          simp [hgt]
        evm_stepG [CODE, CODE_NUMBER]
        refine SpecG.consequence (revertExact (gas := gas - 101) hfork (by simp) (by omega)) (fun _ hh => hh) ?_
        intro evm hh
        refine ⟨fun hne => absurd h hne, fun hh2 => absurd hh2.2 (by omega),
          fun _ => halted_gas (by omega) hh, fun hh4 => absurd hh4.2.2 (by omega)⟩
    · have hc1 : greaterThan (loadWord message.data 0 32)
          (sub (BitVec.ofNat 256 message.blockEnv.number) 1#256) ≠ 0 := by
        rw [greaterThan, hpar]
        have hgt : (loadWord message.data 0 32).toNat > message.blockEnv.number - 1 := by omega
        simp [hgt]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      refine SpecG.consequence (revertExact (gas := gas - 74) hfork (by simp) (by omega)) (fun _ hh => hh) ?_
      intro evm hh
      refine ⟨fun hne => absurd h hne, fun _ => halted_gas (by omega) hh,
        fun hh3 => absurd hh3.2.1 hlt, fun hh4 => absurd hh4.2.1 hlt⟩
  · have hs : sub (BitVec.ofNat 256 message.data.size) 32#256 ≠ 0 := by
      intro e
      have := congrArg BitVec.toNat e
      simp [sub, BitVec.toNat_sub, Nat.mod_eq_of_lt hsize] at this
      omega
    evm_stepG [CODE, CODE_NUMBER]
    refine SpecG.consequence (revertExact (gas := gas - 42) hfork (by simp) (by omega)) (fun _ hh => hh) ?_
    intro evm hh
    refine ⟨fun _ => halted_gas (by omega) hh, fun hh2 => absurd hh2.1 h,
      fun hh3 => absurd hh3.1 h, fun hh4 => absurd hh4.1 h⟩

/-- The exact minimum-gas frontier of an EIP-2935 history read.

From Shapella up to Glamsterdam, a call from an address other than the system address
to the history storage code pays exactly 47 gas to revert on an input that is not
32 bytes, 79 to revert on a number at or after the block number, and 106 to revert
on a number more than 8191 blocks old; in each revert class every run ends with an
error, and at or above the class price the run reverts with no output and exactly
the class price spent. A number inside the window returns the stored hash for
exactly 125 gas plus the SLOAD price, 225 warm and 2225 cold, and no run with
less gas than that price ends without an error. -/
theorem result {fork : Fork} {message : Message fork} {gas : Nat}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {returnData : ByteArray} {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {evm stopped : Evm fork Nat}
    (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hnumber : 1 ≤ message.blockEnv.number) (hbound : message.blockEnv.number < 2 ^ 256)
    (hsize : message.data.size < 2 ^ 256)
    (start : At CODE message 0 [] .empty gas state substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped) :
    (message.data.size ≠ 32 → stopped.error ≠ none ∧
      (47 ≤ gas → Halted true .empty (gas - 47) state substate stopped)) ∧
    (message.data.size = 32 ∧ message.blockEnv.number ≤ (inputWord message.data).toNat →
      stopped.error ≠ none ∧
      (79 ≤ gas → Halted true .empty (gas - 79) state substate stopped)) ∧
    (message.data.size = 32 ∧ (inputWord message.data).toNat < message.blockEnv.number ∧
        (inputWord message.data).toNat + HISTORY_SERVE_WINDOW < message.blockEnv.number →
      stopped.error ≠ none ∧
      (106 ≤ gas → Halted true .empty (gas - 106) state substate stopped)) ∧
    (message.data.size = 32 ∧ (inputWord message.data).toNat < message.blockEnv.number ∧
        message.blockEnv.number ≤ (inputWord message.data).toNat + HISTORY_SERVE_WINDOW →
      (125 + (if decide (U256.toBeBytes (slot (inputWord message.data).toNat) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)
          then 2100 else 100) ≤ gas →
        Halted false
          (wordBytes (storageOf state message.currentTarget
            (slot (inputWord message.data).toNat)))
          (gas - (125 + (if decide (U256.toBeBytes (slot (inputWord message.data).toNat) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100)))
          (state.recordStorageRead message.currentTarget
            (U256.toBeBytes (slot (inputWord message.data).toNat)))
          { substate with
            accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
              ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                (U256.toBeBytes (slot (inputWord message.data).toNat)))) } stopped) ∧
      (stopped.error = none →
        125 + (if decide (U256.toBeBytes (slot (inputWord message.data).toNat) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100) ≤ gas ∧
        Halted false
          (wordBytes (storageOf state message.currentTarget
            (slot (inputWord message.data).toNat)))
          (gas - (125 + (if decide (U256.toBeBytes (slot (inputWord message.data).toNat) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100)))
          (state.recordStorageRead message.currentTarget
            (U256.toBeBytes (slot (inputWord message.data).toNat)))
          { substate with
            accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
              ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                (U256.toBeBytes (slot (inputWord message.data).toNat)))) } stopped) ∧
      (gas < 125 + (if decide (U256.toBeBytes (slot (inputWord message.data).toNat) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)
          then 2100 else 100) → stopped.error ≠ none)) := by
  have frontier : ∀ (hcond : message.data.size = 32 ∧
        (inputWord message.data).toNat < message.blockEnv.number ∧
        message.blockEnv.number ≤ (inputWord message.data).toNat + HISTORY_SERVE_WINDOW),
      stopped.error = none →
      125 + (if decide (U256.toBeBytes (slot (inputWord message.data).toNat) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)
          then 2100 else 100) ≤ gas ∧
      Halted false
        (wordBytes (storageOf state message.currentTarget
          (slot (inputWord message.data).toNat)))
        (gas - (125 + (if decide (U256.toBeBytes (slot (inputWord message.data).toNat) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)
          then 2100 else 100)))
        (state.recordStorageRead message.currentTarget
          (U256.toBeBytes (slot (inputWord message.data).toNat)))
        { substate with
          accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes (slot (inputWord message.data).toNat)))) } stopped := by
    intro hcond hok
    obtain ⟨hcost, hrun', hout, hgas', hstate', hsub'⟩ := halted_of_specG (B := 2225)
      (cost := 125 + (if decide (U256.toBeBytes (slot (inputWord message.data).toNat) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100))
      (out := wordBytes (storageOf state message.currentTarget
        (slot (inputWord message.data).toNat)))
      (state' := state.recordStorageRead message.currentTarget
        (U256.toBeBytes (slot (inputWord message.data).toNat)))
      (substate' := { substate with
        accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
          ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
            (U256.toBeBytes (slot (inputWord message.data).toNat)))) })
      (fun g hgB hgcost => by
        refine SpecG.consequence (specExact (gas := g) hfork hcaller hnumber hbound hsize ?_)
          (fun _ hh => hh) (fun evm hh => hh.2.2.2 hcond)
        have hne : ¬ message.data.size ≠ 32 := by omega
        have h2 : ¬ message.blockEnv.number ≤ (inputWord message.data).toNat := by omega
        have h3 : ¬ (inputWord message.data).toNat + HISTORY_SERVE_WINDOW <
            message.blockEnv.number := by omega
        simp only [hne, ↓reduceIte, h2, h3]
        split <;> omega)
      start within hrun hok
    exact ⟨hcost, hrun', hok, hout, hgas', hstate', hsub'⟩
  refine ⟨fun hcond => ⟨?_, fun hge => ?_⟩, fun hcond => ⟨?_, fun hge => ?_⟩,
    fun hcond => ⟨?_, fun hge => ?_⟩, fun hcond => ⟨fun hge => ?_,
    frontier hcond, fun hlt hok => by
      have hcost := (frontier hcond hok).1
      omega⟩⟩
  · refine no_ok_of_specG (B := 47) (Q := fun g evm =>
      Halted true .empty (g - 47) state substate evm) (fun g hg => ?_) ?_ start within hrun
    · refine SpecG.consequence (specExact (gas := g) hfork hcaller hnumber hbound hsize ?_)
        (fun _ hh => hh) (fun evm hh => hh.1 hcond)
      rw [if_pos hcond]; omega
    · intro g evm hh
      rw [hh.2.1]; simp
  · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
      (specExact hfork hcaller hnumber hbound hsize
        (by rw [if_pos hcond]; omega)) start within
    rw [hrun] at hs
    cases hs
    exact hq.1 hcond
  · refine no_ok_of_specG (B := 79) (Q := fun g evm =>
      Halted true .empty (g - 79) state substate evm) (fun g hg => ?_) ?_ start within hrun
    · refine SpecG.consequence (specExact (gas := g) hfork hcaller hnumber hbound hsize ?_)
        (fun _ hh => hh) (fun evm hh => hh.2.1 hcond)
      have hne : ¬ message.data.size ≠ 32 := by omega
      simp only [hne, ↓reduceIte, hcond.2]; omega
    · intro g evm hh
      rw [hh.2.1]; simp
  · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
      (specExact hfork hcaller hnumber hbound hsize (by
        have hne : ¬ message.data.size ≠ 32 := by omega
        simp only [hne, ↓reduceIte, hcond.2]; omega)) start within
    rw [hrun] at hs
    cases hs
    exact hq.2.1 hcond
  · refine no_ok_of_specG (B := 106) (Q := fun g evm =>
      Halted true .empty (g - 106) state substate evm) (fun g hg => ?_) ?_ start within hrun
    · refine SpecG.consequence (specExact (gas := g) hfork hcaller hnumber hbound hsize ?_)
        (fun _ hh => hh) (fun evm hh => hh.2.2.1 hcond)
      have hne : ¬ message.data.size ≠ 32 := by omega
      have h2 : ¬ message.blockEnv.number ≤ (inputWord message.data).toNat := by omega
      simp only [hne, ↓reduceIte, h2, hcond.2.2]; omega
    · intro g evm hh
      rw [hh.2.1]; simp
  · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
      (specExact hfork hcaller hnumber hbound hsize (by
        have hne : ¬ message.data.size ≠ 32 := by omega
        have h2 : ¬ message.blockEnv.number ≤ (inputWord message.data).toNat := by omega
        simp only [hne, ↓reduceIte, h2, hcond.2.2]; omega)) start within
    rw [hrun] at hs
    cases hs
    exact hq.2.2.1 hcond
  · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
      (specExact hfork hcaller hnumber hbound hsize (by
        have hne : ¬ message.data.size ≠ 32 := by omega
        have h2 : ¬ message.blockEnv.number ≤ (inputWord message.data).toNat := by omega
        have h3 : ¬ (inputWord message.data).toNat + HISTORY_SERVE_WINDOW <
            message.blockEnv.number := by omega
        simp only [hne, ↓reduceIte, h2, h3]; omega)) start within
    rw [hrun] at hs
    cases hs
    exact hq.2.2.2 hcond

end Contribution

#print axioms Contribution.result
