import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots
import EthLib.Execution.Proofs.Evm.Logic.LessGas

namespace Contribution

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.BeaconRoots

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

/-- PUSH0, PUSH0 and REVERT, at byte 33, 57 or 74, revert with no output for exactly 4 gas. -/
private theorem revertExact {pc : Nat} {stack : List U256} (hfork : .shapella ≤ fork)
    (hpc : pc = 33 ∨ pc = 57 ∨ pc = 74) (hstack : stack.length ≤ 4) (hgas : 4 ≤ gas) :
    SpecG fork (At CODE message pc stack .empty gas state substate returnData)
      (Halted true .empty (gas - 4) state substate) := by
  rcases hpc with rfl | rfl | rfl <;>
  · refine SpecG.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
      (by evm_code [CODE, CODE_NUMBER]) (by omega)
      (by simp only [STACK_LIMIT, List.length_cons]; omega)) ?_
    refine SpecG.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
      (by evm_code [CODE, CODE_NUMBER]) (by omega)
      (by simp only [STACK_LIMIT, List.length_cons]; omega)) ?_
    refine SpecG.consequence (revertG (code := CODE) (gas := gas - 4) (start := 0)
      (size := 0) (rest := stack) (memory := .empty) (message := message)
      (state := state) (substate := substate) (returnData := returnData)
      (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER])
      (by evm_code [CODE, CODE_NUMBER])
      (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_
    intro evm h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [extendMemory_of_length_eq_zero] at h3 h4
    refine ⟨h1, h2, ?_, by dsimp only at h4; omega, h5, h6⟩
    rw [h3]
    rfl

/-- PUSH0, MSTORE, PUSH1 32, PUSH0 and RETURN, at byte 67, return the word for 13 gas. -/
private theorem returnExact {word : U256} (hfork : .shapella ≤ fork) (hgas : 13 ≤ gas) :
    SpecG fork (At CODE message 67 [word] .empty gas state substate returnData)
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
  refine SpecG.consequence (returnG (code := CODE) (pc := 72) (gas := gas - 13)
    (start := 0) (size := 32#256) (rest := []) (message := message) (state := state)
    (substate := substate) (returnData := returnData) (by evm_code [CODE, CODE_NUMBER])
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

/-- From byte 60, the code reads the root slot above `idx` and returns its word.

It pays 20 gas plus the SLOAD price: 100 warm, 2100 cold. -/
private theorem loadRootExact {idx : U256} (hfork : .shapella ≤ fork)
    (hpure : message.txEnv.pure = false)
    (hgas : 20 + (if decide (U256.toBeBytes (add 8191#256 idx) ∉
      substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100) ≤ gas) :
    SpecG fork (At CODE message 60 [idx] .empty gas state substate returnData)
      (Halted false
        (wordBytes (state.getStorage message.currentTarget
          (U256.toBeBytes (add 8191#256 idx))))
        (gas - (20 + (if decide (U256.toBeBytes (add 8191#256 idx) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100)))
        (state.recordStorageRead message.currentTarget
          (U256.toBeBytes (add 8191#256 idx)))
        { substate with
          accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes (add 8191#256 idx)))) }) := by
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  refine SpecG.seq (sloadG (code := CODE) (pc := 66) (gas := gas - 7)
    (key := add 8191#256 idx) (rest := [])
    (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) rfl (by omega) hpure) ?_
  refine SpecG.consequence (returnExact hfork (by omega)) (fun _ h => h) ?_
  intro evm h
  exact halted_gas (by omega) h

/-- The root slot keeps its cold or warm price after the timestamp slot is recorded. -/
private theorem rootPrice_insert (t : U256) :
    (if decide (U256.toBeBytes (rootSlot t) ∉
        (substate.accessedStorageKeys.insert message.currentTarget
          ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
            (U256.toBeBytes (timestampSlot t)))).getD message.currentTarget ∅)
      then 2100 else 100) =
    (if decide (U256.toBeBytes (rootSlot t) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅)
      then 2100 else 100) := by
  have hne : U256.toBeBytes (rootSlot t) ≠ U256.toBeBytes (timestampSlot t) :=
    fun e => timestampSlot_ne_rootSlot t (U256.toBeBytes_inj e).symm
  have hmem : U256.toBeBytes (rootSlot t) ∈
        (substate.accessedStorageKeys.insert message.currentTarget
          ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
            (U256.toBeBytes (timestampSlot t)))).getD message.currentTarget ∅ ↔
      U256.toBeBytes (rootSlot t) ∈
        substate.accessedStorageKeys.getD message.currentTarget ∅ := by
    have hcmp : compare (U256.toBeBytes (timestampSlot t))
          (U256.toBeBytes (rootSlot t)) ≠ Ordering.eq :=
        fun hc => hne.symm (Std.LawfulEqOrd.compare_eq_iff_eq.mp hc)
    simp only [Std.ExtTreeMap.getD_insert_self, Std.ExtTreeSet.mem_insert, hcmp, false_or]
  by_cases h : U256.toBeBytes (rootSlot t) ∈
      substate.accessedStorageKeys.getD message.currentTarget ∅
  · simp [h, hmem.mpr h]
  · have h2 : U256.toBeBytes (rootSlot t) ∉
        (substate.accessedStorageKeys.insert message.currentTarget
          ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
            (U256.toBeBytes (timestampSlot t)))).getD message.currentTarget ∅ :=
      fun hm => h (hmem.mp hm)
    rw [if_pos (decide_eq_true h2), if_pos (decide_eq_true h)]

/-- The exact gas of a beacon root read, by the class of its input.

The frame pays 46 gas to revert on an input that is not 32 bytes, 72 to revert
on a zero timestamp, 105 plus the first SLOAD price to revert on a timestamp
whose slot no longer holds it, and 120 plus both SLOAD prices to return the
root. Each SLOAD price is 100 warm and 2100 cold, by EIP-2929. -/
private theorem specExact (hfork : .shapella ≤ fork)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hsize : message.calldata.size < 2 ^ 256)
    (hpure : message.txEnv.pure = false)
    (hgas : (if message.calldata.size ≠ 32 then 46
      else if inputWord message.calldata = 0 then 72
      else if storageOf state message.currentTarget
          (timestampSlot (inputWord message.calldata)) ≠ inputWord message.calldata then
        105 + (if decide (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100)
      else 120 + (if decide (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100)
        + (if decide (U256.toBeBytes (rootSlot (inputWord message.calldata)) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100))
      ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      (message.calldata.size ≠ 32 →
        Halted true .empty (gas - 46) state substate evm) ∧
      (message.calldata.size = 32 ∧ inputWord message.calldata = 0 →
        Halted true .empty (gas - 72) state substate evm) ∧
      (message.calldata.size = 32 ∧ inputWord message.calldata ≠ 0 ∧
          storageOf state message.currentTarget
            (timestampSlot (inputWord message.calldata)) ≠ inputWord message.calldata →
        Halted true .empty
          (gas - (105 + (if decide
            (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100)))
          (state.recordStorageRead message.currentTarget
            (U256.toBeBytes (timestampSlot (inputWord message.calldata))))
          { substate with
            accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
              ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                (U256.toBeBytes (timestampSlot (inputWord message.calldata))))) } evm) ∧
      (message.calldata.size = 32 ∧ inputWord message.calldata ≠ 0 ∧
          storageOf state message.currentTarget
            (timestampSlot (inputWord message.calldata)) = inputWord message.calldata →
        Halted false
          (wordBytes (storageOf state message.currentTarget
            (rootSlot (inputWord message.calldata))))
          (gas - (120 + (if decide
              (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
                substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100)
            + (if decide (U256.toBeBytes (rootSlot (inputWord message.calldata)) ∉
                substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100)))
          ((state.recordStorageRead message.currentTarget
            (U256.toBeBytes (timestampSlot (inputWord message.calldata)))).recordStorageRead
            message.currentTarget (U256.toBeBytes (rootSlot (inputWord message.calldata))))
          { substate with
            accessedStorageKeys :=
              ((substate.accessedStorageKeys.insert message.currentTarget
                ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                  (U256.toBeBytes (timestampSlot (inputWord message.calldata))))).insert
                message.currentTarget
                (((substate.accessedStorageKeys.insert message.currentTarget
                  ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                    (U256.toBeBytes (timestampSlot (inputWord message.calldata))))).getD
                  message.currentTarget ∅).insert
                  (U256.toBeBytes (rootSlot (inputWord message.calldata))))) } evm) := by
  have hc := equal_SYSTEM_ADDRESS_of_ne hcaller
  have h46 : 46 ≤ gas := by
    by_cases h1 : message.calldata.size ≠ 32
    · simpa [h1] using hgas
    · by_cases h2 : inputWord message.calldata = 0
      · have := hgas; simp only [h1, ↓reduceIte, h2] at this; omega
      · by_cases h3 : storageOf state message.currentTarget
            (timestampSlot (inputWord message.calldata)) ≠ inputWord message.calldata
        · have := hgas; simp only [h1, ↓reduceIte, h2, h3] at this
          split at this <;> omega
        · have := hgas; simp only [h1, ↓reduceIte, h2, h3] at this
          split at this <;> split at this <;> omega
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  by_cases h : message.calldata.size = 32
  · have hs : equal (BitVec.ofNat 256 message.calldata.size) 32#256 ≠ 0 := by
      simp [equal, h]
    evm_stepG [CODE, CODE_NUMBER]
    have h72 : 72 ≤ gas := by
      have hne : ¬ message.calldata.size ≠ 32 := by omega
      by_cases h2 : inputWord message.calldata = 0
      · have := hgas; simp only [hne, ↓reduceIte, h2] at this; omega
      · by_cases h3 : storageOf state message.currentTarget
            (timestampSlot (inputWord message.calldata)) ≠ inputWord message.calldata
        · have := hgas; simp only [hne, ↓reduceIte, h2, h3] at this
          split at this <;> omega
        · have := hgas; simp only [hne, ↓reduceIte, h2, h3] at this
          split at this <;> split at this <;> omega
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    by_cases ht : inputWord message.calldata = 0
    · have hc0 : isZero (loadWord message.calldata 0 32) ≠ 0 := by
        simp [isZero, inputWord] at ht ⊢; simp [ht]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      refine SpecG.consequence (revertExact (gas := gas - 68) hfork (by decide)
        (by simp) (by omega)) (fun _ hh => hh) ?_
      intro evm hh
      refine ⟨fun hne => absurd h hne, fun _ => halted_gas (by omega) hh,
        fun hh3 => absurd hh3.2.1 (fun h => h ht), fun hh4 => absurd hh4.2.1 (fun h => h ht)⟩
    · have hc0 : isZero (loadWord message.calldata 0 32) = 0 := by
        simp only [isZero, inputWord] at ht ⊢
        rw [if_neg ht]
      have h205 : 205 ≤ gas := by
        have hne : ¬ message.calldata.size ≠ 32 := by omega
        by_cases h3 : storageOf state message.currentTarget
            (timestampSlot (inputWord message.calldata)) ≠ inputWord message.calldata
        · have := hgas; rw [if_neg hne, if_neg ht, if_pos h3] at this
          split at this <;> omega
        · have := hgas; rw [if_neg hne, if_neg ht, if_neg h3] at this
          split at this <;> split at this <;> omega
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      have hprice : 84 + (if decide
            (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100) ≤ gas := by
        have hne : ¬ message.calldata.size ≠ 32 := by omega
        by_cases h3 : storageOf state message.currentTarget
            (timestampSlot (inputWord message.calldata)) ≠ inputWord message.calldata
        · have := hgas; rw [if_neg hne, if_neg ht, if_pos h3] at this; omega
        · have := hgas; rw [if_neg hne, if_neg ht, if_neg h3] at this
          have hp2 : 100 ≤ (if decide
              (U256.toBeBytes (rootSlot (inputWord message.calldata)) ∉
                substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) := by split <;> omega
          omega
      refine SpecG.seq (sloadG (code := CODE) (pc := 52) (gas := gas - 84)
        (key := mod (loadWord message.calldata 0 32) 8191#256)
        (rest := [loadWord message.calldata 0 32,
          mod (loadWord message.calldata 0 32) 8191#256])
        (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER])
        (by evm_code [CODE, CODE_NUMBER]) rfl (by
          rw [mod_eq_timestampSlot]
          simp only [inputWord] at hprice
          by_cases hp : U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32)) ∉
                substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
            simp [hp] at hprice ⊢ <;> omega) hpure) ?_
      rw [mod_eq_timestampSlot]
      have h90 : 105 + (if decide
            (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100) ≤ gas := by
        have hne : ¬ message.calldata.size ≠ 32 := by omega
        by_cases h3 : storageOf state message.currentTarget
            (timestampSlot (inputWord message.calldata)) ≠ inputWord message.calldata
        · have := hgas; rw [if_neg hne, if_neg ht, if_pos h3] at this; omega
        · have := hgas; rw [if_neg hne, if_neg ht, if_neg h3] at this
          have hp2 : 100 ≤ (if decide
              (U256.toBeBytes (rootSlot (inputWord message.calldata)) ∉
                substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) := by split <;> omega
          omega
      have hstep : 3 ≤ gas - 84 - (if decide
            (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100) := by
        by_cases hp : U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
          simp [hp] at h90 ⊢ <;> omega
      obtain ⟨G, hG, hG6⟩ : ∃ G, gas - 84 - (if decide
            (U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100) = G ∧ 21 ≤ G :=
        ⟨_, rfl, by
          simp only [inputWord] at h90
          by_cases hp : U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
            simp [hp] at h90 ⊢ <;> omega⟩
      rw [hG]
      evm_stepG [CODE, CODE_NUMBER]
      evm_stepG [CODE, CODE_NUMBER]
      by_cases hm : storageOf state message.currentTarget
          (timestampSlot (inputWord message.calldata)) = inputWord message.calldata
      · have hc : equal (state.getStorage message.currentTarget
            (U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32))))
            (loadWord message.calldata 0 32) ≠ 0 := by
          simp [equal, storageOf, inputWord] at hm ⊢; simp [hm]
        evm_stepG [CODE, CODE_NUMBER]
        have hsucc : 120 + (if decide
              (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
                substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100)
            + (if decide (U256.toBeBytes (rootSlot (inputWord message.calldata)) ∉
                substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) ≤ gas := by
          have hne : ¬ message.calldata.size ≠ 32 := by omega
          have h3 : ¬ storageOf state message.currentTarget
              (timestampSlot (inputWord message.calldata)) ≠
              inputWord message.calldata := fun hne => hne hm
          have := hgas; simp only [hne, ↓reduceIte, ht, h3] at this; exact this
        refine SpecG.consequence (loadRootExact (gas := G - 16)
            (idx := timestampSlot (loadWord message.calldata 0 32))
            (state := state.recordStorageRead message.currentTarget
              (U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32))))
            (substate := { substate with
              accessedStorageKeys := (substate.accessedStorageKeys.insert
                message.currentTarget
                ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                  (U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32))))) })
            hfork hpure (by
              rw [add_timestampSlot, rootPrice_insert]
              simp only [inputWord] at hsucc hG ⊢
              by_cases hc1 : U256.toBeBytes
                  (timestampSlot (loadWord message.calldata 0 32)) ∈
                  substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
                by_cases hc2 : U256.toBeBytes
                    (rootSlot (loadWord message.calldata 0 32)) ∈
                    substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
                  simp only [hc1, hc2, ↓reduceIte] at hsucc hG ⊢ <;> omega)) (fun _ hh => hh) ?_
        intro evm hh
        rw [add_timestampSlot] at hh
        refine ⟨fun hne => absurd h hne, fun hh2 => absurd hh2.2 ht,
          fun hh3 => absurd hm hh3.2.2, fun _ => ?_⟩
        refine halted_gas ?_ hh
        rw [rootPrice_insert]
        simp only [inputWord] at hsucc hG ⊢
        by_cases hc1 : U256.toBeBytes
            (timestampSlot (loadWord message.calldata 0 32)) ∈
            substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
          by_cases hc2 : U256.toBeBytes
              (rootSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
            simp only [hc1, hc2, ↓reduceIte] at hsucc hG ⊢ <;> omega
      · have hc : equal (state.getStorage message.currentTarget
            (U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32))))
            (loadWord message.calldata 0 32) = 0 := by
          simp [equal, storageOf, inputWord] at hm ⊢; simp [hm]
        evm_stepG [CODE, CODE_NUMBER]
        refine SpecG.consequence (revertExact (pc := 57)
            (stack := [timestampSlot (loadWord message.calldata 0 32)])
            (gas := G - 16)
            (state := state.recordStorageRead message.currentTarget
              (U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32))))
            (substate := { substate with
              accessedStorageKeys := (substate.accessedStorageKeys.insert
                message.currentTarget
                ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                  (U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32))))) })
            hfork (by decide) (by show 1 ≤ 4; omega) (Nat.le_sub_of_add_le (by omega)))
          (fun _ hh => hh) ?_
        intro evm hh
        refine ⟨fun hne => absurd h hne, fun hh2 => absurd hh2.2 ht,
          fun _ => halted_gas (by
            have hprice : (if decide (U256.toBeBytes
                  (timestampSlot (inputWord message.calldata)) ∉
                  substate.accessedStorageKeys.getD message.currentTarget ∅)
                  then 2100 else 100) =
                (if decide (U256.toBeBytes
                  (timestampSlot (loadWord message.calldata 0 32)) ∉
                  substate.accessedStorageKeys.getD message.currentTarget ∅)
                  then 2100 else 100) := rfl
            rw [hprice]
            have hP : (if decide (U256.toBeBytes
                  (timestampSlot (loadWord message.calldata 0 32)) ∉
                  substate.accessedStorageKeys.getD message.currentTarget ∅)
                  then 2100 else 100) = 100 ∨
                (if decide (U256.toBeBytes
                  (timestampSlot (loadWord message.calldata 0 32)) ∉
                  substate.accessedStorageKeys.getD message.currentTarget ∅)
                  then 2100 else 100) = 2100 := by
              by_cases hp : U256.toBeBytes
                  (timestampSlot (loadWord message.calldata 0 32)) ∈
                  substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
                simp [hp]
            rcases hP with hP | hP <;> rw [hP] at hG ⊢ <;> omega) hh,
          fun hh4 => absurd hh4.2.2 hm⟩
  · have hs : equal (BitVec.ofNat 256 message.calldata.size) 32#256 = 0 := by
      rw [equal, ite_eq_right_iff]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize] at this
      exact absurd this h
    evm_stepG [CODE, CODE_NUMBER]
    refine SpecG.consequence (revertExact (gas := gas - 42) hfork (by decide)
      (by simp) (by omega)) (fun _ hh => hh) ?_
    intro evm hh
    refine ⟨fun _ => halted_gas (by omega) hh, fun hh2 => absurd hh2.1 h,
      fun hh3 => absurd hh3.1 h, fun hh4 => absurd hh4.1 h⟩

/-- The exact minimum-gas frontier of an EIP-4788 beacon root read.

From Shapella up to Glamsterdam, a non-pure call from an address other than
the system address to the beacon roots code pays exactly 46 gas to revert on
an input that is not 32 bytes, 72 to revert on a zero timestamp, and 105 plus
the first SLOAD price (205 warm, 2205 cold) to revert on a timestamp whose
slot no longer holds it; in each revert class every run ends with an error,
and at or above the class price the run reverts with no output and exactly
the class price spent. A timestamp whose slot still holds it returns the
stored root for exactly 120 gas plus both SLOAD prices (320 warm and warm,
2320 mixed, 4320 cold and cold), and no run with less gas than that price
ends without an error. -/
theorem result {fork : Fork} {message : Message fork} {gas : Nat}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {returnData : ByteArray} {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {evm stopped : Evm fork Nat}
    (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hsize : message.calldata.size < 2 ^ 256)
    (hpure : message.txEnv.pure = false)
    (start : At CODE message 0 [] .empty gas state substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped) :
    let t := inputWord message.calldata
    let v := storageOf state message.currentTarget (timestampSlot t)
    let r := storageOf state message.currentTarget (rootSlot t)
    let sz := message.calldata.size
    (sz ≠ 32 → stopped.error ≠ none ∧
      (46 ≤ gas → ∃ st ss, Halted true .empty (gas - 46) st ss stopped)) ∧
    (sz = 32 ∧ t = 0 →
      stopped.error ≠ none ∧
      (72 ≤ gas → ∃ st ss, Halted true .empty (gas - 72) st ss stopped)) ∧
    (sz = 32 ∧ t ≠ 0 ∧ v ≠ t →
      stopped.error ≠ none ∧ ∃ p, (p = 205 ∨ p = 2205) ∧
        (p ≤ gas → ∃ st ss, Halted true .empty (gas - p) st ss stopped)) ∧
    (sz = 32 ∧ t ≠ 0 ∧ v = t →
      ∃ p, (p = 320 ∨ p = 2320 ∨ p = 4320) ∧
        (p ≤ gas → ∃ st ss, Halted false (wordBytes r) (gas - p) st ss stopped) ∧
        (gas < p → stopped.error ≠ none)) := by
  dsimp only
  have frontier : ∀ (hcond : message.calldata.size = 32 ∧
        inputWord message.calldata ≠ 0 ∧
        storageOf state message.currentTarget
          (timestampSlot (inputWord message.calldata)) = inputWord message.calldata),
      stopped.error = none →
      120 + (if decide (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)
          then 2100 else 100)
        + (if decide (U256.toBeBytes (rootSlot (inputWord message.calldata)) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅)
          then 2100 else 100) ≤ gas := by
    intro hcond hok
    obtain ⟨hcost, -⟩ := halted_of_specG (B := 4320)
      (cost := 120 + (if decide (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100)
        + (if decide (U256.toBeBytes (rootSlot (inputWord message.calldata)) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100))
      (out := wordBytes (storageOf state message.currentTarget
        (rootSlot (inputWord message.calldata))))
      (state' := (state.recordStorageRead message.currentTarget
        (U256.toBeBytes (timestampSlot (inputWord message.calldata)))).recordStorageRead
        message.currentTarget (U256.toBeBytes (rootSlot (inputWord message.calldata))))
      (substate' := { substate with
        accessedStorageKeys :=
          ((substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes (timestampSlot (inputWord message.calldata))))).insert
            message.currentTarget
            (((substate.accessedStorageKeys.insert message.currentTarget
              ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
                (U256.toBeBytes (timestampSlot (inputWord message.calldata))))).getD
              message.currentTarget ∅).insert
              (U256.toBeBytes (rootSlot (inputWord message.calldata))))) })
      (fun g hgB hgcost => by
        refine SpecG.consequence (specExact (gas := g) hfork hcaller hsize hpure ?_)
          (fun _ hh => hh) (fun evm hh => hh.2.2.2 hcond)
        have hne : ¬ message.calldata.size ≠ 32 := by have h1 := hcond.1; omega
        have h3 : ¬ storageOf state message.currentTarget
            (timestampSlot (inputWord message.calldata)) ≠
            inputWord message.calldata := fun h => h hcond.2.2
        rw [if_neg hne, if_neg hcond.2.1, if_neg h3]; exact hgcost)
      start within hrun hok
    exact hcost
  refine ⟨fun hcond => ⟨?_, fun hge => ?_⟩, fun hcond => ⟨?_, fun hge => ?_⟩,
    fun hcond => ⟨?_, ?_⟩, fun hcond => ?_⟩
  · refine no_ok_of_specG (B := 46) (Q := fun g evm =>
      Halted true .empty (g - 46) state substate evm) (fun g hg => ?_) ?_ start within hrun
    · refine SpecG.consequence (specExact (gas := g) hfork hcaller hsize hpure ?_)
        (fun _ hh => hh) (fun evm hh => hh.1 hcond)
      rw [if_pos hcond]; omega
    · intro g evm hh
      rw [hh.2.1]; simp
  · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
      (specExact hfork hcaller hsize hpure (by rw [if_pos hcond]; omega)) start within
    rw [hrun] at hs
    cases hs
    exact ⟨_, _, hq.1 hcond⟩
  · refine no_ok_of_specG (B := 72) (Q := fun g evm =>
      Halted true .empty (g - 72) state substate evm) (fun g hg => ?_) ?_ start within hrun
    · refine SpecG.consequence (specExact (gas := g) hfork hcaller hsize hpure ?_)
        (fun _ hh => hh) (fun evm hh => hh.2.1 hcond)
      have hne : ¬ message.calldata.size ≠ 32 := by have h1 := hcond.1; omega
      rw [if_neg hne, if_pos hcond.2]; omega
    · intro g evm hh
      rw [hh.2.1]; simp
  · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
      (specExact hfork hcaller hsize hpure (by
        have hne : ¬ message.calldata.size ≠ 32 := by have h1 := hcond.1; omega
        rw [if_neg hne, if_pos hcond.2]; omega)) start within
    rw [hrun] at hs
    cases hs
    exact ⟨_, _, hq.2.1 hcond⟩
  · refine no_ok_of_specG (B := 2205) (Q := fun g evm =>
      Halted true .empty
        (g - (105 + (if decide (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100)))
        (state.recordStorageRead message.currentTarget
          (U256.toBeBytes (timestampSlot (inputWord message.calldata))))
        { substate with
          accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes (timestampSlot (inputWord message.calldata))))) } evm)
      (fun g hg => ?_) ?_ start within hrun
    · refine SpecG.consequence (specExact (gas := g) hfork hcaller hsize hpure ?_)
        (fun _ hh => hh) (fun evm hh => hh.2.2.1 hcond)
      have hne : ¬ message.calldata.size ≠ 32 := by have h1 := hcond.1; omega
      have hprice : 105 + (if decide
            (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100) ≤ g := by
        by_cases hc1 : U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∈
            substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
          simp [hc1] <;> omega
      rw [if_neg hne, if_neg hcond.2.1, if_pos hcond.2.2]; exact hprice
    · intro g evm hh
      rw [hh.2.1]; simp
  · refine ⟨105 + (if decide
        (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)
        then 2100 else 100), ?_, fun hge => ?_⟩
    · by_cases hc1 : U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∈
          substate.accessedStorageKeys.getD message.currentTarget ∅ <;> simp [hc1]
    · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
        (specExact hfork hcaller hsize hpure (by
          have hne : ¬ message.calldata.size ≠ 32 := by have h1 := hcond.1; omega
          rw [if_neg hne, if_neg hcond.2.1, if_pos hcond.2.2]; exact hge)) start within
      rw [hrun] at hs
      cases hs
      exact ⟨_, _, hq.2.2.1 hcond⟩
  · refine ⟨120 + (if decide
        (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)
        then 2100 else 100)
      + (if decide (U256.toBeBytes (rootSlot (inputWord message.calldata)) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)
        then 2100 else 100), ?_, fun hge => ?_, fun hlt hok => ?_⟩
    · by_cases hc1 : U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∈
          substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
        by_cases hc2 : U256.toBeBytes (rootSlot (inputWord message.calldata)) ∈
          substate.accessedStorageKeys.getD message.currentTarget ∅ <;> simp [hc1, hc2]
    · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
        (specExact hfork hcaller hsize hpure (by
          have hne : ¬ message.calldata.size ≠ 32 := by have h1 := hcond.1; omega
          have h3 : ¬ storageOf state message.currentTarget
              (timestampSlot (inputWord message.calldata)) ≠
              inputWord message.calldata := fun h => h hcond.2.2
          rw [if_neg hne, if_neg hcond.2.1, if_neg h3]; exact hge)) start within
      rw [hrun] at hs
      cases hs
      exact ⟨_, _, hq.2.2.2 hcond⟩
    · have hcost := frontier hcond hok
      omega

end Contribution

#print axioms Contribution.result

open Lean in
partial def canonSize : Expr -> Nat
  | .app f a => 7 + canonSize f + canonSize a
  | .lam _ t b _ => 10 + canonSize t + canonSize b
  | .forallE _ t b _ => 10 + canonSize t + canonSize b
  | .letE _ t v b _ => 8 + canonSize t + canonSize v + canonSize b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort _ => 8
  | .lit (.natVal n) => (toString n).length
  | .lit (.strVal s) => s.length + 2
  | .proj n i e => 8 + n.toString.length + (toString i).length + canonSize e
  | .mdata _ e => canonSize e
  | _ => 4
open Lean Elab Command in
elab "#canon_size" n:ident : command => do
  let env <- getEnv
  match env.find? n.getId with
  | some info =>
      logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
      let rec go : Expr -> Nat -> Lean.Elab.Command.CommandElabM Unit
        | .forallE _ ty b _, n => do logInfo m!"CANON_PART forall{n} {canonSize ty}"; go b (n+1)
        | .letE _ ty v b _, n => do logInfo m!"CANON_PART let{n} ty={canonSize ty} val={canonSize v}"; go b (n+1)
        | e, n => logInfo m!"CANON_PART body{n} {canonSize e}"
      go info.type 0
  | none => logError m!"not found {n.getId}"
#canon_size Contribution.result
