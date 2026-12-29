import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots
import EthLib.Execution.Proofs.Evm.Logic.LessGas

namespace Contribution
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.BeaconRoots
variable {fork : Fork} {message : Message fork} {gas : Nat}
  {state : EthLib.Execution.State.TransactionState} {substate : Substate}
  {returnData : ByteArray}
private theorem halted_gas {reverted : Bool} {output : ByteArray} {g g' : Nat}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate} {evm : Evm fork Nat}
    (h : g = g') (hh : Halted reverted output g st ss evm) :
    Halted reverted output g' st ss evm := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
  exact ⟨h1, h2, h3, h ▸ h4, h5, h6⟩
private theorem revertExact {pc : Nat} {stack : List U256} (hfork : .shapella ≤ fork)
    (hpc : pc = 33 ∨ pc = 57 ∨ pc = 74) (hstack : stack.length ≤ 4) (hgas : 4 ≤ gas) :
    SpecG fork (At CODE message pc stack .empty gas state substate returnData)
      (Halted true .empty (gas - 4) state substate) := by
  rcases hpc with rfl | rfl | rfl <;>
  · refine SpecG.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
      (by evm_code [CODE, CODE_NUMBER]) (by omega)
      (by show stack.length < 1024; omega)) ?_
    refine SpecG.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
      (by evm_code [CODE, CODE_NUMBER]) (by omega)
      (by show stack.length + 1 < 1024; omega)) ?_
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
    (by evm_code [CODE, CODE_NUMBER]) rfl (by by_cases hm : U256.toBeBytes (add 8191#256 idx) ∈ substate.accessedStorageKeys.getD message.currentTarget ∅ <;> simp [AccessKind.of, hm] at hgas ⊢ <;> omega) hpure) ?_
  refine SpecG.consequence (returnExact hfork (by by_cases hm : U256.toBeBytes (add 8191#256 idx) ∈ substate.accessedStorageKeys.getD message.currentTarget ∅ <;> simp [AccessKind.of, hm] at hgas ⊢ <;> omega)) (fun _ h => h) ?_
  intro evm h
  exact halted_gas (by by_cases hm : U256.toBeBytes (add 8191#256 idx) ∈ substate.accessedStorageKeys.getD message.currentTarget ∅ <;> simp [AccessKind.of, hm] at hgas ⊢ <;> omega) h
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
  · simp [h]
  · have h2 : U256.toBeBytes (rootSlot t) ∉
        (substate.accessedStorageKeys.insert message.currentTarget
          ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
            (U256.toBeBytes (timestampSlot t)))).getD message.currentTarget ∅ :=
      fun hm => h (hmem.mp hm)
    rw [ite_eq_left (decide_eq_true h2), ite_eq_left (decide_eq_true h)]
private theorem specExact (hfork : .shapella ≤ fork)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hsize : message.calldata.size < 2 ^ 256)
    (hpure : message.txEnv.pure = false)
    (hgas : (if message.calldata.size ≠ 32 then 46
      else if inputWord message.calldata = 0 then 72
      else if storageOf state message.currentTarget
          (timestampSlot (inputWord message.calldata)) ≠ inputWord message.calldata then
        104 + (if decide (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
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
          (gas - (104 + (if decide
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
        · have := hgas; simp only [h1, ↓reduceIte, h2] at this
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
        · have := hgas; simp only [hne, ↓reduceIte, h2] at this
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
        rw [ite_eq_right ht]
      have h205 : 204 ≤ gas := by
        have hne : ¬ message.calldata.size ≠ 32 := by omega
        by_cases h3 : storageOf state message.currentTarget
            (timestampSlot (inputWord message.calldata)) ≠ inputWord message.calldata
        · have := hgas; rw [ite_eq_right hne, ite_eq_right ht, ite_eq_left h3] at this
          split at this <;> omega
        · have := hgas; rw [ite_eq_right hne, ite_eq_right ht, ite_eq_right h3] at this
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
        · have := hgas; rw [ite_eq_right hne, ite_eq_right ht, ite_eq_left h3] at this; omega
        · have := hgas; rw [ite_eq_right hne, ite_eq_right ht, ite_eq_right h3] at this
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
            simp [AccessKind.of, hp] at hprice ⊢ <;> omega) hpure) ?_
      rw [mod_eq_timestampSlot]
      have h90 : 104 + (if decide
            (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100) ≤ gas := by
        have hne : ¬ message.calldata.size ≠ 32 := by omega
        by_cases h3 : storageOf state message.currentTarget
            (timestampSlot (inputWord message.calldata)) ≠ inputWord message.calldata
        · have := hgas; rw [ite_eq_right hne, ite_eq_right ht, ite_eq_left h3] at this; omega
        · have := hgas; rw [ite_eq_right hne, ite_eq_right ht, ite_eq_right h3] at this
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
      obtain ⟨G, hG, hG6⟩ : ∃ G, gas - 84 - (if AccessKind.of
            (U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32)))
            (substate.accessedStorageKeys.getD message.currentTarget ∅) = .cold
            then 2100 else 100) = G ∧ 20 ≤ G :=
        ⟨_, rfl, by
          simp only [inputWord] at h90
          by_cases hp : U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
            simp [AccessKind.of, hp] at h90 ⊢ <;> omega⟩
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
                  simp [AccessKind.of, hc1, hc2] at hsucc hG ⊢ <;> omega)) (fun _ hh => hh) ?_
        intro evm hh
        rw [add_timestampSlot] at hh
        refine ⟨fun hne => absurd h hne, fun hh2 => absurd hh2.2 ht,
          fun hh3 => absurd hm hh3.2.2, fun _ => ?_⟩
        refine halted_gas ?_ hh
        rw [rootPrice_insert]
        simp only [inputWord] at hsucc hG ⊢
        have ets : (if AccessKind.of
              (U256.toBeBytes (timestampSlot (loadWord message.calldata 0 32)))
              (substate.accessedStorageKeys.getD message.currentTarget ∅) = .cold
              then 2100 else 100) =
            (if decide (¬ U256.toBeBytes
              (timestampSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) := by
          by_cases h : U256.toBeBytes
              (timestampSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
            simp [AccessKind.of, h]
        rw [ets] at hG
        have hts100 : (if decide (¬ U256.toBeBytes
              (timestampSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) = 100 ∨ (if decide (¬ U256.toBeBytes
              (timestampSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) = 2100 := by split <;> omega
        have hts100x : 100 ≤ (if decide (¬ U256.toBeBytes
              (timestampSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) := by split <;> omega
        have hroot100 : (if decide (¬ U256.toBeBytes
              (rootSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) = 100 ∨ (if decide (¬ U256.toBeBytes
              (rootSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) = 2100 := by split <;> omega
        have hroot100x : 100 ≤ (if decide (¬ U256.toBeBytes
              (rootSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) := by split <;> omega
        have hsucc2 : 120 + (if decide (¬ U256.toBeBytes
              (timestampSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) + (if decide (¬ U256.toBeBytes
              (rootSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) ≤ gas := hsucc
        rw [← hG]
        show (gas - (84 + ((if decide (¬ U256.toBeBytes
              (timestampSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) + 16)) - (20 + (if decide (¬ U256.toBeBytes
              (rootSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100))) = gas - (120 + (if decide (¬ U256.toBeBytes
              (timestampSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100) + (if decide (¬ U256.toBeBytes
              (rootSlot (loadWord message.calldata 0 32)) ∈
              substate.accessedStorageKeys.getD message.currentTarget ∅)
              then 2100 else 100))
        omega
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
            by_cases hc1 : U256.toBeBytes
                (timestampSlot (loadWord message.calldata 0 32)) ∈
                substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
              simp [AccessKind.of, inputWord, hc1] at hG ⊢ <;> omega) hh,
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
theorem result {fork : Fork} {message : Message fork} {gas : Nat}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {returnData : ByteArray} {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {evm stopped : Evm fork Nat}
    (hfork : .shapella ≤ fork) (_hglam : fork < .glamsterdam)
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
      stopped.error ≠ none ∧ ∃ p, (p = 204 ∨ p = 2204) ∧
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
        rw [ite_eq_right hne, ite_eq_right hcond.2.1, ite_eq_right h3]; exact hgcost)
      start within hrun hok
    exact hcost
  refine ⟨fun hcond => ⟨?_, fun hge => ?_⟩, fun hcond => ⟨?_, fun hge => ?_⟩,
    fun hcond => ⟨?_, ?_⟩, fun hcond => ?_⟩
  · refine no_ok_of_specG (B := 46) (Q := fun g evm =>
      Halted true .empty (g - 46) state substate evm) (fun g hg => ?_) ?_ start within hrun
    · refine SpecG.consequence (specExact (gas := g) hfork hcaller hsize hpure ?_)
        (fun _ hh => hh) (fun evm hh => hh.1 hcond)
      rw [ite_eq_left hcond]; omega
    · intro g evm hh
      rw [hh.2.1]; simp
  · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
      (specExact hfork hcaller hsize hpure (by rw [ite_eq_left hcond]; omega)) start within
    rw [hrun] at hs
    cases hs
    exact ⟨_, _, hq.1 hcond⟩
  · refine no_ok_of_specG (B := 72) (Q := fun g evm =>
      Halted true .empty (g - 72) state substate evm) (fun g hg => ?_) ?_ start within hrun
    · refine SpecG.consequence (specExact (gas := g) hfork hcaller hsize hpure ?_)
        (fun _ hh => hh) (fun evm hh => hh.2.1 hcond)
      have hne : ¬ message.calldata.size ≠ 32 := by have h1 := hcond.1; omega
      rw [ite_eq_right hne, ite_eq_left hcond.2]; omega
    · intro g evm hh
      rw [hh.2.1]; simp
  · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
      (specExact hfork hcaller hsize hpure (by
        have hne : ¬ message.calldata.size ≠ 32 := by have h1 := hcond.1; omega
        rw [ite_eq_right hne, ite_eq_left hcond.2]; omega)) start within
    rw [hrun] at hs
    cases hs
    exact ⟨_, _, hq.2.1 hcond⟩
  · refine no_ok_of_specG (B := 2204) (Q := fun g evm =>
      Halted true .empty
        (g - (104 + (if decide (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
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
      have hprice : 104 + (if decide
            (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅)
            then 2100 else 100) ≤ g := by
        by_cases hc1 : U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∈
            substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
          simp [hc1] <;> omega
      rw [ite_eq_right hne, ite_eq_right hcond.2.1, ite_eq_left hcond.2.2]; exact hprice
    · intro g evm hh
      rw [hh.2.1]; simp
  · refine ⟨104 + (if decide
        (U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)
        then 2100 else 100), ?_, fun hge => ?_⟩
    · by_cases hc1 : U256.toBeBytes (timestampSlot (inputWord message.calldata)) ∈
          substate.accessedStorageKeys.getD message.currentTarget ∅ <;> simp [hc1]
    · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
        (specExact hfork hcaller hsize hpure (by
          have hne : ¬ message.calldata.size ≠ 32 := by have h1 := hcond.1; omega
          rw [ite_eq_right hne, ite_eq_right hcond.2.1, ite_eq_left hcond.2.2]; exact hge)) start within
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
          rw [ite_eq_right hne, ite_eq_right hcond.2.1, ite_eq_right h3]; exact hge)) start within
      rw [hrun] at hs
      cases hs
      exact ⟨_, _, hq.2.2.2 hcond⟩
    · have hcost := frontier hcond hok
      omega
end Contribution

#print axioms Contribution.result

namespace MeasureAux
open Lean
def renderLevel : Level → String
  | .zero => "0"
  | .succ l => "(succ " ++ renderLevel l ++ ")"
  | .max a b => "(max " ++ renderLevel a ++ " " ++ renderLevel b ++ ")"
  | .imax a b => "(imax " ++ renderLevel a ++ " " ++ renderLevel b ++ ")"
  | .param _ => "u0"
  | .mvar _ => "u0"
def biStr : BinderInfo → String
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"
def render : Expr → String
  | .bvar i => "#" ++ toString i
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort l => "(Sort " ++ renderLevel l ++ ")"
  | .const n ls => n.toString ++ (if ls.isEmpty then "" else ".{" ++ String.intercalate "," (ls.map renderLevel) ++ "}")
  | .app f a => "(app " ++ render f ++ " " ++ render a ++ ")"
  | .lam _ t b bi => "(lambda " ++ render t ++ " " ++ render b ++ " " ++ biStr bi ++ ")"
  | .forallE _ t b bi => "(forall " ++ render t ++ " " ++ render b ++ " " ++ biStr bi ++ ")"
  | .letE _ t v b _ => "(let " ++ render t ++ " " ++ render v ++ " " ++ render b ++ " default)"
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => toString (repr s)
  | .mdata _ e => render e
  | .proj n i e => "(proj " ++ n.toString ++ " " ++ toString i ++ " " ++ render e ++ ")"
def consts : Expr → List Name
  | .const n _ => [n]
  | .app f a => consts f ++ consts a
  | .lam _ t b _ => consts t ++ consts b
  | .forallE _ t b _ => consts t ++ consts b
  | .letE _ t v b _ => consts t ++ consts v ++ consts b
  | .mdata _ e => consts e
  | .proj n _ e => n :: consts e
  | _ => []
end MeasureAux

open Lean Elab Command MeasureAux in
elab "#measure" : command => do
  let env ← getEnv
  let isLocal (n : Name) : Bool := (n.toString.splitOn "Contribution").length > 1
  let some info := env.find? `Contribution.result | throwError "no result"
  let thmStr := "theorem : " ++ render info.type
  let mut total := thmStr.length
  let mut seen : List Name := []
  let mut queue : List Name := (consts info.type).filter isLocal
  let mut report := "MEASURE theorem=" ++ toString thmStr.length ++ "\n"
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if !seen.contains n then
      seen := n :: seen
      match env.find? n with
      | none => report := report ++ "MEASURE missing " ++ n.toString ++ "\n"
      | some ci =>
        let mut s := "\n" ++ n.toString ++ " : " ++ render ci.type
        let mut refs := consts ci.type
        match ci with
        | .defnInfo d => s := s ++ " := " ++ render d.value; refs := refs ++ consts d.value
        | .inductInfo d =>
          for c in d.ctors do queue := c :: queue
          queue := (n ++ `rec) :: queue
        | .recInfo d =>
          for r in d.rules do
            s := s ++ "\nrule " ++ r.ctor.toString ++ " := " ++ render r.rhs
            refs := refs ++ consts r.rhs
        | _ => pure ()
        total := total + s.length
        report := report ++ "MEASURE def " ++ n.toString ++ "=" ++ toString s.length ++ "\n"
        for r in refs do
          if isLocal r && !seen.contains r then queue := r :: queue
  report := report ++ "MEASURE total=" ++ toString total ++ " limit=32768"
  logInfo report

#measure
