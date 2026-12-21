import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots
import EthLib.Execution.Proofs.Evm.Logic.LessGas
import EthLib.Execution.Proofs.Evm.Instructions.Storage

namespace Contribution
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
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
/-- From Shapella to Glamsterdam, one SSTORE price is one of six values:
the read price, the reset price or the set price, each warm or cold. -/
private theorem cost_mem (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    (original current new : U256) (cold : Bool) :
    sstoreTotalCost fork original current new cold = 100 ∨
    sstoreTotalCost fork original current new cold = 2200 ∨
    sstoreTotalCost fork original current new cold = 2900 ∨
    sstoreTotalCost fork original current new cold = 5000 ∨
    sstoreTotalCost fork original current new cold = 20000 ∨
    sstoreTotalCost fork original current new cold = 22100 := by
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  have hist : Fork.istanbul ≤ fork := Nat.le_trans (by decide) hfork
  have hnglam : ¬ fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
  rw [sstoreTotalCost_of_lt hglam, sstoreCost_eq]
  simp only [hnglam, hist, ↓reduceIte]
  unfold sstoreResetCost sstoreReadCost
  simp only [gasSchedule, hberlin, hnglam, ↓reduceIte, COLD_STORAGE_ACCESS,
    STORAGE_SET, COLD_STORAGE_WRITE, WARM_ACCESS]
  cases cold <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    split <;> (try split) <;> decide
/-- Recording the timestamp slot does not change whether the root slot is cold. -/
private theorem rootCold_insert (t : U256) :
    decide (U256.toBeBytes (rootSlot t) ∉
        (substate.accessedStorageKeys.insert message.currentTarget
          ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
            (U256.toBeBytes (timestampSlot t)))).getD message.currentTarget ∅) =
    decide (U256.toBeBytes (rootSlot t) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅) := by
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
  rw [decide_eq_decide]
  exact not_congr hmem

/-- From byte 87, the code writes the input word 8191 slots above `idx`, then stops.
It spends exactly 14 gas plus the price of the write. -/
private theorem setTailExact (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    {idx : U256} {c2 : Nat}
    (hc2 : c2 = sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget
        (U256.toBeBytes (add 8191#256 idx)))
      (state.getStorage message.currentTarget
        (U256.toBeBytes (add 8191#256 idx)))
      (inputWord message.calldata)
      (decide (U256.toBeBytes (add 8191#256 idx) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅)))
    (hgas : max (14 + c2) 2315 ≤ gas) :
    SpecG fork (At CODE message 87 [idx] .empty gas state substate returnData) fun evm =>
      ∃ st ss, Halted false .empty (gas - (14 + c2)) st ss evm ∧
        st.getStorage message.currentTarget (U256.toBeBytes (add 8191#256 idx)) =
          inputWord message.calldata ∧
        (∀ other slot, other ≠ message.currentTarget ∨
            slot ≠ U256.toBeBytes (add 8191#256 idx) →
          st.getStorage other slot = state.getStorage other slot) ∧
        (∀ other, st.getAccountOptional other = state.getAccountOptional other) ∧
        ∀ codeHash, st.getCode codeHash = state.getCode codeHash := by
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  have hc2ge : 100 ≤ c2 := by
    have hmem : c2 = 100 ∨ c2 = 2200 ∨ c2 = 2900 ∨ c2 = 5000 ∨
        c2 = 20000 ∨ c2 = 22100 := by
      rw [hc2]
      exact cost_mem hfork hglam _ _ _ _
    rcases hmem with h | h | h | h | h | h <;> omega
  obtain ⟨s2, hs2, ho2, -, ha2, hcode2, -, h2⟩ := sstore_of_accountG (code := CODE)
    (pc := 95) (gas := gas - 14) (rest := []) (key := add 8191#256 idx)
    (new := loadWord message.calldata 0 32)
    hberlin (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER]) hstatic
    (Or.inl hglam) rfl
    (by simp only [CALL_STIPEND]; omega)
    (by
      have hword : loadWord message.calldata 0 32 = inputWord message.calldata := rfl
      rw [hword, ← hc2]
      omega) hacc
  refine SpecG.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by omega) (by simp [STACK_LIMIT])) ?_
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  refine SpecG.consequence (SpecG.seq h2 (stopG (code := CODE) (pc := 96)
    (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])))
    (fun _ h => h) ?_
  intro evm hh
  exact ⟨s2, _, halted_gas (by
    have hword : loadWord message.calldata 0 32 = inputWord message.calldata := rfl
    rw [hword, ← hc2]
    omega) hh, hs2, ho2, ha2, hcode2⟩
/-- From byte 87 with at most 2314 gas, the second write is stuck at the stipend gate. -/
private theorem stuckTail (hfork : .shapella ≤ fork)
    (hge : 114 ≤ gas) (hlt : gas < 2315) {idx : U256} :
    HoareG fork (At CODE message 87 [idx] .empty gas state substate returnData) Stuck := by
  have hist : Fork.istanbul ≤ fork := Nat.le_trans (by decide) hfork
  refine Triple.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by omega) (by simp [STACK_LIMIT])) ?_
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  exact sstore_low_stuck hist (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by simp only [CALL_STIPEND]; omega)
private theorem specExact (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    (hpure : message.txEnv.pure = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    {c1 c2 : Nat}
    (hc1 : c1 = sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget
        (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
      (state.getStorage message.currentTarget
        (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
      message.blockEnv.timestamp
      (decide (U256.toBeBytes (timestampSlot message.blockEnv.timestamp) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅)))
    (hc2 : c2 = sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget
        (U256.toBeBytes (rootSlot message.blockEnv.timestamp)))
      (state.getStorage message.currentTarget
        (U256.toBeBytes (rootSlot message.blockEnv.timestamp)))
      (inputWord message.calldata)
      (decide (U256.toBeBytes (rootSlot message.blockEnv.timestamp) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅)))
    (hgas : max (51 + c1 + c2) (2352 + c1) ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      ∃ st ss, Halted false .empty (gas - (51 + c1 + c2)) st ss evm ∧
        WritesStorage message.currentTarget
          (setRoot message.blockEnv.timestamp message.calldata
            (storageOf state message.currentTarget)) state st := by
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  have hc1ge : 100 ≤ c1 := by
    have hmem : c1 = 100 ∨ c1 = 2200 ∨ c1 = 2900 ∨ c1 = 5000 ∨
        c1 = 20000 ∨ c1 = 22100 := by
      rw [hc1]
      exact cost_mem hfork hglam _ _ _ _
    rcases hmem with h | h | h | h | h | h <;> omega
  have hc2ge : 100 ≤ c2 := by
    have hmem : c2 = 100 ∨ c2 = 2200 ∨ c2 = 2900 ∨ c2 = 5000 ∨
        c2 = 20000 ∨ c2 = 22100 := by
      rw [hc2]
      exact cost_mem hfork hglam _ _ _ _
    rcases hmem with h | h | h | h | h | h <;> omega
  have hspent : 51 + c1 + c2 ≤ gas := Nat.le_trans (Nat.le_max_left _ _) hgas
  have hgate : 2352 + c1 ≤ gas := Nat.le_trans (Nat.le_max_right _ _) hgas
  obtain ⟨s1, hs1, ho1, horig1, ha1, hcode1, -, h1⟩ := sstore_of_accountG (code := CODE)
    (pc := 86) (gas := gas - 37) (rest := [mod message.blockEnv.timestamp 8191#256])
    (key := mod message.blockEnv.timestamp 8191#256) (new := message.blockEnv.timestamp)
    hberlin (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER]) hstatic
    (Or.inl hglam)
    (by rw [mod_eq_timestampSlot])
    (by simp only [CALL_STIPEND]; omega)
    (by rw [mod_eq_timestampSlot, ← hc1]; omega) hacc
  have hrootcur : s1.getStorage message.currentTarget
        (U256.toBeBytes (rootSlot message.blockEnv.timestamp)) =
      state.getStorage message.currentTarget
        (U256.toBeBytes (rootSlot message.blockEnv.timestamp)) :=
    ho1 _ _ (Or.inr fun e =>
      timestampSlot_ne_rootSlot _ (U256.toBeBytes_inj e).symm)
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  refine SpecG.seq h1 ?_
  have hcost1 : sstoreTotalCost fork
        (state.getStorageOriginal message.currentTarget
          (U256.toBeBytes (mod message.blockEnv.timestamp 8191#256)))
        (state.getStorage message.currentTarget
          (U256.toBeBytes (mod message.blockEnv.timestamp 8191#256)))
        message.blockEnv.timestamp
        (decide (U256.toBeBytes (timestampSlot message.blockEnv.timestamp) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)) = c1 := by
    rw [mod_eq_timestampSlot, ← hc1]
  change SpecG fork (At CODE message 87 _ _ _ _ _ _) _
  rw [hcost1]
  refine SpecG.consequence (setTailExact hfork hglam hstatic
    (by rw [ha1]; exact hacc) (c2 := c2)
    (by
      rw [mod_eq_timestampSlot, add_timestampSlot, horig1, hrootcur, rootCold_insert]
      exact hc2)
    (by omega)) (fun _ h => h) ?_
  rintro evm ⟨st, ss, hh, hs2, ho2, ha2, hcode2⟩
  rw [mod_eq_timestampSlot] at hs1 ho1
  rw [mod_eq_timestampSlot, add_timestampSlot] at hs2 ho2
  refine ⟨st, ss, halted_gas (by omega) hh, ?_⟩
  refine ⟨fun slot => ?_, fun o k h => by rw [ho2 o k (.inl h), ho1 o k (.inl h)],
    fun o => by rw [ha2, ha1], fun c => by rw [hcode2, hcode1]⟩
  unfold storageOf setRoot
  by_cases hts : slot = timestampSlot message.blockEnv.timestamp
  · subst hts
    simp only [eq_self, ite_true]
    rw [ho2 _ _ (.inr fun e => timestampSlot_ne_rootSlot _ (U256.toBeBytes_inj e)), hs1]
  · simp only [hts, ite_false]
    by_cases hrt : slot = rootSlot message.blockEnv.timestamp
    · subst hrt
      simp only [eq_self, ite_true]
      exact hs2
    · simp only [hrt, ite_false]
      rw [ho2 _ _ (.inr fun e => hrt (U256.toBeBytes_inj e)),
        ho1 _ _ (.inr fun e => hts (U256.toBeBytes_inj e))]
private theorem stuckExact (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    (hpure : message.txEnv.pure = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    {c1 c2 : Nat}
    (hc1 : c1 = sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget
        (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
      (state.getStorage message.currentTarget
        (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
      message.blockEnv.timestamp
      (decide (U256.toBeBytes (timestampSlot message.blockEnv.timestamp) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅)))
    (hc2 : c2 = sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget
        (U256.toBeBytes (rootSlot message.blockEnv.timestamp)))
      (state.getStorage message.currentTarget
        (U256.toBeBytes (rootSlot message.blockEnv.timestamp)))
      (inputWord message.calldata)
      (decide (U256.toBeBytes (rootSlot message.blockEnv.timestamp) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅)))
    (hge : 51 + c1 + c2 ≤ gas) (hlt : gas < 2352 + c1) :
    HoareG fork (At CODE message 0 [] .empty gas state substate returnData) Stuck := by
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  have hist : Fork.istanbul ≤ fork := Nat.le_trans (by decide) hfork
  have hc1ge : 100 ≤ c1 := by
    have hmem : c1 = 100 ∨ c1 = 2200 ∨ c1 = 2900 ∨ c1 = 5000 ∨
        c1 = 20000 ∨ c1 = 22100 := by
      rw [hc1]
      exact cost_mem hfork hglam _ _ _ _
    rcases hmem with h | h | h | h | h | h <;> omega
  have hc2ge : 100 ≤ c2 := by
    have hmem : c2 = 100 ∨ c2 = 2200 ∨ c2 = 2900 ∨ c2 = 5000 ∨
        c2 = 20000 ∨ c2 = 22100 := by
      rw [hc2]
      exact cost_mem hfork hglam _ _ _ _
    rcases hmem with h | h | h | h | h | h <;> omega
  by_cases hfirst : gas < 2338
  · evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    rw [hcaller, equal_SYSTEM_ADDRESS_self]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    exact sstore_low_stuck hist (by evm_code [CODE, CODE_NUMBER])
      (by evm_code [CODE, CODE_NUMBER]) (by simp only [CALL_STIPEND]; omega)
  · obtain ⟨s1, -, ho1, horig1, ha1, -, -, h1⟩ := sstore_of_accountG (code := CODE)
      (pc := 86) (gas := gas - 37) (rest := [mod message.blockEnv.timestamp 8191#256])
      (key := mod message.blockEnv.timestamp 8191#256) (new := message.blockEnv.timestamp)
      hberlin (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER]) hstatic
      (Or.inl hglam)
      (by rw [mod_eq_timestampSlot])
      (by simp only [CALL_STIPEND]; omega)
      (by rw [mod_eq_timestampSlot, ← hc1]; omega) hacc
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    rw [hcaller, equal_SYSTEM_ADDRESS_self]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    evm_stepG [CODE, CODE_NUMBER]
    refine Triple.seq h1 ?_
    have hcost1 : sstoreTotalCost fork
          (state.getStorageOriginal message.currentTarget
            (U256.toBeBytes (mod message.blockEnv.timestamp 8191#256)))
          (state.getStorage message.currentTarget
            (U256.toBeBytes (mod message.blockEnv.timestamp 8191#256)))
          message.blockEnv.timestamp
          (decide (U256.toBeBytes (timestampSlot message.blockEnv.timestamp) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅)) = c1 := by
      rw [mod_eq_timestampSlot, ← hc1]
    change HoareG fork (At CODE message 87 _ _ _ _ _ _) Stuck
    rw [hcost1]
    exact stuckTail hfork (by omega) (by omega)
theorem result {fork : Fork} {message : Message fork} {gas : Nat}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {returnData : ByteArray} {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {evm stopped : Evm fork Nat}
    (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    (hpure : message.txEnv.pure = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (start : At CODE message 0 [] .empty gas state substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped) :
    let t := message.blockEnv.timestamp
    let c1 := sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes (timestampSlot t)))
      (state.getStorage message.currentTarget (U256.toBeBytes (timestampSlot t))) t
      (decide (U256.toBeBytes (timestampSlot t) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅))
    let c2 := sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes (rootSlot t)))
      (state.getStorage message.currentTarget (U256.toBeBytes (rootSlot t)))
      (inputWord message.calldata)
      (decide (U256.toBeBytes (rootSlot t) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅))
    (c1 = 100 ∨ c1 = 2200 ∨ c1 = 2900 ∨ c1 = 5000 ∨ c1 = 20000 ∨ c1 = 22100) ∧
    (c2 = 100 ∨ c2 = 2200 ∨ c2 = 2900 ∨ c2 = 5000 ∨ c2 = 20000 ∨ c2 = 22100) ∧
    (max (51 + c1 + c2) (2352 + c1) ≤ gas →
      ∃ st ss, Halted false .empty (gas - (51 + c1 + c2)) st ss stopped ∧
        WritesStorage message.currentTarget
          (setRoot t message.calldata (storageOf state message.currentTarget)) state st) ∧
    (gas < max (51 + c1 + c2) (2352 + c1) → stopped.error ≠ none) := by
  dsimp only
  refine ⟨cost_mem hfork hglam _ _ _ _, cost_mem hfork hglam _ _ _ _, fun hge => ?_,
    fun hlt => ?_⟩
  · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
      (specExact hfork hglam hcaller hstatic hpure hacc rfl rfl hge) start within
    rw [hrun] at hs
    cases hs
    exact hq
  · by_cases hspent : gas < 51 +
        sstoreTotalCost fork
          (state.getStorageOriginal message.currentTarget
            (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
          (state.getStorage message.currentTarget
            (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
          message.blockEnv.timestamp
          (decide (U256.toBeBytes (timestampSlot message.blockEnv.timestamp) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅)) +
        sstoreTotalCost fork
          (state.getStorageOriginal message.currentTarget
            (U256.toBeBytes (rootSlot message.blockEnv.timestamp)))
          (state.getStorage message.currentTarget
            (U256.toBeBytes (rootSlot message.blockEnv.timestamp)))
          (inputWord message.calldata)
          (decide (U256.toBeBytes (rootSlot message.blockEnv.timestamp) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅))
    · intro hok
      obtain ⟨st, ss, hh, -⟩ := SpecG.low
        (specExact (gas := gas + max (51 +
            sstoreTotalCost fork
              (state.getStorageOriginal message.currentTarget
                (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
              (state.getStorage message.currentTarget
                (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
              message.blockEnv.timestamp
              (decide (U256.toBeBytes (timestampSlot message.blockEnv.timestamp) ∉
                substate.accessedStorageKeys.getD message.currentTarget ∅)) +
            sstoreTotalCost fork
              (state.getStorageOriginal message.currentTarget
                (U256.toBeBytes (rootSlot message.blockEnv.timestamp)))
              (state.getStorage message.currentTarget
                (U256.toBeBytes (rootSlot message.blockEnv.timestamp)))
              (inputWord message.calldata)
              (decide (U256.toBeBytes (rootSlot message.blockEnv.timestamp) ∉
                substate.accessedStorageKeys.getD message.currentTarget ∅)))
          (2352 + sstoreTotalCost fork
            (state.getStorageOriginal message.currentTarget
              (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
            (state.getStorage message.currentTarget
              (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
            message.blockEnv.timestamp
            (decide (U256.toBeBytes (timestampSlot message.blockEnv.timestamp) ∉
              substate.accessedStorageKeys.getD message.currentTarget ∅))))
        hfork hglam hcaller hstatic hpure hacc rfl rfl (by omega))
        (start.addGas _) within hrun hok
      have hgasEq := hh.2.2.2.1
      simp only [addGas] at hgasEq
      omega
    · have hgate : gas < 2352 + sstoreTotalCost fork
          (state.getStorageOriginal message.currentTarget
            (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
          (state.getStorage message.currentTarget
            (U256.toBeBytes (timestampSlot message.blockEnv.timestamp)))
          message.blockEnv.timestamp
          (decide (U256.toBeBytes (timestampSlot message.blockEnv.timestamp) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅)) := by
        omega
      exact no_ok_stuck_at
        (stuckExact hfork hglam hcaller hstatic hpure hacc rfl rfl (by omega) hgate)
        start within hrun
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
  | some info => logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
  | none => logError m!"not found {n.getId}"
#canon_size Contribution.result
