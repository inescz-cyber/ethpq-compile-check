import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage
import EthLib.Execution.Proofs.Evm.Logic.LessGas
import EthLib.Execution.Proofs.Evm.Instructions.Storage

namespace Contribution
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.HistoryStorage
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
private theorem specExact (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    (hpure : message.txEnv.pure = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hbound : message.blockEnv.number < 2 ^ 256)
    {c : Nat}
    (hc : c = sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget
        (U256.toBeBytes (setKey message.blockEnv.number)))
      (state.getStorage message.currentTarget
        (U256.toBeBytes (setKey message.blockEnv.number)))
      (inputWord message.calldata)
      (decide (U256.toBeBytes (setKey message.blockEnv.number) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅)))
    (hgas : max (43 + c) 2344 ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      ∃ st ss, Halted false .empty (gas - (43 + c)) st ss evm ∧
        WritesStorage message.currentTarget
          (fun s => if s = setKey message.blockEnv.number then inputWord message.calldata
            else storageOf state message.currentTarget s) state st := by
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨s1, hs1, ho1, -, ha1, hcode1, -, h1⟩ := sstore_of_accountG (code := CODE)
    (pc := 81) (gas := gas - 43) (rest := [])
    (key := setKey message.blockEnv.number) (new := loadWord message.calldata 0 32)
    hberlin (by evm_code [CODE, CODE_NUMBER]) (by evm_code [CODE, CODE_NUMBER])
    hstatic (Or.inl hglam) rfl
    (by simp only [CALL_STIPEND]; omega)
    (by
      have hword : loadWord message.calldata 0 32 = inputWord message.calldata := rfl
      rw [hword, ← hc]; omega) hacc
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  refine SpecG.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by omega) (by simp [STACK_LIMIT])) ?_
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  have hcost : sstoreTotalCost fork
        (state.getStorageOriginal message.currentTarget
          (U256.toBeBytes (setKey message.blockEnv.number)))
        (state.getStorage message.currentTarget
          (U256.toBeBytes (setKey message.blockEnv.number)))
        (loadWord message.calldata 0 32)
        (decide (U256.toBeBytes (setKey message.blockEnv.number) ∉
          substate.accessedStorageKeys.getD message.currentTarget ∅)) = c := by
    have hword : loadWord message.calldata 0 32 = inputWord message.calldata := rfl
    rw [hword, ← hc]
  evm_stepG [CODE, CODE_NUMBER]
  change SpecG fork (At CODE message 81 _ _ _ _ _ _) _
  rw [hcost]
  refine SpecG.seq h1 ?_
  refine SpecG.consequence (stopG (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER])) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  refine ⟨state, substate, ?_, ?_⟩
  · exact halted_gas (by omega) ⟨herr, hout, hst⟩
  · refine ⟨fun s => ?_, fun o k h => by rw [hst, ho1 o k (.inl h)],
      fun o => by rw [hst, ha1], fun cd => by rw [hst, hcode1]⟩
    unfold storageOf
    rw [hst]
    by_cases h : s = setKey message.blockEnv.number
    · subst h
      simp only [eq_self, ite_true]
      exact hs1
    · simp only [h, ite_false]
      exact ho1 _ _ (.inr fun e => h (U256.toBeBytes_inj e))
private theorem stuckExact (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    (hpure : message.txEnv.pure = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hbound : message.blockEnv.number < 2 ^ 256)
    {c : Nat}
    (hc : c = sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget
        (U256.toBeBytes (setKey message.blockEnv.number)))
      (state.getStorage message.currentTarget
        (U256.toBeBytes (setKey message.blockEnv.number)))
      (inputWord message.calldata)
      (decide (U256.toBeBytes (setKey message.blockEnv.number) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅)))
    (hge : 43 + c ≤ gas) (hlt : gas < 2344) :
    HoareG fork (At CODE message 0 [] .empty gas state substate returnData) Stuck := by
  have hist : Fork.istanbul ≤ fork := Nat.le_trans (by decide) hfork
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  refine Triple.seq (push0G hfork (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by omega) (by simp [STACK_LIMIT])) ?_
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  evm_stepG [CODE, CODE_NUMBER]
  change HoareG fork (At CODE message 81 _ _ _ _ _ _) Stuck
  exact sstore_low_stuck hist (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]) (by simp only [CALL_STIPEND]; omega)
theorem result {fork : Fork} {message : Message fork} {gas : Nat}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {returnData : ByteArray} {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {evm stopped : Evm fork Nat}
    (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    (hcaller : message.caller = SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    (hpure : message.txEnv.pure = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hbound : message.blockEnv.number < 2 ^ 256)
    (start : At CODE message 0 [] .empty gas state substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped) :
    let c := sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget
        (U256.toBeBytes (setKey message.blockEnv.number)))
      (state.getStorage message.currentTarget
        (U256.toBeBytes (setKey message.blockEnv.number)))
      (inputWord message.calldata)
      (decide (U256.toBeBytes (setKey message.blockEnv.number) ∉
        substate.accessedStorageKeys.getD message.currentTarget ∅))
    (c = 100 ∨ c = 2200 ∨ c = 2900 ∨ c = 5000 ∨ c = 20000 ∨ c = 22100) ∧
    (max (43 + c) 2344 ≤ gas →
      ∃ st ss, Halted false .empty (gas - (43 + c)) st ss stopped ∧
        WritesStorage message.currentTarget
          (fun s => if s = setKey message.blockEnv.number then inputWord message.calldata
            else storageOf state message.currentTarget s) state st) ∧
    (gas < max (43 + c) 2344 → stopped.error ≠ none) := by
  dsimp only
  refine ⟨cost_mem hfork hglam _ _ _ _, fun hge => ?_, fun hlt => ?_⟩
  · obtain ⟨s, hs, hq⟩ := SpecG.runFrame
      (specExact hfork hglam hcaller hstatic hpure hacc hbound rfl hge) start within
    rw [hrun] at hs
    cases hs
    exact hq
  · by_cases hspent : gas < 43 +
        sstoreTotalCost fork
          (state.getStorageOriginal message.currentTarget
            (U256.toBeBytes (setKey message.blockEnv.number)))
          (state.getStorage message.currentTarget
            (U256.toBeBytes (setKey message.blockEnv.number)))
          (inputWord message.calldata)
          (decide (U256.toBeBytes (setKey message.blockEnv.number) ∉
            substate.accessedStorageKeys.getD message.currentTarget ∅))
    · intro hok
      obtain ⟨st, ss, hh, -⟩ := SpecG.low
        (specExact (gas := gas + max (43 +
            sstoreTotalCost fork
              (state.getStorageOriginal message.currentTarget
                (U256.toBeBytes (setKey message.blockEnv.number)))
              (state.getStorage message.currentTarget
                (U256.toBeBytes (setKey message.blockEnv.number)))
              (inputWord message.calldata)
              (decide (U256.toBeBytes (setKey message.blockEnv.number) ∉
                substate.accessedStorageKeys.getD message.currentTarget ∅))) 2344)
          hfork hglam hcaller hstatic hpure hacc hbound rfl (by omega))
        (start.addGas _) within hrun hok
      have hgasEq := hh.2.2.2.1
      simp only [addGas] at hgasEq
      omega
    · have hgate : gas < 2344 := by omega
      exact no_ok_stuck_at
        (stuckExact hfork hglam hcaller hstatic hpure hacc hbound rfl (by omega) hgate)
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
