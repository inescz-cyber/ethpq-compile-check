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
    (original current new : U256) (access : AccessKind) :
    sstoreTotalCost fork original current new access = 100 ∨
    sstoreTotalCost fork original current new access = 2200 ∨
    sstoreTotalCost fork original current new access = 2900 ∨
    sstoreTotalCost fork original current new access = 5000 ∨
    sstoreTotalCost fork original current new access = 20000 ∨
    sstoreTotalCost fork original current new access = 22100 := by
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  have hist : Fork.istanbul ≤ fork := Nat.le_trans (by decide) hfork
  have hnglam : ¬ fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
  rw [sstoreTotalCost_of_lt hglam, sstoreCost_eq]
  simp only [hnglam, hist, ↓reduceIte]
  unfold sstoreResetCost sstoreReadCost
  simp only [hberlin, ↓reduceIte, COLD_STORAGE_ACCESS,
    STORAGE_SET, COLD_STORAGE_WRITE, WARM_ACCESS]
  cases access <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega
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
      (AccessKind.of (U256.toBeBytes (setKey message.blockEnv.number))
        (substate.accessedStorageKeys.getD message.currentTarget ∅)))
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
        (AccessKind.of (U256.toBeBytes (setKey message.blockEnv.number))
        (substate.accessedStorageKeys.getD message.currentTarget ∅)) = c := by
    have hword : loadWord message.calldata 0 32 = inputWord message.calldata := rfl
    rw [hword, ← hc]
  evm_stepG [CODE, CODE_NUMBER]
  change SpecG fork (At CODE message 81 _ _ _ _ _ _) _
  refine SpecG.consequence (SpecG.seq h1 (stopG (by evm_code [CODE, CODE_NUMBER])
    (by evm_code [CODE, CODE_NUMBER]))) (fun _ h => h) ?_
  intro evm hh
  refine ⟨s1, _, halted_gas (by rw [hcost]; omega) hh, ?_⟩
  refine ⟨fun s => ?_, fun o k h => ho1 o k (.inl h),
      fun o => ha1 o, fun cd => hcode1 cd⟩
  unfold storageOf
  by_cases h : s = setKey message.blockEnv.number
  · subst h
    simp only [eq_self, ite_true]
    exact hs1
  · simp only [h, ite_false]
    exact ho1 _ _ (.inr fun e => h (U256.toBeBytes_inj e))
private theorem stuckExact (hfork : .shapella ≤ fork) (_hglam : fork < .glamsterdam)
    (hcaller : message.caller = SYSTEM_ADDRESS) (_hstatic : message.isStatic = false)
    (hpure : message.txEnv.pure = false)
    (_hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hbound : message.blockEnv.number < 2 ^ 256)
    {c : Nat}
    (hc : c = sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget
        (U256.toBeBytes (setKey message.blockEnv.number)))
      (state.getStorage message.currentTarget
        (U256.toBeBytes (setKey message.blockEnv.number)))
      (inputWord message.calldata)
      (AccessKind.of (U256.toBeBytes (setKey message.blockEnv.number))
        (substate.accessedStorageKeys.getD message.currentTarget ∅)))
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
      (AccessKind.of (U256.toBeBytes (setKey message.blockEnv.number))
        (substate.accessedStorageKeys.getD message.currentTarget ∅))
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
          (AccessKind.of (U256.toBeBytes (setKey message.blockEnv.number))
        (substate.accessedStorageKeys.getD message.currentTarget ∅))
    · intro hok
      obtain ⟨st, ss, hh, -⟩ := SpecG.low
        (specExact (gas := gas + max (43 +
            sstoreTotalCost fork
              (state.getStorageOriginal message.currentTarget
                (U256.toBeBytes (setKey message.blockEnv.number)))
              (state.getStorage message.currentTarget
                (U256.toBeBytes (setKey message.blockEnv.number)))
              (inputWord message.calldata)
              (AccessKind.of (U256.toBeBytes (setKey message.blockEnv.number))
        (substate.accessedStorageKeys.getD message.currentTarget ∅))) 2344)
          hfork hglam hcaller hstatic hpure hacc hbound rfl (by omega))
        (start.addGas _) within hrun hok
      have hgasEq := hh.2.2.2.1
      simp only [addGas] at hgasEq
      omega
    · have hgate : gas < 2344 := by omega
      exact (no_ok_stuck_at
        (stuckExact hfork hglam hcaller hstatic hpure hacc hbound rfl (by omega) hgate)
        start within hrun).1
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
