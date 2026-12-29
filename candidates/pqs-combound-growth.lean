import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity
open Quantum
#check @IPFunctor.IFreeM.liftBind
#print IPFunctor.IFreeM.liftBind
#check @IPFunctor.IFreeM.isChargeBound_liftBind
#check @IPFunctor.IFreeM.isRollBound_liftBind
#check @IPFunctor.IFreeM.isChargeBound_lift
#check @IPFunctor.IFreeM.lift
example {spec : QuantumOracleSpec} {A B : QReg} {α : Type}
    (p : SubInstrument A.carrier B.carrier α) :
    (QComp.act (spec := spec) p).IsTotalQueryBound 0 := by
  unfold QuantumComp.IsTotalQueryBound QComp.act QuantumComp₂.primBind QuantumComp.primBind
  trace_state
  sorry
