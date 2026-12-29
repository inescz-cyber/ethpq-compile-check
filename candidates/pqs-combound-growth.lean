import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity
open Quantum
#print IPFunctor.IFreeM.IsRollBound
#check @IPFunctor.IFreeM.IsRollBound.liftBind
example {spec : QuantumOracleSpec} {A B : QReg} {α : Type}
    (p : SubInstrument A.carrier B.carrier α) :
    (QComp.act (spec := spec) p).IsTotalQueryBound 0 := by
  unfold QuantumComp.IsTotalQueryBound QComp.act QuantumComp₂.primBind QuantumComp.primBind
    IPFunctor.IFreeM.IsChargeBound
  constructor
  trace_state
  sorry
