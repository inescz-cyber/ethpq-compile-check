import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity
open Quantum
#check @IPFunctor.FreeM.IsRollBound
#print IPFunctor.FreeM.IsRollBound
#check @QuantumComp.primBind
#print QuantumComp.primBind
#print QuantumComp₂.primBind
#check @IPFunctor.IFreeM.roll
#check @IPFunctor.FreeM.roll
example {spec : QuantumOracleSpec} {A B : QReg} {α : Type}
    (p : SubInstrument A.carrier B.carrier α) :
    (QComp.act (spec := spec) p).IsTotalQueryBound 0 := by
  apply?
