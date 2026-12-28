import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity
open Quantum
#print QuantumComp.IsTotalQueryBound
#print IPFunctor.IFreeM.IsChargeBound
#print IPFunctor.IFreeM.IsRollBound
#print QuantumComp.Cmd.queryCharge
#check @IPFunctor.IFreeM.isRollBound_pure
#check @IPFunctor.IFreeM.isRollBound_bind
#check @IPFunctor.IFreeM.IsRollBound.mono
#check @QuantumComp.IsTotalQueryBound.mono
example {spec : QuantumOracleSpec} {A B : QReg} {α : Type}
    (p : SubInstrument A.carrier B.carrier α) :
    (QComp.act (spec := spec) p).IsTotalQueryBound 0 := by
  unfold QuantumComp.IsTotalQueryBound IPFunctor.IFreeM.IsChargeBound QComp.act
  trace_state
  sorry
