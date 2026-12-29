import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity
open Quantum
#check @QComp.isQueryBound_act
#check @QuantumComp.IsQueryBound
#print QuantumComp.IsQueryBound
#check @QuantumComp.isTotalQueryBound_of_isQueryBound
#check @QuantumComp.IsQueryBound.isTotalQueryBound
#check @QuantumComp.isQueryBound_bind
#check @QuantumComp.isQueryBound_pure
#check @QuantumComp.IsQueryBound.bind
example {spec : QuantumOracleSpec} {A B : QReg} {α : Type}
    (p : SubInstrument A.carrier B.carrier α) :
    (QComp.act (spec := spec) p).IsQueryBound (fun _ => 0) := by
  exact?
