import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity
open Quantum OracleSpec Matrix
#check @QuantumComp₂.IsTotalQueryBound.bind
#check @QuantumComp₂.isTotalQueryBound_bind_iff
#check @QuantumComp₂.isTotalQueryBound_primBind_iff
#check @QComp.act_bind
#check @QuantumRuntime.run₂_act_bind
#print QuantumComp₂.bind
#print QuantumComp₂.IsTotalQueryBound
