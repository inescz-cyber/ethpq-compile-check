import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity

open Quantum OracleSpec Matrix
#print DSubInstrument.bind
#print DSubInstrument.frame
#print DSubInstrument.ofKraus
#print DSubInstrument.ret
#print DSubInstrument.relabel
#check @DSubInstrument.branch_bind
#check @DSubInstrument.bind_branch
#check @DSubInstrument.branch_frame
#check @DSubInstrument.frame_branch
#check @DSubInstrument.branch_ofKraus
#check @DSubInstrument.ofKraus_branch
#check @DSubInstrument.branch_ret
#check @DSubInstrument.branch_relabel
#check @DSubInstrument.relabel_branch
#print Quantum.EmulatedOracle
#check @Quantum.EmulatedOracle.coherent
#check @Quantum.EmulatedOracle.toRuntime
#print Quantum.VCOracle.extend
#print Quantum.oIn
#print Quantum.EmulatedOracle.cohIn
#check @resolvePair_update
#check @Quantum.SaltedMerkle.multiExtract
#print Quantum.TpIC
#check @basisMatrix_mulVec_single
#check @Matrix.kroneckerMap_apply
#check @QuantumComp.Cmd.queryCharge
#check @IPFunctor.IFreeM.IsChargeBound
example {spec : QuantumOracleSpec} {A B : QReg} {α : Type} (p : SubInstrument A.carrier B.carrier α)
    (a : α) : ((QComp.act p).bind fun _ => QuantumComp₂.pure a).IsTotalQueryBound 0 := by
  simp [QuantumComp.IsTotalQueryBound]
example {spec : QuantumOracleSpec} {A B : QReg} {α : Type} (p : SubInstrument A.carrier B.carrier α)
    (a : α) : ((QComp.act p).bind fun _ => QuantumComp₂.pure a).IsTotalQueryBound 0 := by
  exact?
