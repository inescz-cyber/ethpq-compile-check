import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity

open Matrix Quantum OracleSpec
open scoped Kronecker ENNReal ComplexOrder

#check @Quantum.readComError
#check @Quantum.readComDefect
#check @Quantum.ComBound
#check @Quantum.compressedReadProjector
#check @Quantum.cellCompress
#check @Quantum.cellAmp
#check @Quantum.sum_mul_piKron_mul_piKron
#check @Quantum.compressAll_mul_self
#check @Quantum.compressedVCOracle
#check @Quantum.onlineLabel
#check @Quantum.Database.instability_eq_iSup
#check @Quantum.extractUnitary_apply
#check @Quantum.onFactor_basisMatrix
#check @Quantum.basisMatrix_mulVec_single
#check @QuantumComp.isTotalQueryBound_pure
#check @Matrix.trace_mul_vecMulVec_mul_conjTranspose_re
#check @QuantumRuntime.matrix_jointPost₂
#check @QuantumRuntime.run₂_pure
#check @SubInstrument.branch_pure_self
#check @SaltedMerkle.multiExtract
#check @SaltedMerkle.comErrorBound
#check @Quantum.ReadComOut
#check @Quantum.slotFst
#check @Quantum.cellCompress_some_some
#check @Quantum.cellCompress_none_some
#check @Quantum.cellCompress_some_none
#check @Quantum.cellAmp_mul_self
