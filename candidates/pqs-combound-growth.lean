import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity

open Quantum OracleSpec Matrix
#print QuantumComp₂.queryBind
#print QuantumComp.queryBind
#check @Matrix.one_apply_ne
#check @Matrix.one_apply_eq
#check @IPFunctor.IFreeM.IsChargeBound.bind
#check @IPFunctor.IFreeM.IsChargeBound.pure
#check @IPFunctor.IFreeM.isChargeBound_bind
#check @IPFunctor.IFreeM.isChargeBound_pure
#check @QuantumComp.isTotalQueryBound_bind_iff
#check @QuantumComp₂.isTotalQueryBound_queryBind_iff
#check @Matrix.reindex_apply
#check @Matrix.blockDiagonal'_apply
#check @Matrix.blockDiagonal'_mulVec_single
#check @Matrix.mulVec_blockDiagonal'
#check @SubInstrument.branch_ofIsometry
#check @MatrixMap.familySum_apply
#check @MatrixMap.familySum_unit
#check @QuantumRuntime.run₂_pure
#check @SubState.basis
#print SubState.basis
#check @Matrix.onFactor
#print Matrix.onFactor
example {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] {A B : QReg} {α : Type}
    (p : SubInstrument A.carrier B.carrier α) (a : α) :
    ((QComp.act (spec := mixedExtSpec k X Y Cm Z) p).bind
      fun _ => QuantumComp₂.pure a).IsTotalQueryBound 0 := by
  apply?
