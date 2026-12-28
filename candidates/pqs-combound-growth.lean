import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity

open Quantum OracleSpec Matrix MerkleTreeExtractor
#print MatrixMap.familyBind
#check @MatrixMap.familyBind_apply
#print MatrixMap.amplify
#check @MatrixMap.amplify_apply
#check @MatrixMap.amplify_conj
#print SubInstrument.relabel
#check @SubInstrument.branch_relabel
#print EmulatedOracle.coherent
#print EmulatedOracle.toRuntime
#print Quantum.VCOracle
#check @Quantum.VCOracle.extend
#print EmulatedOracle.extend
#check @resolvePair_update
#check @SaltedMerkle.multiExtract
#check @TpIC.idx
#check @TpIC.cm
#print Quantum.extractUnitary
#print Quantum.comDefect
#check @QuantumComp.isTotalQueryBound_queryBind_iff
example {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] {A B : QReg} {α : Type}
    (p : SubInstrument A.carrier B.carrier α) (a : α) :
    ((QComp.act (spec := mixedExtSpec k X Y Cm Z) p).bind
      fun _ => QuantumComp₂.pure a).IsTotalQueryBound 0 := by
  simp [QuantumComp.IsTotalQueryBound]
example {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] {A B : QReg} {α : Type}
    (p : SubInstrument A.carrier B.carrier α) (a : α) :
    ((QComp.act (spec := mixedExtSpec k X Y Cm Z) p).bind
      fun _ => QuantumComp₂.pure a).IsTotalQueryBound 0 := by
  unfold QuantumComp.IsTotalQueryBound
  exact?
