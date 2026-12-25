import VeAux2

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

#eval IO.eprintln "STAGE childClaims"
def childClaims : AggregateClaims := ⟨[], [], some (Vector.replicate 32 0)⟩
#eval IO.eprintln "STAGE childProof"
def childProof : AggregateProof := ⟨honestClaim (List.replicate 24 0), proofBytes⟩
#eval IO.eprintln "STAGE iv0"
def iv0 : Digest256 := deployedIv Guest.guestProgram
#eval IO.eprintln "STAGE childStatement"
def childStatement : NodeStatement :=
  ⟨childClaims.nodeClaims, honestClaim (List.replicate 24 0)⟩
#eval IO.eprintln "STAGE point23"
def point23 : List E :=
  (freshPoint iv0 (statementDigest iv0 childStatement) proofBytes).getD []

#eval IO.eprintln "STAGE freshPoint_eq"
set_option maxHeartbeats 20000 in
theorem freshPoint_eq : freshPoint iv0 (statementDigest iv0 childStatement) proofBytes =
    some point23 ∧ point23.length = 23 := by
  obtain ⟨point, hpoint, hlen⟩ := freshPoint_some iv0 (statementDigest iv0 childStatement)
  unfold point23
  rw [hpoint]
  exact ⟨rfl, hlen⟩

#eval IO.eprintln "STAGE childW"
def childW : Child := ⟨childStatement, honestClaim point23, proofBytes⟩
#eval IO.eprintln "STAGE batchResult"
def batchResult : BatchingHints × BytecodeClaim :=
  Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
    [⟨statementDigest iv0 childStatement, honestClaim point23,
      childStatement.deferredClaim⟩]
#eval IO.eprintln "STAGE claimsOut"
def claimsOut : AggregateClaims := childClaims
#eval IO.eprintln "STAGE statementOut"
def statementOut : NodeStatement := ⟨claimsOut.nodeClaims, batchResult.2⟩
#eval IO.eprintln "STAGE witnessOut"
def witnessOut : NodeWitness := ⟨[childW], [], [], none, batchResult.1⟩

#eval IO.eprintln "STAGE child_eq"
set_option maxHeartbeats 20000 in
theorem child_eq :
    child (deployedIv Guest.guestProgram) childClaims childProof = some childW := by
  unfold child
  show (do
      let statement : NodeStatement := childStatement
      let point ← freshPoint iv0 (statementDigest iv0 childStatement) proofBytes
      pure ⟨statement, honestClaim point, proofBytes⟩) = some childW
  rw [freshPoint_eq.1]
  rfl

#eval IO.eprintln "STAGE sortDedup_nil"
theorem sortDedup_nil {α : Type} (key : α → List UInt8) :
    sortDedup key [] = [] := by unfold sortDedup; simp only [List.mergeSort_nil]; rfl

#eval IO.eprintln "STAGE assemble_of"
set_option maxHeartbeats 20000 in
theorem assemble_of (hints : BatchingHints) (deferred : BytecodeClaim)
    (hbatch : Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
      [⟨statementDigest iv0 childStatement, honestClaim point23,
        childStatement.deferredClaim⟩] = (hints, deferred)) :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (claimsOut, ⟨claimsOut.nodeClaims, deferred⟩,
        ⟨[childW], [], [], none, hints⟩) := by
  unfold assemble
  simp only [publishedDaRoot, published, sortDedup_nil, List.map_nil,
    List.flatten_nil, List.append_nil, List.nil_append, List.length_nil,
    List.length_cons, List.all_nil, List.all_cons, Bool.true_and,
    AggregateClaims.Sorted, StrictlySorted, childClaims, childProof,
    honestClaim, announced_isSome]
  rw [if_neg (by simp), if_pos rfl]
  simp only [child_eq, Option.bind_some, List.map_cons, List.map_nil]
  rw [if_neg (by simp [childW]), hbatch]
  rfl
end Aux
