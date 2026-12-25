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
    [⟨statementDigest iv0 childW.statement, childW.freshClaim,
      childW.statement.deferredClaim⟩]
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
    sortDedup key [] = [] := by unfold sortDedup; simp [sortDedup.dedup]

#eval IO.eprintln "STAGE honest_value"
set_option maxHeartbeats 20000 in
theorem honest_value (point : List E) :
    (honestClaim point).bytecodeValue =
      multilinearEval (guestBytecode.map ofK) point := rfl

#eval IO.eprintln "STAGE honest_point"
set_option maxHeartbeats 20000 in
theorem honest_point (point : List E) :
    (honestClaim point).bytecodePoint = point := rfl

#eval IO.eprintln "STAGE assemble_general"
set_option maxHeartbeats 20000 in
theorem assemble_general (claims : AggregateClaims) (proof : AggregateProof)
    (root : Vector UInt8 32) (childW' : Child) (hints : BatchingHints)
    (deferred : BytecodeClaim)
    (hxmss : claims.xmss = []) (hsphincs : claims.sphincs = [])
    (hda : claims.daCommitment = some root)
    (hvalue : proof.deferredClaim.bytecodeValue =
      multilinearEval (guestBytecode.map ofK) proof.deferredClaim.bytecodePoint)
    (hannounced : (announcedLayoutAndRate guestBytecode proof.proof).isSome = true)
    (hchild : child iv0 claims proof = some childW')
    (hbatch : Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
      [⟨statementDigest iv0 childW'.statement, childW'.freshClaim,
        childW'.statement.deferredClaim⟩] = (hints, deferred)) :
    assemble [(claims, proof)] [] [] none .all 1 =
      .ok (⟨[], [], some root⟩, ⟨(⟨[], [], some root⟩ : AggregateClaims).nodeClaims,
        deferred⟩, ⟨[childW'], [], [], none, hints⟩) := by
  unfold assemble
  simp [publishedDaRoot, published, sortDedup_nil, AggregateClaims.Sorted,
    StrictlySorted, nodeWeight, nodeBudget, Guest.Batch.maxRecursions,
    hxmss, hsphincs, hda, hvalue, hannounced]
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [if_neg (by simp)]
  unfold iv0 at hchild hbatch
  rw [hchild]
  simp only [Option.bind_some]
  rw [if_neg (by simp)]
  simp only [List.map_cons, List.map_nil]
  rw [hbatch]

#eval IO.eprintln "STAGE assemble_of"
set_option maxHeartbeats 400000 in
set_option maxRecDepth 1000000 in
theorem assemble_of (hints : BatchingHints) (deferred : BytecodeClaim)
    (hbatch : Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
      [⟨statementDigest iv0 childW.statement, childW.freshClaim,
        childW.statement.deferredClaim⟩] = (hints, deferred)) :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (⟨[], [], some (Vector.replicate 32 0)⟩,
        ⟨(⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims).nodeClaims,
          deferred⟩, ⟨[childW], [], [], none, hints⟩) :=
  assemble_general childClaims childProof (Vector.replicate 32 0) childW hints
    deferred rfl rfl rfl (honest_value _) announced_isSome child_eq hbatch
#eval IO.eprintln "STAGE assemble_eq"
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000 in
theorem assemble_eq :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (⟨[], [], some (Vector.replicate 32 0)⟩,
        ⟨(⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims).nodeClaims,
          batchResult.2⟩, ⟨[childW], [], [], none, batchResult.1⟩) :=
  assemble_of batchResult.1 batchResult.2 (by
    unfold batchResult
    cases Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
      [⟨statementDigest iv0 childW.statement, childW.freshClaim,
        childW.statement.deferredClaim⟩] <;> rfl)
#eval IO.eprintln "STAGE childrenProven_not_of"
set_option maxHeartbeats 20000 in
theorem childrenProven_not_of (hints : BatchingHints) :
    ¬ ChildrenProven guestBytecode iv0 ⟨[childW], [], [], none, hints⟩ := by
  intro h
  have hchild := h childW (by simp)
  unfold childW at hchild
  rw [verifyDeferred_false] at hchild
  exact Bool.false_ne_true hchild

#eval IO.eprintln "STAGE childrenProven_not"
set_option maxHeartbeats 20000 in
theorem childrenProven_not : ¬ ChildrenProven guestBytecode iv0 ⟨[childW], [], [], none, batchResult.1⟩ :=
  childrenProven_not_of batchResult.1

#eval IO.eprintln "STAGE deferredClaimBatched_not_of"
set_option maxHeartbeats 20000 in
theorem deferredClaimBatched_not_of (hints : BatchingHints)
    (statement : NodeStatement) :
    ¬ DeferredClaimBatched guestBytecode iv0 statement
      ⟨[childW], [], [], none, hints⟩ := by
  intro h
  unfold DeferredClaimBatched at h
  rw [if_neg (by simp)] at h
  have hbatch : Guest.Batch.batch (Nat.log2 guestBytecode.length)
      ((⟨[childW], [], [], none, hints⟩ : NodeWitness).childClaims iv0)
      hints = none := by
    unfold Guest.Batch.batch Guest.Batch.batchWith
    refine Eq.trans (if_neg ?_) rfl
    intro hgate
    have hmem : (⟨statementDigest iv0 childStatement, honestClaim point23,
        honestClaim (List.replicate 24 0)⟩ : ChildClaims) ∈
        (⟨[childW], [], [], none, hints⟩ : NodeWitness).childClaims iv0 := by
      simp [NodeWitness.childClaims, childW, childStatement]
    have hlen := (hgate.2.2 _ hmem).2
    rw [guestBytecode_length] at hlen
    exact absurd hlen (by decide +kernel)
  rw [hbatch] at h
  exact absurd h (by simp)

#eval IO.eprintln "STAGE deferredClaimBatched_not"
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000 in
theorem deferredClaimBatched_not :
    ¬ DeferredClaimBatched guestBytecode iv0
      ⟨(⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims).nodeClaims,
        batchResult.2⟩ ⟨[childW], [], [], none, batchResult.1⟩ :=
  deferredClaimBatched_not_of batchResult.1 _

#eval IO.eprintln "STAGE witness_children_length"
set_option maxHeartbeats 20000 in
theorem witness_children_length : (⟨[childW], [], [], none, batchResult.1⟩ : NodeWitness).children.length = 1 := rfl
#eval IO.eprintln "STAGE childProof_point_length"
set_option maxHeartbeats 20000 in
theorem childProof_point_length :
    childProof.deferredClaim.bytecodePoint.length = 24 := rfl
#eval IO.eprintln "STAGE childProof_proof_length"
set_option maxHeartbeats 20000 in
theorem childProof_proof_length : childProof.proof.length = 12176 :=
  proofBytes_length
#eval IO.eprintln "STAGE witness_fresh_length_of"
set_option maxHeartbeats 400000 in
set_option maxRecDepth 1000000 in
theorem witness_fresh_length_of (hints : BatchingHints) :
    ∀ c ∈ (⟨[childW], [], [], none, hints⟩ : NodeWitness).children,
      c.freshClaim.bytecodePoint.length = 23 := by
  intro c hc
  have hcc : c = childW := List.mem_singleton.mp hc
  rw [hcc]
  have hpoint : childW.freshClaim.bytecodePoint = point23 := honest_point point23
  rw [hpoint]
  exact freshPoint_eq.2

#eval IO.eprintln "STAGE witness_fresh_length"
set_option maxHeartbeats 20000 in
theorem witness_fresh_length :
    ∀ c ∈ (⟨[childW], [], [], none, batchResult.1⟩ : NodeWitness).children,
      c.freshClaim.bytecodePoint.length = 23 :=
  witness_fresh_length_of batchResult.1
end Aux

namespace Contribution

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Aggregate

#eval IO.eprintln "STAGE result"
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000 in
theorem result :
    ∃ (cc : AggregateClaims) (cp : AggregateProof)
        (cl : AggregateClaims) (st : NodeStatement)
        (wi : NodeWitness),
      assemble [(cc, cp)] [] [] none .all 1 =
          .ok (cl, st, wi) ∧
        wi.children.length = 1 ∧
        cp.deferredClaim.bytecodePoint.length = 24 ∧
        cp.proof.length = 12176 ∧
        (∀ c ∈ wi.children, c.freshClaim.bytecodePoint.length = 23) ∧
        ¬ ChildrenProven guestBytecode (deployedIv Guest.guestProgram) wi ∧
        ¬ DeferredClaimBatched guestBytecode (deployedIv Guest.guestProgram)
          st wi :=
  ⟨Aux.childClaims, Aux.childProof,
    ⟨[], [], some (Vector.replicate 32 0)⟩,
    ⟨(⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims).nodeClaims,
      Aux.batchResult.2⟩, ⟨[Aux.childW], [], [], none, Aux.batchResult.1⟩,
    Aux.assemble_eq, Aux.witness_children_length,
    Aux.childProof_point_length, Aux.childProof_proof_length,
    Aux.witness_fresh_length, Aux.childrenProven_not,
    Aux.deferredClaimBatched_not⟩

end Contribution
