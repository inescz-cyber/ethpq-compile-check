import VeAux

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

#eval IO.eprintln "STAGE prefix_steps"
theorem prefix_steps (π : KeccakState → Id KeccakState)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = proofBytes ++ rest) :
    ∃ bus s1 s2 s3 s4,
      Compile.run π (readAnnouncedSizes guestBytecode) s = some ((layout0, 1), s1) ∧
      Compile.run π (commitStack layout0.stackLog 1 layout0.stackLanes) s1 =
        some ((), s2) ∧
      (∃ ood, Compile.run π (readOod layout0.stackLog) s2 = some (ood, s3)) ∧
      Compile.run π (verifyBusBalance layout0) s3 = some (bus, s4) ∧
      bus.bytecodePoint.length = 23 ∧ s4.proof = rest ∧
      s4.sponge.ground = none := by
  have hz2 : ∀ X : Bytes, zeroScalars 2 ++ X = zeroScalars 1 ++ (zeroScalars 1 ++ X) := by
    intro X
    unfold zeroScalars
    rw [show 24 * 2 = 24 * 1 + 24 * 1 by omega, replicate_add_nat, List.append_assoc]
  obtain ⟨s1, hrun1, hproof1, hground1⟩ := run_readAnnounced π (rest := List.replicate 32 0 ++ zeroScalars 2 ++ enc1 ++ gkrBytes depth0 0 ++ zeroScalars 15 ++ rest) hground
    (by rw [hproof]; simp [proofBytes, List.append_assoc])
  obtain ⟨s2, hrun2, hproof2, hground2⟩ := run_commitStack π (rest := zeroScalars 2 ++ enc1 ++ gkrBytes depth0 0 ++ zeroScalars 15 ++ rest) hground1
    (by rw [hproof1]; simp [List.append_assoc])
  obtain ⟨ood, s3, hrun3, hproof3, hground3⟩ := run_readOod π (rest := zeroScalars 1 ++ enc1 ++ gkrBytes depth0 0 ++ zeroScalars 15 ++ rest) hground2
    (by rw [hproof2, hz2]; simp [List.append_assoc])
  obtain ⟨bus, s4, hrun4, hbuslen, hproof4, hground4⟩ := run_verifyBus π layout0 rfl layout0_logBytecode (rest := rest) hground3
    (by rw [hproof3])
  exact ⟨bus, s1, s2, s3, s4, hrun1, hrun2, ⟨ood, hrun3⟩, hrun4, hbuslen,
    hproof4, hground4⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
#eval IO.eprintln "STAGE freshPoint_some"
theorem freshPoint_some (iv publicInput : Digest256) :
    ∃ point, freshPoint iv publicInput proofBytes = some point ∧
      point.length = 23 := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, hrun2, ⟨ood, hrun3⟩, hrun4, hbuslen,
    hproof4, hground4⟩ :=
    prefix_steps keccakF1600 (s := ⟨⟨keccakF1600 (seedInput iv publicInput), [],
      none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by simp)
  refine ⟨bus.bytecodePoint, ?_, hbuslen⟩
  unfold freshPoint
  show Option.map Prod.fst (Compile.run (m := Id) keccakF1600 _ _) = _
  refine congrArg (Option.map Prod.fst) ?_
  refine Eq.trans (run_bind_some _ hrun1) ?_
  refine Eq.trans (run_bind_some _ hrun2) ?_
  refine Eq.trans (run_bind_some _ hrun3) ?_
  refine Eq.trans (run_bind_some _ hrun4) ?_
  rfl
#eval IO.eprintln "STAGE announced_isSome"
theorem announced_isSome :
    (announcedLayoutAndRate guestBytecode proofBytes).isSome = true := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, -, -, -, -, -, -⟩ :=
    prefix_steps (fun _ => (default : Id KeccakState))
      (s := ⟨⟨default, [], none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by simp)
  unfold announcedLayoutAndRate Compile.runPure
  rw [hrun1]
  rfl

#eval IO.eprintln "STAGE run_readScalar_empty"
theorem run_readScalar_empty (π : KeccakState → Id KeccakState)
    {s : VerifierProgramState} (hproof : s.proof = []) :
    Compile.run π VerifierProgram.readScalar s = none := by
  unfold VerifierProgram.readScalar Compile.run
  simp [hproof, takeScalar, takeWord, takeBytes]

set_option maxRecDepth 100000 in
#eval IO.eprintln "STAGE tablePhase_none"
theorem tablePhase_none (π : KeccakState → Id KeccakState) (layout : Layout)
    (hheights : layout.tableLogHeights = [0, 0, 0, 0, 0, 9]) (bus : BusResult)
    {s : VerifierProgramState} (hproof : s.proof = []) :
    Compile.run π (tablePhase layout bus) s = none := by
  obtain ⟨xi, s1, hrun1, hproof1, -⟩ := run_sample π s
  unfold tablePhase
  refine Eq.trans (run_bind_some π hrun1) ?_
  unfold tableSumcheck
  rw [hheights]
  show Compile.run π ((sumcheck _ 4 (List.replicate
      ([0, 0, 0, 0, 0, 9].foldl max 0) none)).bind fun _ => _) s1 = none
  apply run_bind_none π
  unfold sumcheck
  show Compile.run π ((sumcheckRoundPoly 4 _ none).bind fun _ => _) s1 = none
  apply run_bind_none π
  unfold sumcheckRoundPoly
  show Compile.run π (VerifierProgram.readScalar.bind fun _ => _) s1 = none
  apply run_bind_none π
  exact run_readScalar_empty π (by rw [hproof1, hproof])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
#eval IO.eprintln "STAGE verifyDeferred_false"
theorem verifyDeferred_false (iv publicInput : Digest256) (claim : BytecodeClaim) :
    verifyDeferred guestBytecode iv publicInput claim proofBytes = false := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, hrun2, ⟨ood, hrun3⟩, hrun4, hbuslen,
    hproof4, hground4⟩ :=
    prefix_steps keccakF1600 (s := ⟨⟨keccakF1600 (seedInput iv publicInput), [],
      none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by simp)
  have hnone : Compile.run (m := Id) keccakF1600
      (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput)
      ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proofBytes, [], {}⟩ =
      none := by
    unfold verifyExecution
    refine Eq.trans (run_bind_some _ hrun1) ?_
    refine Eq.trans (run_bind_some _ hrun2) ?_
    refine Eq.trans (run_bind_some _ hrun3) ?_
    refine Eq.trans (run_bind_some _ hrun4) ?_
    apply run_bind_none
    exact tablePhase_none keccakF1600 layout0 layout0_tableLogHeights bus hproof4
  unfold verifyDeferred verifyDeferredWith Compile.runProof
  simp [hnone]


/-! ## Assemble accepts the child; two `NodeRelation` components fail -/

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
theorem child_eq :
    child (deployedIv Guest.guestProgram) childClaims childProof = some childW := by
  unfold child
  show (do
      let statement : NodeStatement := childStatement
      let point ← freshPoint iv0 (statementDigest iv0 childStatement) proofBytes
      pure ⟨statement, honestClaim point, proofBytes⟩) = some childW
  rw [freshPoint_eq.1]
  rfl

#eval IO.eprintln "STAGE assemble_eq"
attribute [irreducible] Guest.Batch.prove multilinearEval
theorem assemble_eq :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (claimsOut, statementOut, witnessOut) := by
  unfold assemble
  simp only [publishedDaRoot, published, sortDedup, AggregateClaims.Sorted,
    StrictlySorted, nodeWeight, nodeBudget, Guest.Batch.maxRecursions,
    child_eq, announced_isSome, childClaims, childProof, honestClaim, iv0,
    List.mapM_cons, List.mapM_nil, Option.bind_some, Option.bind_none,
    List.all_cons, List.all_nil, List.length_cons, List.length_nil,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.nil_append, List.sum_cons, List.sum_nil,
    Bool.and_true, Bool.true_and, decide_eq_true_eq]
  rfl

#eval IO.eprintln "STAGE childrenProven_not"
theorem childrenProven_not : ¬ ChildrenProven guestBytecode iv0 witnessOut := by
  intro h
  have hchild := h childW (by simp [witnessOut])
  unfold childW at hchild
  rw [verifyDeferred_false] at hchild
  exact Bool.false_ne_true hchild

#eval IO.eprintln "STAGE deferredClaimBatched_not"
theorem deferredClaimBatched_not :
    ¬ DeferredClaimBatched guestBytecode iv0 statementOut witnessOut := by
  intro h
  unfold DeferredClaimBatched at h
  rw [if_neg (by simp [witnessOut])] at h
  have hbatch : Guest.Batch.batch (Nat.log2 guestBytecode.length)
      (witnessOut.childClaims iv0) witnessOut.batchingHints = none := by
    unfold Guest.Batch.batch Guest.Batch.batchWith
    rw [if_neg]
    intro hgate
    have hmem : (⟨statementDigest iv0 childStatement, honestClaim point23,
        honestClaim (List.replicate 24 0)⟩ : ChildClaims) ∈
        witnessOut.childClaims iv0 := by
      simp [witnessOut, NodeWitness.childClaims, childW, childStatement]
    have hlen := (hgate.2.2 _ hmem).2
    rw [guestBytecode_length] at hlen
    exact absurd hlen (by decide +kernel)
  rw [hbatch] at h
  exact Option.noConfusion h

end Aux

namespace Contribution

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Aggregate

#eval IO.eprintln "STAGE result"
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
          st wi := by
  refine ⟨Aux.childClaims, Aux.childProof, Aux.claimsOut, Aux.statementOut,
    Aux.witnessOut, Aux.assemble_eq, rfl, rfl, Aux.proofBytes_length, ?_,
    Aux.childrenProven_not, Aux.deferredClaimBatched_not⟩
  intro c hc
  simp [Aux.witnessOut] at hc
  rw [← hc]
  exact Aux.freshPoint_eq.2

end Contribution

#print axioms Contribution.result
