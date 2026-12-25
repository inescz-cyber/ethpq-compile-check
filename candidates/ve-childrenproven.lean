import VeAux

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate


#eval IO.eprintln "STAGE prefix_steps"
set_option maxHeartbeats 20000 in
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
    (by rw [hproof]; simp only [proofBytes, List.append_assoc])
  obtain ⟨s2, hrun2, hproof2, hground2⟩ := run_commitStack π (rest := zeroScalars 2 ++ enc1 ++ gkrBytes depth0 0 ++ zeroScalars 15 ++ rest) hground1
    (by rw [hproof1]; simp only [List.append_assoc])
  obtain ⟨ood, s3, hrun3, hproof3, hground3⟩ := run_readOod π (rest := zeroScalars 1 ++ enc1 ++ gkrBytes depth0 0 ++ zeroScalars 15 ++ rest) hground2
    (by rw [hproof2, hz2]; simp only [List.append_assoc])
  obtain ⟨bus, s4, hrun4, hbuslen, hproof4, hground4⟩ := run_verifyBus π layout0 rfl layout0_logBytecode (rest := rest) hground3
    (by rw [hproof3])
  exact ⟨bus, s1, s2, s3, s4, hrun1, hrun2, ⟨ood, hrun3⟩, hrun4, hbuslen,
    hproof4, hground4⟩

#eval IO.eprintln "STAGE freshPoint_some"
set_option maxHeartbeats 20000 in
set_option maxRecDepth 100000 in
theorem freshPoint_some (iv publicInput : Digest256) :
    ∃ point, freshPoint iv publicInput proofBytes = some point ∧
      point.length = 23 := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, hrun2, ⟨ood, hrun3⟩, hrun4, hbuslen,
    hproof4, hground4⟩ :=
    prefix_steps keccakF1600 (s := ⟨⟨keccakF1600 (seedInput iv publicInput), [],
      none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by rw [List.append_nil])
  refine ⟨bus.bytecodePoint, ?_, hbuslen⟩
  have hrun : Compile.run (m := Id) keccakF1600 (do
        let (layout, logInverseRate) ← readAnnouncedSizes guestBytecode
        commitStack layout.stackLog logInverseRate layout.stackLanes
        let _ ← readOod layout.stackLog
        let bus ← verifyBusBalance layout
        return bus.bytecodePoint)
      ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proofBytes, [], {}⟩ =
      some (bus.bytecodePoint, s4) := by
    refine Eq.trans (run_bind_some _ hrun1) ?_
    refine Eq.trans (run_bind_some _ hrun2) ?_
    refine Eq.trans (run_bind_some _ hrun3) ?_
    refine Eq.trans (run_bind_some _ hrun4) ?_
    rfl
  simp only [freshPoint, hrun]
  rfl
#eval IO.eprintln "STAGE announced_isSome"
set_option maxHeartbeats 20000 in
theorem announced_isSome :
    (announcedLayoutAndRate guestBytecode proofBytes).isSome = true := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, -, -, -, -, -, -⟩ :=
    prefix_steps (fun _ => (default : Id KeccakState))
      (s := ⟨⟨default, [], none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by rw [List.append_nil])
  unfold announcedLayoutAndRate Compile.runPure
  rw [hrun1]
  rfl

#eval IO.eprintln "STAGE run_readScalar_empty"
set_option maxHeartbeats 20000 in
theorem run_readScalar_empty (π : KeccakState → Id KeccakState)
    {s : VerifierProgramState} (hproof : s.proof = []) :
    Compile.run π VerifierProgram.readScalar s = none := by
  unfold VerifierProgram.readScalar Compile.run
  simp only [hproof, takeScalar, takeWord, takeBytes, List.take_nil, List.length_nil, List.drop_nil]
  rfl

#eval IO.eprintln "STAGE tablePhase_none"
set_option maxHeartbeats 20000 in
set_option maxRecDepth 100000 in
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
#eval IO.eprintln "STAGE verifyExecution_none"
set_option maxHeartbeats 20000 in
theorem verifyExecution_none (π : KeccakState → Id KeccakState)
    (publicInput : Digest256) (claim : BytecodeClaim)
    {s s1 s2 s3 s4 : VerifierProgramState} {bus : BusResult} {ood : StackClaim}
    (hrun1 : Compile.run π (readAnnouncedSizes guestBytecode) s =
      some ((layout0, 1), s1))
    (hrun2 : Compile.run π (commitStack layout0.stackLog 1 layout0.stackLanes) s1 =
      some ((), s2))
    (hrun3 : Compile.run π (readOod layout0.stackLog) s2 = some (ood, s3))
    (hrun4 : Compile.run π (verifyBusBalance layout0) s3 = some (bus, s4))
    (hproof4 : s4.proof = []) :
    Compile.run π
      (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput) s =
      none := by
  show Compile.run π (do
        let (layout, logInverseRate) ← readAnnouncedSizes guestBytecode
        commitStack layout.stackLog logInverseRate layout.stackLanes
        let ood ← readOod layout.stackLog
        let bus ← verifyBusBalance layout
        let evaluations ← tablePhase layout bus
        let claims := bus.claims ++ tableColumnClaims evaluations
        let publicClaims ← publicInputPhase layout publicInput
        let claims := claims ++ publicClaims
        let (opening, slices) ← keccakPhase layout evaluations
        let (target, weight) ← ringSwitch opening slices
        verifyStackedOpening layout.stackLog logInverseRate
          (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])
        claimedBytecodeValue claim layout.bytecode bus.bytecodePoint bus.bytecodeValue) s =
      none
  refine Eq.trans (run_bind_some π hrun1) ?_
  refine Eq.trans (run_bind_some π hrun2) ?_
  refine Eq.trans (run_bind_some π hrun3) ?_
  refine Eq.trans (run_bind_some π hrun4) ?_
  apply run_bind_none π
  exact tablePhase_none π layout0 layout0_tableLogHeights bus hproof4

#eval IO.eprintln "STAGE runProof_false_of_none"
set_option maxHeartbeats 20000 in
theorem runProof_false_of_none (publicInput : Digest256) (claim : BytecodeClaim)
    (seed : KeccakState)
    (hnone : Compile.run (m := Id) keccakF1600
      (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput)
      ⟨⟨seed, [], none⟩, proofBytes, [], {}⟩ = none) :
    Id.run (Compile.runProof (m := Id) keccakF1600
      (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput)
      seed proofBytes) = false := by
  unfold Compile.runProof
  dsimp only [Bind.bind, Id, pure, Id.run]
  rw [hnone]

#eval IO.eprintln "STAGE verifyDeferred_false_of_none"
set_option maxHeartbeats 20000 in
theorem verifyDeferred_false_of_none (iv publicInput : Digest256)
    (claim : BytecodeClaim)
    (hnone : Compile.run (m := Id) keccakF1600
      (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput)
      ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proofBytes, [], {}⟩ =
      none) :
    verifyDeferred guestBytecode iv publicInput claim proofBytes = false := by
  simp only [verifyDeferred, verifyDeferredWith]
  show Id.run (Compile.runProof (m := Id) keccakF1600
      (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput)
      (keccakF1600 (seedInput iv publicInput)) proofBytes) = false
  exact runProof_false_of_none publicInput claim _ hnone
#eval IO.eprintln "STAGE verifyDeferred_false"
set_option maxHeartbeats 20000 in
set_option maxRecDepth 100000 in
theorem verifyDeferred_false (iv publicInput : Digest256) (claim : BytecodeClaim) :
    verifyDeferred guestBytecode iv publicInput claim proofBytes = false := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, hrun2, ⟨ood, hrun3⟩, hrun4, hbuslen,
    hproof4, hground4⟩ :=
    prefix_steps keccakF1600 (s := ⟨⟨keccakF1600 (seedInput iv publicInput), [],
      none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by rw [List.append_nil])
  have hnone := verifyExecution_none keccakF1600 publicInput claim hrun1 hrun2 hrun3 hrun4 hproof4
  exact verifyDeferred_false_of_none iv publicInput claim hnone

/-! ## Assemble accepts the child; two `NodeRelation` components fail -/

end Aux
