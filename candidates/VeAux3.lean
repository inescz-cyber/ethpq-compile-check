import VeAux2

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

set_option maxHeartbeats 4000000 in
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
theorem announced_isSome :
    (announcedLayoutAndRate guestBytecode proofBytes).isSome = true := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, -, -, -, -, -, -⟩ :=
    prefix_steps (fun _ => (default : Id KeccakState))
      (s := ⟨⟨default, [], none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by rw [List.append_nil])
  unfold announcedLayoutAndRate Compile.runPure
  rw [hrun1]
  rfl

#eval IO.eprintln "STAGE run_readScalar_empty"
theorem run_readScalar_empty (π : KeccakState → Id KeccakState)
    {s : VerifierProgramState} (hproof : s.proof = []) :
    Compile.run π VerifierProgram.readScalar s = none := by
  unfold VerifierProgram.readScalar Compile.run
  simp only [hproof, takeScalar, takeWord, takeBytes, List.take_nil, List.length_nil, List.drop_nil]
  rfl

#eval IO.eprintln "STAGE tablePhase_none"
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
#eval IO.eprintln "STAGE verifyDeferred_false"

end Aux
