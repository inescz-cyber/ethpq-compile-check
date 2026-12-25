import VeAux

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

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

end Aux
