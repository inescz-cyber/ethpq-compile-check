import VeAux3

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem verifyDeferred_false (iv publicInput : Digest256) (claim : BytecodeClaim) :
    verifyDeferred guestBytecode iv publicInput claim proofBytes = false := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, hrun2, ⟨ood, hrun3⟩, hrun4, hbuslen,
    hproof4, hground4⟩ :=
    prefix_steps keccakF1600 (s := ⟨⟨keccakF1600 (seedInput iv publicInput), [],
      none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by rw [List.append_nil])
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
  have hgen : ∀ seed : KeccakState,
      Compile.run (m := Id) keccakF1600
          (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput)
          ⟨⟨seed, [], none⟩, proofBytes, [], {}⟩ = none →
        Id.run (Compile.runProof (m := Id) keccakF1600
          (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput)
          seed proofBytes) = false := by
    intro seed hseed
    unfold Compile.runProof
    dsimp only [Bind.bind, Id, pure, Id.run]
    rw [hseed]
  unfold verifyDeferred verifyDeferredWith
  dsimp only [Bind.bind, Id, pure, Id.run]
  exact hgen _ hnone

/-! ## Assemble accepts the child; two `NodeRelation` components fail -/

end Aux
