import VeAux4

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem verifyDeferred_false (iv publicInput : Digest256) (claim : BytecodeClaim) :
    verifyDeferred guestBytecode iv publicInput claim proofBytes = false := by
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
  exact hgen _ (verifyExecution_none iv publicInput claim)

end Aux
