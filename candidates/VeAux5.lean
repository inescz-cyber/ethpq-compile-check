import VeAux4

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem verifyDeferred_false (iv publicInput : Digest256) (claim : BytecodeClaim) :
    verifyDeferred guestBytecode iv publicInput claim proofBytes = false := by
  have h1 : verifyDeferred guestBytecode iv publicInput claim proofBytes =
      Id.run (Compile.runProof (m := Id) keccakF1600
        (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput)
        (keccakF1600 (seedInput iv publicInput)) proofBytes) := rfl
  rw [h1]
  unfold Compile.runProof
  rw [verifyExecution_none iv publicInput claim]
  rfl

end Aux
