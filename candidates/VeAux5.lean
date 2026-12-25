import VeAux4

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

theorem runProof_false_of_none (π : KeccakState → Id KeccakState)
    (program : VerifierProgram Unit) (seed : KeccakState) (proof : Proof)
    (hnone : Compile.run π program ⟨⟨seed, [], none⟩, proof, [], {}⟩ = none) :
    Id.run (Compile.runProof π program seed proof) = false := by
  unfold Compile.runProof
  dsimp only [Bind.bind, Id, pure, Id.run]
  rw [hnone]

theorem verifyDeferred_eq_runProof (bytecode : List K) (iv publicInput : Digest256)
    (claim : BytecodeClaim) (proof : Proof) :
    verifyDeferred bytecode iv publicInput claim proof =
      Id.run (Compile.runProof (m := Id) keccakF1600
        (verifyExecution (claimedBytecodeValue claim) bytecode publicInput)
        (keccakF1600 (seedInput iv publicInput)) proof) :=
  rfl

theorem verifyDeferred_false (iv publicInput : Digest256) (claim : BytecodeClaim) :
    verifyDeferred guestBytecode iv publicInput claim proofBytes = false := by
  rw [verifyDeferred_eq_runProof]
  exact runProof_false_of_none keccakF1600 _ _ proofBytes
    (verifyExecution_none iv publicInput claim)

end Aux
