import VeAux6

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

#eval IO.eprintln "STAGE assemble_eq dsimp-simp"
set_option maxHeartbeats 1600000 in
theorem assemble_eq :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (claimsOut, statementOut, witnessOut) := by
  have hval1 : childProof.deferredClaim.bytecodeValue =
      multilinearEval (guestBytecode.map ofK) childProof.deferredClaim.bytecodePoint :=
    (fun point : List E => (rfl :
      (honestClaim point).bytecodeValue =
        multilinearEval (guestBytecode.map ofK) point)) _
  have hann1 : (announcedLayoutAndRate guestBytecode childProof.proof).isSome = true :=
    announced_isSome
  unfold assemble
  dsimp only
  simp [published, sortDedup, AggregateClaims.Sorted, StrictlySorted,
    Guest.Batch.maxRecursions, nodeWeight, nodeBudget,
    child_eq, hval1, hann1,
    claimsOut, statementOut, witnessOut, batchResult, childW, childStatement,
    childClaims]

end Aux
