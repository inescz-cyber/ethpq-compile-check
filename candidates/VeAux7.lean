import VeAux6

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

theorem honestClaim_value (point : List E) :
    (honestClaim point).bytecodeValue =
      multilinearEval (guestBytecode.map ofK) point :=
  rfl

#eval IO.eprintln "STAGE assemble_eq dsimp-simp"
set_option maxHeartbeats 1600000 in
theorem assemble_eq :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (claimsOut, statementOut, witnessOut) := by
  have hval1 : childProof.deferredClaim.bytecodeValue =
      multilinearEval (guestBytecode.map ofK) childProof.deferredClaim.bytecodePoint :=
    honestClaim_value _
  have hann1 : (announcedLayoutAndRate guestBytecode childProof.proof).isSome = true :=
    announced_isSome
  unfold assemble
  dsimp only
  split <;> split <;> split <;> split <;> split <;> split <;> split <;>
    simp_all [published, sortDedup, AggregateClaims.Sorted, StrictlySorted,
      Guest.Batch.maxRecursions, nodeWeight, nodeBudget,
      child_eq, hval1, hann1,
      claimsOut, statementOut, witnessOut, batchResult, childW, childStatement,
      childClaims]

end Aux
