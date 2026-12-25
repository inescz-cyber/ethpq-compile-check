import VeAux6

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

#eval IO.eprintln "STAGE assemble_eq"
theorem assemble_eq :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (claimsOut, statementOut, witnessOut) := by
  unfold assemble
  simp [publishedDaRoot, published, sortDedup, AggregateClaims.Sorted,
    StrictlySorted, nodeWeight, nodeBudget, Guest.Batch.maxRecursions,
    child_eq, announced_isSome, childClaims, childProof, honestClaim, iv0]
  simp only [claimsOut, statementOut, witnessOut, batchResult, childW, childStatement]
  rfl

end Aux
