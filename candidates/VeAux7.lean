import VeAux6

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

#eval IO.eprintln "STAGE assemble_eq structural"
theorem assemble_eq :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (claimsOut, statementOut, witnessOut) := by
  have hval : ∀ p ∈ [(childClaims, childProof)],
      p.2.deferredClaim.bytecodeValue =
        multilinearEval (guestBytecode.map ofK) p.2.deferredClaim.bytecodePoint := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact (fun point : List E => (rfl :
      (honestClaim point).bytecodeValue =
        multilinearEval (guestBytecode.map ofK) point)) _
  have hann : ∀ p ∈ [(childClaims, childProof)],
      (announcedLayoutAndRate guestBytecode p.2.proof).isSome = true := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact announced_isSome
  unfold assemble
  simp only [publishedDaRoot, published, sortDedup, AggregateClaims.Sorted,
    StrictlySorted, Guest.Batch.maxRecursions, nodeWeight, nodeBudget,
    child_eq, hval, hann, List.mapM_cons, List.mapM_nil,
    claimsOut, statementOut, witnessOut, batchResult, childW, childStatement,
    childClaims]
  rfl

end Aux
