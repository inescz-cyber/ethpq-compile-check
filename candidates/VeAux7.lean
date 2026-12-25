import VeAux6

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

theorem mapM_singleton_some {α β : Type} (f : α → Option β) (a : α) (b : β)
    (h : f a = some b) : [a].mapM f = some [b] := by
  simp [h]

#eval IO.eprintln "STAGE assemble_eq manual"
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
  have hread : [(childClaims, childProof)].mapM
      (fun (claims, proof) ↦ child (deployedIv Guest.guestProgram) claims proof) =
      some [childW] :=
    mapM_singleton_some _ _ _ child_eq
  have hsorted : [(childClaims, childProof)].all (·.1.Sorted) = true := rfl
  have hweight : nodeWeight 1 0 0 0 0 ≤ nodeBudget := by
    unfold nodeWeight nodeBudget
    omega
  unfold assemble
  dsimp only
  simp only [publishedDaRoot, published, sortDedup, AggregateClaims.Sorted,
    StrictlySorted, Guest.Batch.maxRecursions,
    child_eq, hval, hann, hread, hsorted, hweight,
    List.all_nil, Bool.true_and, Bool.and_true, if_true, ite_true,
    claimsOut, statementOut, witnessOut, batchResult, childW, childStatement,
    childClaims]
  rfl

end Aux
