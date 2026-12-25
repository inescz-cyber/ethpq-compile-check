import VeAux6

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

theorem mapM_singleton_some {α β : Type} (f : α → Option β) (a : α) (b : β)
    (h : f a = some b) : [a].mapM f = some [b] := by
  simp [h]

#eval IO.eprintln "STAGE assemble_eq exact"
theorem assemble_eq :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (claimsOut, statementOut, witnessOut) := by
  have hvalB : [(childClaims, childProof)].all (fun p ↦
      p.2.deferredClaim.bytecodeValue =
        multilinearEval (guestBytecode.map ofK) p.2.deferredClaim.bytecodePoint) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
    exact (fun point : List E => (rfl :
      (honestClaim point).bytecodeValue =
        multilinearEval (guestBytecode.map ofK) point)) _
  have hannB : [(childClaims, childProof)].all (fun p ↦
      (announcedLayoutAndRate guestBytecode p.2.proof).isSome) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact announced_isSome
  have hread : List.mapM (fun x ↦ child (deployedIv Guest.guestProgram) x.fst x.snd)
      [(childClaims, childProof)] = some [childW] :=
    mapM_singleton_some _ _ _ child_eq
  have hsorted : [(childClaims, childProof)].all (·.1.Sorted) = true := rfl
  have hda : publishedDaRoot [(childClaims, childProof)] none
      (Option.map (·.daCommitment) (none : Option AggregateClaims)) = .ok (some (Vector.replicate 32 0)) := rfl
  unfold assemble
  dsimp only
  simp only [hda, hvalB, hannB, hread, hsorted,
    published, sortDedup, AggregateClaims.Sorted, StrictlySorted,
    Guest.Batch.maxRecursions, nodeWeight, nodeBudget,
    List.all_nil, Bool.true_and, Bool.and_true,
    claimsOut, statementOut, witnessOut, batchResult, childW, childStatement,
    childClaims]
  rfl

end Aux
