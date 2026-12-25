import VeAux6

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

theorem honestClaim_value (point : List E) :
    (honestClaim point).bytecodeValue =
      multilinearEval (guestBytecode.map ofK) point :=
  rfl

theorem mapM_singleton_some {α β : Type} (f : α → Option β) (a : α) (b : β)
    (h : f a = some b) : [a].mapM f = some [b] := by
  simp [h]

theorem sortDedup_nil {α : Type} (key : α → List UInt8) :
    sortDedup key [] = [] := by
  unfold sortDedup
  rw [List.mergeSort_nil]

#eval IO.eprintln "STAGE sortDedup_nil done"
theorem published_none_empty {α : Type} [DecidableEq α] (key : α → List UInt8) :
    published key [] [[]] none = .ok [] := by
  unfold published
  simp only [List.nil_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    sortDedup_nil]

#eval IO.eprintln "STAGE published_none_empty done"
set_option maxHeartbeats 1600000 in
theorem assemble_eq :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (claimsOut, statementOut, witnessOut) := by
  have hval1 : childProof.deferredClaim.bytecodeValue =
      multilinearEval (guestBytecode.map ofK) childProof.deferredClaim.bytecodePoint :=
    honestClaim_value _
  have hann1 : (announcedLayoutAndRate guestBytecode childProof.proof).isSome = true :=
    announced_isSome
  have hvalB : [((⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims), childProof)].all (fun p ↦
      p.2.deferredClaim.bytecodeValue =
        multilinearEval (guestBytecode.map ofK) p.2.deferredClaim.bytecodePoint) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
    exact honestClaim_value _
  have hannB : [((⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims), childProof)].all (fun p ↦
      (announcedLayoutAndRate guestBytecode p.2.proof).isSome) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact announced_isSome
  have hread : List.mapM (fun x ↦ child (deployedIv Guest.guestProgram) x.fst x.snd)
      [((⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims), childProof)] = some [childW] :=
    mapM_singleton_some _ _ _ child_eq
  have hsorted : [((⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims), childProof)].all (fun x ↦ x.fst.Sorted) = true := rfl
  have hda : publishedDaRoot [((⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims), childProof)] none
      (Option.map (·.daCommitment) (none : Option AggregateClaims)) =
      .ok (some (Vector.replicate 32 0)) := rfl
  have hxmss : published LeanXmssClaim.key
      (List.map (fun ((pk, message, _) : LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature) ↦ (pk, message))
        (sortDedup (fun ((pk, message, _) : LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature) ↦ LeanXmssClaim.key (pk, message)) []))
      (List.map (·.1.xmss) [((⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims), childProof)])
      (Option.map (·.xmss) (none : Option AggregateClaims)) = .ok [] := by
    simp only [sortDedup_nil, List.map_nil, Option.map_none]
    exact published_none_empty _
  have hsphincs : published LeanSphincsClaim.key
      (List.map (fun ((pk, message, _) : Sphincs.PublicKey × HashSig.Message × Sphincs.Signature) ↦ (pk, message))
        (sortDedup (fun ((pk, message, _) : Sphincs.PublicKey × HashSig.Message × Sphincs.Signature) ↦ LeanSphincsClaim.key (pk, message)) []))
      (List.map (·.1.sphincs) [((⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims), childProof)])
      (Option.map (·.sphincs) (none : Option AggregateClaims)) = .ok [] := by
    simp only [sortDedup_nil, List.map_nil, Option.map_none]
    exact published_none_empty _
  unfold assemble
  dsimp only []
  simp only [hda, hvalB, hannB, hread, hsorted, hxmss, hsphincs, AggregateClaims.Sorted, StrictlySorted,
    Guest.Batch.maxRecursions, nodeWeight, nodeBudget,
    List.all_nil, Bool.true_and, Bool.and_true,
    claimsOut, statementOut, witnessOut, batchResult, childW, childStatement,
    childClaims]

end Aux
