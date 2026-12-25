import VeAux7

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

#eval IO.eprintln "STAGE childrenProven_not"
theorem childrenProven_not : ¬ ChildrenProven guestBytecode iv0 witnessOut := by
  intro h
  have hchild := h childW (by simp [witnessOut])
  unfold childW at hchild
  rw [verifyDeferred_false] at hchild
  exact Bool.false_ne_true hchild

#eval IO.eprintln "STAGE deferredClaimBatched_not"
theorem deferredClaimBatched_not :
    ¬ DeferredClaimBatched guestBytecode iv0 statementOut witnessOut := by
  intro h
  unfold DeferredClaimBatched at h
  rw [if_neg (by simp [witnessOut])] at h
  have hbatch : Guest.Batch.batch (Nat.log2 guestBytecode.length)
      (witnessOut.childClaims iv0) witnessOut.batchingHints = none := by
    unfold Guest.Batch.batch Guest.Batch.batchWith
    rw [if_neg]
    intro hgate
    have hmem : (⟨statementDigest iv0 childStatement, honestClaim point23,
        honestClaim (List.replicate 24 0)⟩ : ChildClaims) ∈
        witnessOut.childClaims iv0 := by
      simp [witnessOut, NodeWitness.childClaims, childW, childStatement]
    have hlen := (hgate.2.2 _ hmem).2
    rw [guestBytecode_length] at hlen
    exact absurd hlen (by decide +kernel)
  rw [hbatch] at h
  exact Option.noConfusion h

end Aux

namespace Contribution

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Aggregate

#eval IO.eprintln "STAGE result"
theorem result :
    ∃ (cc : AggregateClaims) (cp : AggregateProof)
        (cl : AggregateClaims) (st : NodeStatement)
        (wi : NodeWitness),
      assemble [(cc, cp)] [] [] none .all 1 =
          .ok (cl, st, wi) ∧
        wi.children.length = 1 ∧
        cp.deferredClaim.bytecodePoint.length = 24 ∧
        cp.proof.length = 12176 ∧
        (∀ c ∈ wi.children, c.freshClaim.bytecodePoint.length = 23) ∧
        ¬ ChildrenProven guestBytecode (deployedIv Guest.guestProgram) wi ∧
        ¬ DeferredClaimBatched guestBytecode (deployedIv Guest.guestProgram)
          st wi := by
  refine ⟨Aux.childClaims, Aux.childProof, Aux.claimsOut, Aux.statementOut,
    Aux.witnessOut, Aux.assemble_eq, rfl, rfl, Aux.proofBytes_length, ?_,
    Aux.childrenProven_not, Aux.deferredClaimBatched_not⟩
  intro c hc
  simp [Aux.witnessOut] at hc
  rw [← hc]
  exact Aux.freshPoint_eq.2

end Contribution

#print axioms Contribution.result
