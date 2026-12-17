import Statement.LeanVmGuestBatching
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest.Batch Polynomial

#synth Field E
#synth Fintype E
#synth Finite E
#synth DecidableEq E
#check @batchedBytecodeWeight
#check @lambdaPowers
#check @eqEval
#check @sumE
#check @ChildClaims.mk
#check @BytecodeClaim.mk
#check (inferInstance : Fact (Nat.card K = eParams.q))
#check @BF64.nat_card_bf64
#check @Polynomial.natDegree_le_iff_coeff_eq_zero
#check @Polynomial.coeff_monomial
#check @Polynomial.eval_finset_sum
#check @Polynomial.coeff_sum
#check @Finset.sum_eq_single
#check @Polynomial.card_roots'
#check @Polynomial.mem_roots
#check @Polynomial.monic_prod_of_monic
#check @Polynomial.natDegree_prod
#check @Polynomial.eval_prod
#check @Finset.prod_eq_zero_iff
#check @List.getD_eq_getElem?_getD
#check @List.getElem?_eq_getElem
#check @List.mem_flatMap
#check @List.length_flatMap
#check @Finset.sum_range_succ'
#check @CharTwo.add_self_eq_zero
example (a : E) : a + a = 0 := by
  apply CompPoly.Extension.Ext.ext
  intro i
  fin_cases i <;> simp [CharTwo.add_self_eq_zero]
example (a : E) : eqEval [1 + a] [0] = a := by
  simp [eqEval]
  sorry
example : Nat.card K = 2 ^ 64 := BF64.nat_card_bf64
example (x : E) : E.ofLimbs (x.limb 0) (x.limb 1) = x := by
  apply CompPoly.Extension.Ext.ext
  intro i
  fin_cases i <;> rfl
