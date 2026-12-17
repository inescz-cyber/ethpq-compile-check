import CompPoly.Univariate.ReedSolomon.GaoCorrectness
import CompPoly.Univariate.ToPoly.Degree
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open CompPoly CompPoly.ReedSolomon Polynomial Finset

variable {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F] [Fintype F]

#check (inferInstance : DecidableEq (Vector F 5))
#check (inferInstance : DecidableEq (CPolynomial F))
#check (inferInstance : DecidableEq (Option (CPolynomial F)))
#check @Finset.card_bij
#check @Polynomial.pairwise_coprime_X_sub_C
#check @Finset.prod_dvd_of_pairwise_coprime
#check @Polynomial.isCoprime_X_sub_C_of_ne
#check @Polynomial.dvd_iff_isRoot
#check @Polynomial.mem_roots
#check @Polynomial.card_roots
#check @Vector.get_ofFn
#check @Fintype.decidableExistsFintype
#check @Fintype.ofEquiv
#check @Finset.card_erase_of_mem
#check @Finset.prod_const
#check @Finset.card_sdiff
#check @Finset.card_union_add_card_inter
#check @Polynomial.natDegree_mul
#check @Polynomial.natDegree_C_mul
#check @Polynomial.degree_C_mul
#check @Polynomial.Monic.ne_zero
#check @mul_left_cancel₀
#check @Polynomial.C_inj
#check @Finset.prod_image
#check @Multiset.eq_of_le_of_card_le
#check @Polynomial.IsRoot.def
#check @Finset.filter_card_add_filter_neg_card_eq_card
#check @Nat.card_eq_fintype_card

namespace Contribution

theorem result : True := trivial

end Contribution

#print axioms Contribution.result
