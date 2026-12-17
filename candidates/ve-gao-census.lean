import CompPoly.Univariate.ReedSolomon.GaoCorrectness
import CompPoly.Univariate.ToPoly.Degree
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open CompPoly CompPoly.ReedSolomon Polynomial Finset

variable {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F] [Fintype F]

#check @Gao.decode
#check @Gao.decode_eq_some
#check @Gao.decode_eq_none_iff
#check @Gao.decode_sound
#check @Gao.decode_unique
#check @encode_get
#check @messagePoly_degree_lt
#check @messagePoly_ofFn_coeff
#check @Domain.node_injective
#check @hammingDist
#check @hammingDist_triangle
#check @hammingDist_comm
#check @hammingDist_self
#check (inferInstance : Fintype (Vector F 5))
#check @Finset.card_bij'
#check @Finset.card_sigma
#check @Finset.card_powersetCard
#check @Finset.mem_powersetCard
#check @Fintype.piFinset
#check @Fintype.card_piFinset
#check @Polynomial.prod_multiset_X_sub_C_dvd
#check @Polynomial.prod_X_sub_C_dvd_iff
#check @Finset.prod_X_sub_C_dvd_iff
#check @Polynomial.natDegree_prod
#check @Polynomial.monic_prod_of_monic
#check @Polynomial.degree_le_natDegree
#check @Polynomial.natDegree_le_iff_coeff_eq_zero
#check @Polynomial.eq_C_of_natDegree_eq_zero
#check @Polynomial.C_mul'
#check @Nat.choose_symm
#check @Finset.card_filter_add_card_filter_not
#check @CPolynomial.eval_toPoly
#check @CPolynomial.coeff_toPoly
#check @CPolynomial.degree_toPoly
#check @CPolynomial.toPolyLinearEquiv
#check @Vector.ext
#check @Vector.getElem_ofFn

namespace Contribution

theorem result : True := trivial

end Contribution

#print axioms Contribution.result
