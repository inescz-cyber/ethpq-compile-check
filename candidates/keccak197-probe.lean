import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
set_option autoImplicit false
#check @Module.finrank_pi
#check @Module.finrank_fintype_fun_eq_card
#check @LinearMap.finrank_le_finrank_of_injective
#check @LinearMap.finrank_range_add_finrank_ker
#check @Submodule.finrank_le
#check @LinearMap.ker_eq_bot
#check @Fintype.card_subtype_compl
#check @Finset.card_biUnion_le
#check @Finset.card_filter_le
#check @Module.finrank_prod
#check @LinearMap.finrank_range_le_finrank_domain
#check @Submodule.finrank_mono
#check @Finset.card_univ
abbrev C : Type := Fin 5 × Fin 5
example (l : Fin 5) : Fintype.card {c : C × C × Fin 5 // c.1 < c.2.1 ∧ (c.2.2, l) ≠ c.1 ∧ (c.2.2, l) ≠ c.2.1} = 1380 := by
  revert l; decide
example (x l : Fin 5) : Fintype.card {p : C × C // p.1 < p.2 ∧ (x, l) ≠ p.1 ∧ (x, l) ≠ p.2} = 276 := by
  revert x l; decide
example (x s l : Fin 5) (h : s ≠ l) : Fintype.card {p : C × C // p.1 < p.2 ∧ (x, s) ≠ p.1 ∧ (x, s) ≠ p.2 ∧ (x, l) ≠ p.1 ∧ (x, l) ≠ p.2} = 253 := by
  revert x s l; decide
example (x : Fin 5) : Fintype.card {p : C × C // p.1 < p.2 ∧ (x, 0) ≠ p.1 ∧ (x, 0) ≠ p.2 ∧ (x, 1) ≠ p.1 ∧ (x, 1) ≠ p.2 ∧ (x, 2) ≠ p.1 ∧ (x, 2) ≠ p.2 ∧ (x, 3) ≠ p.1 ∧ (x, 3) ≠ p.2} = 210 := by
  revert x; decide
example : Fintype.card {p : C × C // p.1 < p.2} = 300 := by decide
example (a : C) : (Finset.univ.filter (fun p : C × C => p.1 < p.2 ∧ (p.1 = a ∨ p.2 = a))).card = 24 := by
  revert a; decide
example (p0 : C) : Fintype.card {p : C × C // p.1 < p.2 ∧ p.1 ≠ p0 ∧ p.2 ≠ p0} = 276 := by
  revert p0; decide
example (a b : Fin 5) : ∃ x : Fin 5, x ≠ a ∧ x ≠ b := by revert a b; decide
example (s x0 : Fin 5) (P Q R : C) : ∃ z : Fin 5, z ≠ x0 ∧ (z, s) ≠ P ∧ (z, s) ≠ Q ∧ (z, s) ≠ R := by
  revert s x0 P Q R; decide
example (x s : Fin 5) : Fintype.card {p : C × C // p.1 < p.2 ∧ (x, s) ≠ p.1 ∧ (x, s) ≠ p.2 ∧ (x, s + 2) ≠ p.1 ∧ (x, s + 2) ≠ p.2} = 253 := by
  revert x s; decide
example : Fintype.card {c : {c : C × C × Fin 5 // c.1 < c.2.1 ∧ (c.2.2, 1) ≠ c.1 ∧ (c.2.2, 1) ≠ c.2.1} // (c.1.2.2, 0) ≠ c.1.1 ∧ (c.1.2.2, 0) ≠ c.1.2.1 ∧ (c.1.2.2, 2) ≠ c.1.1 ∧ (c.1.2.2, 2) ≠ c.1.2.1 ∧ (c.1.2.2, 3) ≠ c.1.1 ∧ (c.1.2.2, 3) ≠ c.1.2.1} = 1050 := by decide
#check @LinearMap.proj
#check @LinearMap.range_comp_le_range
#check @LinearMap.finrank_range_le
example (x0 : Fin 5) : (∑ x : Fin 5, (if x = x0 then 48 else 253)) = 1060 := by
  revert x0; decide
