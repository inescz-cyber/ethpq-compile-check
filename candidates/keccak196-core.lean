-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

-- PROBE v0: name/behaviour checks only (replaced by full proof next).
#check @LinearMap.finrank_le_finrank_of_injective
#check @LinearMap.injective_iff_surjective_of_finrank_eq_finrank
#check @finrank_fintype_fun_eq_card
#check @Fintype.card_subtype_compl
#check @Pi.single_apply
#check @LinearMap.range_eq_top
#check @Submodule.finrank_lt_finrank_of_lt
#check @finrank_lt_finrank_of_lt

example : ∀ a b : Fin 5, ∃ x : Fin 5, x ≠ a ∧ x ≠ b := by decide
example : ∀ a b c : Fin 5, ∃ x : Fin 5, x ≠ a ∧ x ≠ b ∧ x ≠ c := by decide
example (s : Fin 5) : s + 2 ≠ s := by revert s; decide
example : (0 : Fin 5) + 2 = 2 := by decide
example : Fintype.card (Fin 5 × Fin 5) = 25 := by decide
example : Fintype.card {q : (Fin 5 × Fin 5) × Fin 5 // (q.2, (2 : Fin 5)) ≠ q.1} = 120 := by
  decide
