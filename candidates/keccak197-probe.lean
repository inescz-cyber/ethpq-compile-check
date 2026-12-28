import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
#check @Module.finrank_pi_fintype
#check @Module.finrank_fintype_pi
#check @FiniteDimensional.finrank_fintype_pi
#check @finrank_pi
#check @Finset.card_filter_add_card_filter_not
#check @Finset.filter_card_add_filter_neg_card_eq_card
#check @ite_eq_right
#check @ite_eq_left
#check @if_neg
example {α : Type*} [Fintype α] (φ : α → Type*) [∀ i, AddCommGroup (φ i)] [∀ i, Module ℚ (φ i)] :
    Module.finrank ℚ (∀ i, φ i) = ∑ i, Module.finrank ℚ (φ i) := by
  exact?
