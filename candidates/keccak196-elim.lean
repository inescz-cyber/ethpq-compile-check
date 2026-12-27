import Mathlib.Tactic
#check @Fin.sum_univ_succAbove
#check @Fin.succAbove
#check @Fintype.card_subtype_compl
#check @Fintype.equivFinOfCardEq
#check @Finset.card_erase_of_mem
#check @Finset.add_sum_erase
#check @Finset.sum_attach
#check @Fintype.card_coe
#check @Equiv.sum_comp
#check @Finset.sum_coe_sort
#check @Finset.equivFin
example (n : ℕ) (f : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    ∑ j, f j = f i + ∑ j : Fin n, f (Fin.succAbove i j) := Fin.sum_univ_succAbove f i
