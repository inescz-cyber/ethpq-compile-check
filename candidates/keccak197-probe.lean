import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
set_option autoImplicit false
abbrev C : Type := Fin 5 × Fin 5
def PairLT (P Q : C) : Prop := P.1.val * 5 + P.2.val < Q.1.val * 5 + Q.2.val
instance (P Q : C) : Decidable (PairLT P Q) := by unfold PairLT; infer_instance
#check @LinearMap.proj
#check @LinearMap.range_comp_le_range
#check @LinearMap.finrank_range_of_inj
#check @Submodule.subtype_injective
#check @Submodule.finrank_mono
#check @LinearMap.finrank_le_finrank_of_injective
example (l : Fin 5) : Fintype.card {c : C × C × Fin 5 // PairLT c.1 c.2.1 ∧ (c.2.2, l) ≠ c.1 ∧ (c.2.2, l) ≠ c.2.1} = 1380 := by
  revert l; decide
example (x l : Fin 5) : Fintype.card {p : C × C // PairLT p.1 p.2 ∧ (x, l) ≠ p.1 ∧ (x, l) ≠ p.2} = 276 := by
  revert x l; decide
example (x s : Fin 5) : Fintype.card {p : C × C // PairLT p.1 p.2 ∧ (x, s) ≠ p.1 ∧ (x, s) ≠ p.2 ∧ (x, s + 2) ≠ p.1 ∧ (x, s + 2) ≠ p.2} = 253 := by
  revert x s; decide
example : Fintype.card {p : C × C // PairLT p.1 p.2} = 300 := by decide
example (a : C) : (Finset.univ.filter (fun p : C × C => PairLT p.1 p.2 ∧ (p.1 = a ∨ p.2 = a))).card = 24 := by
  revert a; decide
example (p0 : C) : Fintype.card {p : C × C // PairLT p.1 p.2 ∧ p.1 ≠ p0 ∧ p.2 ≠ p0} = 276 := by
  revert p0; decide
example (x0 : Fin 5) : (∑ x : Fin 5, (if x = x0 then 48 else 253)) = 1060 := by
  revert x0; decide
