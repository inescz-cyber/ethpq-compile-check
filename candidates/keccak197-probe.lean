import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
set_option autoImplicit false
abbrev C : Type := Fin 5 × Fin 5
def PairLT (P Q : C) : Prop := P.1.val * 5 + P.2.val < Q.1.val * 5 + Q.2.val
instance (P Q : C) : Decidable (PairLT P Q) := by unfold PairLT; infer_instance
#check @FiniteDimensional.finrank_pi
#check @LinearMap.finrank_range_of_inj
set_option maxRecDepth 16384 in
example (l : Fin 5) : Fintype.card {c : C × C × Fin 5 // PairLT c.1 c.2.1 ∧ (c.2.2, l) ≠ c.1 ∧ (c.2.2, l) ≠ c.2.1} = 1380 := by
  revert l; decide
set_option maxRecDepth 16384 in
example (x s : Fin 5) : Fintype.card {p : C × C // PairLT p.1 p.2 ∧ (x, s) ≠ p.1 ∧ (x, s) ≠ p.2 ∧ (x, s + 2) ≠ p.1 ∧ (x, s + 2) ≠ p.2} = 253 := by
  revert x s; decide
set_option maxRecDepth 16384 in
example : Fintype.card {c : {c : C × C × Fin 5 // PairLT c.1 c.2.1 ∧ (c.2.2, 1) ≠ c.1 ∧ (c.2.2, 1) ≠ c.2.1} // (c.1.2.2, 0) ≠ c.1.1 ∧ (c.1.2.2, 0) ≠ c.1.2.1 ∧ (c.1.2.2, 2) ≠ c.1.1 ∧ (c.1.2.2, 2) ≠ c.1.2.1 ∧ (c.1.2.2, 3) ≠ c.1.1 ∧ (c.1.2.2, 3) ≠ c.1.2.1} = 1050 := by decide
