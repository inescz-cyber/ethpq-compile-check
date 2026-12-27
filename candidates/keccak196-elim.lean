import Mathlib.Tactic
abbrev X125 : Type := Fin 5 × Fin 5 × Fin 5
example : (Finset.univ.filter (fun X : X125 => X.2.2 - X.2.1 = 3 ∨ X.2.2 - X.2.1 = 4)).card = 50 := by decide
example : ∀ i j : X125, (i.2.2 - i.2.1 = 3 ∨ i.2.2 - i.2.1 = 4) →
    (j.2.2 - j.2.1 = 3 ∨ j.2.2 - j.2.1 = 4) → i.1 = j.1 →
    (if j.2.2 - j.2.1 = 4 then i.2.1 = (j.1 + 1 + 3 * (2 * (j.2.1 - j.1) + (if j.2.2 - j.2.1 = 4 then 1 else 0))) + 1
     else (i.2.1 = (j.1 + 1 + 3 * (2 * (j.2.1 - j.1) + (if j.2.2 - j.2.1 = 4 then 1 else 0))) - 1 ∨
           i.2.1 = (j.1 + 1 + 3 * (2 * (j.2.1 - j.1) + (if j.2.2 - j.2.1 = 4 then 1 else 0))))) →
    (if j.2.2 - j.2.1 = 3 then i.2.2 = (j.1 + 1 + 3 * (2 * (j.2.1 - j.1) + (if j.2.2 - j.2.1 = 4 then 1 else 0))) + 2
     else (i.2.2 = (j.1 + 1 + 3 * (2 * (j.2.1 - j.1) + (if j.2.2 - j.2.1 = 4 then 1 else 0))) ∨
           i.2.2 = (j.1 + 1 + 3 * (2 * (j.2.1 - j.1) + (if j.2.2 - j.2.1 = 4 then 1 else 0))) + 1)) →
    i = j := by decide
