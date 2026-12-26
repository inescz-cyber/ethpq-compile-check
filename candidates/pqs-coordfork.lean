import Mathlib.Tactic
namespace Contribution
def drawsLike : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | r + 1, x :: xs => drawsLike (r + 1) ((x :: xs).eraseIdx 0) + x
  termination_by _ pool => pool.length
  decreasing_by simp [List.length_eraseIdx_of_lt]
def coordLike : List ℕ → (ℕ → ℕ) → ℕ
  | [], acc => acc 0
  | j :: js, acc => coordLike js (Function.update acc j j)
def handlerLike : ℕ ⊕ ℕ → ℕ := fun t => match t with
  | .inl n => n
  | .inr c => c
def ifLike (p : ℕ → Prop) [DecidablePred p] : ℕ := if ∀ j : Fin 3, p j then 1 else 0
theorem result : drawsLike 0 [] = 0 := rfl
#print axioms result
end Contribution
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    let s := n.toString
    if s.contains "candidates" && s.contains "arg_pusher" then
      logInfo m!"ARG_PUSHER {n}"
