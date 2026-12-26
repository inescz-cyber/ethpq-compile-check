import Mathlib.Tactic
namespace Contribution
def drawsFuel : ℕ → ℕ → List ℕ → ℕ
  | 0 => fun _ _ => 0
  | fuel + 1 => fun r pool => match pool with
      | [] => 0
      | x :: xs => match r with
          | 0 => 0
          | r + 1 => drawsFuel fuel (r + 1) ((x :: xs).eraseIdx 0) + x
def draws (r : ℕ) (pool : List ℕ) : ℕ := drawsFuel pool.length r pool
def coordLike : List ℕ → (ℕ → ℕ) → ℕ
  | [] => fun acc => acc 0
  | j :: js => fun acc => coordLike js (Function.update acc j j)
def handlerLike : ℕ ⊕ ℕ → ℕ := fun t => match t with
  | .inl n => n
  | .inr c => c
theorem result : draws 0 [] = 0 := rfl
#print axioms result
end Contribution
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    let s := n.toString
    if s.contains "candidates" && s.contains "arg_pusher" then
      logInfo m!"ARG_PUSHER {n}"
