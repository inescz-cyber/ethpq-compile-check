import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State

namespace Contribution
theorem result : True := trivial
example (a b : ZMod 2) : a * 2 + b * 2 = b * 2 := by
  simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, add_zero]
example (a b : ZMod 2) : a * 2 + b * 2 = b * 2 := by ring
example (a b : ZMod 2) : a * 3 + b * 3 = a + b * 3 := by
  simp only [show (3 : ZMod 2) = 1 from rfl, mul_one]
example (a b : ZMod 2) : a + a + b = b := by ring
example (a b : ZMod 2) : a * 2 + b = b := by
  rw [show (2 : ZMod 2) = 0 from rfl, mul_zero, zero_add]
example (a b : ZMod 2) : a * 2 + b = b := by norm_num
example (a b : ZMod 2) : a * 2 + b = b := by simp
example (a b : ZMod 2) : a * 2 + b = b := by module
example (a b : ZMod 2) : a * 2 + b = b := by
  linear_combination (norm := module) (show a * 2 = 0 by revert a; decide)
end Contribution

#print axioms Contribution.result

open Lean in
partial def canonSize : Expr → Nat
  | .app f a => 7 + canonSize f + canonSize a
  | .lam _ t b _ => 10 + canonSize t + canonSize b
  | .forallE _ t b _ => 10 + canonSize t + canonSize b
  | .letE _ t v b _ => 8 + canonSize t + canonSize v + canonSize b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort l => 8
  | .lit (.natVal n) => (toString n).length
  | .lit (.strVal s) => s.length + 2
  | .proj n i e => 8 + n.toString.length + (toString i).length + canonSize e
  | .mdata _ e => canonSize e
  | _ => 4
open Lean Elab Command in
elab "#canon_size" n:ident : command => do
  let env ← getEnv
  match env.find? n.getId with
  | some info => logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
  | none => logError m!"not found {n.getId}"
#canon_size Contribution.result
