import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
open Finset
namespace Contribution
abbrev Row := Fin 5 → ZMod 2
abbrev RowFun := Row → ZMod 2
def L (a x : Row) := ∑ i, a i * x i
def A (p : Row × ZMod 2) (x : Row) := L p.1 x + p.2
def h (x : Row) (i : Fin 5) := x i + (1 + x (i + 1)) * x (i + 2)
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide
example (a : ZMod 2) : a + a = 0 := by ring
example (a : ZMod 2) : a * 3 = a := by ring
example (a b : ZMod 2) : a + b + b = a := by module
example (a b : ZMod 2) (e : a + b = 0) : a = b := by
  linear_combination (norm := module) e
-- A expand shifted
example (i : Fin 5) (p : Row × ZMod 2) (x : Row) :
    A p x = p.2 + p.1 i * x i + p.1 (i + 1) * x (i + 1)
      + p.1 (i + 2) * x (i + 2) + p.1 (i + 3) * x (i + 3)
      + p.1 (i + 4) * x (i + 4) := by
  fin_cases i <;> simp [A, L, Fin.sum_univ_five] <;> ring
-- basis identity chi*x_{i+1}
example (i : Fin 5) (x : Row) : h x i * x (i + 1) = x i * x (i + 1) := by
  rcases zmod2_cases (x i) with h0 | h0 <;>
    rcases zmod2_cases (x (i + 1)) with h1 | h1 <;>
    rcases zmod2_cases (x (i + 2)) with h2 | h2 <;>
    simp [h, h0, h1, h2]
-- readout1 via x cases + module
example (i : Fin 5) (p : Row × ZMod 2) (x : Row) :
    h x i * A p x
      = A ((fun j => if j = i then p.2 else if j = i + 2 then p.2 + p.1 (i + 2) else 0), 0) x
        + (p.2 + p.1 (i + 2)) * (x (i + 1) * x (i + 2))
        + p.1 (i + 1) * (x i * x (i + 1))
        + p.1 (i + 2) * (x i * x (i + 2))
        + p.1 i * (h x i * x i)
        + p.1 (i + 3) * (h x i * x (i + 3))
        + p.1 (i + 4) * (h x i * x (i + 4)) := by
  fin_cases i <;>
    rcases zmod2_cases (x 0) with h0 | h0 <;>
    rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (x 2) with h2 | h2 <;>
    rcases zmod2_cases (x 3) with h3 | h3 <;>
    rcases zmod2_cases (x 4) with h4 | h4 <;>
    simp [A, L, h, Fin.sum_univ_five, h0, h1, h2, h3, h4] <;>
    module
theorem result : True := trivial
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
