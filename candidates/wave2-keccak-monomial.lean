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
def coeff (S : Finset (Fin 5)) (f : RowFun) : ZMod 2 :=
  ∑ x ∈ univ.filter (fun x => ∀ i, i ∉ S → x i = 0), f x
def Sset (b : Fin 4) (j : Fin 5) : Finset (Fin 5) :=
  match b with
  | 0 => {j + 1, j + 2}
  | 1 => {j, j + 2}
  | 2 => {j, j + 1, j + 2}
  | _ => {j + 1, j + 2, j + 4}
def mon (S : Finset (Fin 5)) (x : Row) : ZMod 2 := ∏ j ∈ S, x j
def basis2 (b : Fin 4) (i : Fin 5) : RowFun :=
  match b with
  | 0 => fun x => h x i
  | 1 => fun x => h x i * x (i + 2)
  | 2 => fun x => h x i * x i
  | _ => fun x => h x i * x (i + 4)
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide
-- coeff formula lemma, one block (100 decide goals)
example (i : Fin 5) (u : Fin 4 × Fin 5) :
    coeff (Sset u.1 u.2) (basis2 3 i)
      = if u = (0, i + 3) ∨ u = (1, i + 2) ∨ u = (3, i) then 1 else 0 := by
  obtain ⟨b', j⟩ := u
  fin_cases b' <;> fin_cases i <;> fin_cases j <;> decide
-- sum identity using coeff formula
example (w : Fin 4 × Fin 5 → ZMod 2) (i : Fin 5)
    (hc : ∀ u, coeff (Sset u.1 u.2) (basis2 3 i)
      = if u = (0, i + 3) ∨ u = (1, i + 2) ∨ u = (3, i) then 1 else 0) :
    ∑ t, w t * coeff (Sset t.1 t.2) (basis2 3 i)
      = w (0, i + 3) + w (1, i + 2) + w (3, i) := by
  fin_cases i <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, hc] <;>
    ring
-- readout1 identity via x cases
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
    ring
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
