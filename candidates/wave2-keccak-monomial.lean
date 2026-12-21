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
def Sset (b : Fin 4) (j : Fin 5) : Finset (Fin 5) :=
  if b = 0 then {j + 1, j + 2}
  else if b = 1 then {j, j + 2}
  else if b = 2 then {j, j + 1, j + 2}
  else {j + 1, j + 2, j + 4}
def mon (S : Finset (Fin 5)) (x : Row) : ZMod 2 := ∏ j ∈ S, x j
def R2 (i : Fin 5) (p : Row × ZMod 2) (b : Fin 4) (j : Fin 5) : ZMod 2 :=
  if b = 0 then
    (if j + 1 = i then p.1 (j + 2) else 0)
    + (if j + 2 = i then p.1 (j + 1) else 0)
    + (if j + 1 = i + 2 then p.1 (j + 2) else 0)
    + (if j + 2 = i + 2 then p.1 (j + 1) else 0)
    + (if j = i then p.2 + p.1 (i + 1) + p.1 (i + 2) else 0)
  else if b = 1 then
    (if j = i then p.1 (j + 2) else 0)
    + (if j + 2 = i then p.1 j else 0)
    + (if j = i + 2 then p.1 (j + 2) else 0)
    + (if j + 2 = i + 2 then p.1 j else 0)
  else if b = 2 then
    if j = i then p.1 i else if j = i + 1 then p.1 (i + 3) else 0
  else if j = i then p.1 (i + 4) else 0
def aff2 (i : Fin 5) (p : Row × ZMod 2) : Row × ZMod 2 :=
  ((fun j => if j = i then p.2 + p.1 i
    else if j = i + 2 then p.2 + p.1 (i + 2) else 0), 0)
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide
example (a b c : ZMod 2) : a * 3 + b = a + b := by module
example (ι κ : Type) [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι < Fintype.card κ) :
    Fintype.card (ι → ZMod 2) < Fintype.card (κ → ZMod 2) := by
  classical
  have e1 : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
    simp [Fintype.card_pi]
  have e2 : Fintype.card (κ → ZMod 2) = 2 ^ Fintype.card κ := by
    simp [Fintype.card_pi]
  rw [e1, e2]
  exact Nat.pow_lt_pow_of_lt_right (by norm_num) hcard
example (g : Fin 6 → RowFun) (x : Row) :
    (∑ t', (Pi.single (0 : Fin 6) (1 : ZMod 2) : Fin 6 → ZMod 2) t' * g t' x)
      = g 0 x := by
  rw [Finset.sum_eq_single 0]
  · simp [Pi.single_apply]
  · intro t' _ ht'
    rw [Pi.single_apply, if_neg ht']
    simp
  · simp
-- readout1 x-cases simp only + ring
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
    simp only [A, L, h, Fin.sum_univ_five, h0, h1, h2, h3, h4,
      add_zero, mul_zero, zero_mul, mul_one, one_mul, zero_add] <;>
    ring
-- readout2 x-cases simp only + ring
example (i : Fin 5) (p : Row × ZMod 2) (x : Row) :
    h x i * A p x = A (aff2 i p) x
      + ∑ t, R2 i p t.1 t.2 * mon (Sset t.1 t.2) x := by
  fin_cases i <;>
    rcases zmod2_cases (x 0) with h0 | h0 <;>
    rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (x 2) with h2 | h2 <;>
    rcases zmod2_cases (x 3) with h3 | h3 <;>
    rcases zmod2_cases (x 4) with h4 | h4 <;>
    simp only [A, L, h, aff2, R2, Sset, mon, Fintype.sum_prod_type,
      Fin.sum_univ_four, Fin.sum_univ_five, Finset.prod_insert,
      Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
      h0, h1, h2, h3, h4, add_zero, mul_zero, zero_mul, mul_one,
      one_mul, zero_add, if_true, if_false] <;>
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
