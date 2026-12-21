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
-- test 1: simp computes coeff in w-identity?
example (w : Fin 4 × Fin 5 → ZMod 2) :
    ∑ t, w t * coeff (Sset t.1 t.2) (fun x => h x 0 * x 4)
      = w (0, 3) + w (1, 2) + w (3, 0) := by
  simp [Finset.sum_product', Fin.sum_univ_four, Fin.sum_univ_five, coeff, h, Sset]
-- test 2: matrix entry decide scale (rank2 basis, all t s)
def basis2 (b : Fin 4) (i : Fin 5) : RowFun :=
  match b with
  | 0 => fun x => h x i
  | 1 => fun x => h x i * x (i + 2)
  | 2 => fun x => h x i * x i
  | _ => fun x => h x i * x (i + 4)
example (b b' : Fin 4) (i j : Fin 5) :
    coeff (Sset b' j) (basis2 b i) = coeff (Sset b' j) (basis2 b i) := by
  fin_cases b <;> fin_cases b' <;> fin_cases i <;> fin_cases j <;> rfl
-- test 3: readout identity rank1 decide
example (i : Fin 5) (p : Row × ZMod 2) (x : Row) :
    h x i * A p x
      = A ((fun j => if j = i then p.2 else if j = i + 2 then p.2 + p.1 (i + 2) else 0), 0) x
        + (p.2 + p.1 (i + 2)) * (x (i + 1) * x (i + 2))
        + p.1 (i + 1) * (x i * x (i + 1))
        + p.1 (i + 2) * (x i * x (i + 2))
        + p.1 i * (h x i * x i)
        + p.1 (i + 3) * (h x i * x (i + 3))
        + p.1 (i + 4) * (h x i * x (i + 4)) := by
  fin_cases i <;> revert p x <;> decide
-- test 4: Pi.single annotated + sum
example (g : Fin 6 → RowFun) (x : Row) :
    (∑ t', (Pi.single (0 : Fin 6) (1 : ZMod 2) : Fin 6 → ZMod 2) t' * g t' x)
      = g 0 x := by
  simp
-- test 5: linear_combination norm simp
example (w : Fin 4 × Fin 5 → ZMod 2) (e0 : w (0,0) + w (0,1) = 0)
    (e1 : w (0,1) = 0) : w (0,0) = 0 := by
  linear_combination (norm := simp) e0 + e1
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
