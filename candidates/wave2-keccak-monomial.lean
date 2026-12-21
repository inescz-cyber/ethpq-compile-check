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
def Joint {ι κ : Type} [Fintype ι] [LinearOrder ι] (Fam : κ → RowFun) : Prop :=
  ∃ g : ι → RowFun,
    (∀ t, ∃ a b : (Row × ZMod 2) × (ι → ZMod 2),
      (∀ t', ¬ t' < t → a.2 t' = 0) ∧ (∀ t', ¬ t' < t → b.2 t' = 0) ∧
      ∀ x, g t x = (A a.1 x + ∑ t', a.2 t' * g t' x)
        * (A b.1 x + ∑ t', b.2 t' * g t' x)) ∧
    ∃ R : κ → (Row × ZMod 2) × (ι → ZMod 2),
      ∀ s x, Fam s x = A (R s).1 x + ∑ t, (R s).2 t * g t x
#check @Fintype.exists_ne_map_eq_of_card_lt
#check @Fintype.card_pi
#check @Finset.sum_product'
example : coeff {1, 2} (fun x => h x 0) = 1 := by decide
example (w : Fin 6 → ZMod 2) :
    ∑ t, w t * coeff (![{1,2},{0,1},{0,2},{0,1,2},{1,2,3},{1,2,4}] t)
      (fun x => h x 0 * x 2) = w 0 + w 2 := by
  simp [Fin.sum_univ_six]
  decide +kernel
example : (0 : Fin 4 × Fin 5) < (2, 3) := by decide
example (t : Fin 6) (ht : ¬ t < 3) : Pi.single (0 : Fin 6) (1 : ZMod 2) t = 0 := by
  rw [Pi.single_apply]
  split_ifs with heq
  · subst heq
    exact absurd (by decide) ht
  · rfl
example (g : Fin 6 → RowFun) (x : Row) :
    (∑ t', Pi.single (0 : Fin 6) (1 : ZMod 2) t' * g t' x) = g 0 x := by
  simp
example (a : ZMod 2) : a + a = 0 := by
  revert a
  decide
example (w : Fin 4 × Fin 5 → ZMod 2) (e0 : w (0,0) + w (0,1) = 0)
    (e1 : w (0,1) = 0) : w (0,0) = 0 := by
  linear_combination e0 + e1
theorem result :
    let Z2 := ZMod 2
    let F5 := Fin 5
    let V := F5 → Z2
    let Aff := fun (p : V × Z2) (x : V) => (∑ j, p.1 j * x j) + p.2
    let hh := fun (x : V) (i : F5) => x i + (1 + x (i + 1)) * x (i + 2)
    let Joint := fun {ι κ : Type} [Fintype ι] [LinearOrder ι]
        (Fam : κ → V → Z2) =>
      ∃ g : ι → V → Z2,
        (∀ t, ∃ a b : (V × Z2) × (ι → Z2),
          (∀ t', ¬ t' < t → a.2 t' = 0) ∧ (∀ t', ¬ t' < t → b.2 t' = 0) ∧
          ∀ x, g t x = (Aff a.1 x + ∑ t', a.2 t' * g t' x)
            * (Aff b.1 x + ∑ t', b.2 t' * g t' x)) ∧
        ∃ R : κ → (V × Z2) × (ι → Z2),
          ∀ s x, Fam s x = Aff (R s).1 x + ∑ t, (R s).2 t * g t x
    (∀ i, Joint (ι := Fin 6) (fun p x => hh x i * Aff p x)
      ∧ ∀ (ι : Type) [Fintype ι] [LinearOrder ι],
          Fintype.card ι < 6 → ¬ Joint (ι := ι) (fun p x => hh x i * Aff p x))
    ∧ Joint (ι := Fin 4 × Fin 5)
        (fun q : F5 × (V × Z2) => fun x => hh x q.1 * Aff q.2 x)
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2)) := by
  sorry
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
