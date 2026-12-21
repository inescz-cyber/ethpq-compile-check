
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State
open Finset
namespace Probe
def SupportForall : Prop :=
    let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × ZMod 2) (x : V) => (∑ j, p.1 j * x j) + p.2
    let One := fun (f : V → ZMod 2) =>
      ∃ a b u, ∀ x, f x = Aff u x + Aff a x * Aff b x
    let Two := fun (f : V → ZMod 2) =>
      ∃ g, One g ∧ ∃ a b u, ∀ x, f x = Aff u x + (Aff a x + g x) * Aff b x
    let hh := fun (x : V) (i : Fin 5) => x i + (1 + x (i + 1)) * x (i + 2)

    (∀ i p, ((∀ x, hh x i * Aff p x = 0) ↔ p = 0)
      ∧ (One (fun x => hh x i * Aff p x)
        ↔ ∀ j, j ≠ i + 1 → j ≠ i + 2 → p.1 j = 0)
      ∧ Two (fun x => hh x i * Aff p x))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2))

def NoZero : Prop :=
    let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × ZMod 2) (x : V) => (∑ j, p.1 j * x j) + p.2
    let One := fun (f : V → ZMod 2) =>
      ∃ a b u, ∀ x, f x = Aff u x + Aff a x * Aff b x
    let Two := fun (f : V → ZMod 2) =>
      ∃ g, One g ∧ ∃ a b u, ∀ x, f x = Aff u x + (Aff a x + g x) * Aff b x
    let hh := fun (x : V) (i : Fin 5) => x i + (1 + x (i + 1)) * x (i + 2)

    (∀ i p, (One (fun x => hh x i * Aff p x)
        ↔ p.1 i = 0 ∧ p.1 (i + 3) = 0 ∧ p.1 (i + 4) = 0)
      ∧ Two (fun x => hh x i * Aff p x))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2))

def ExplicitSum : Prop :=
    let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × ZMod 2) (x : V) => p.1 0 * x 0 + p.1 1 * x 1 + p.1 2 * x 2 + p.1 3 * x 3 + p.1 4 * x 4 + p.2
    let One := fun (f : V → ZMod 2) =>
      ∃ a b u, ∀ x, f x = Aff u x + Aff a x * Aff b x
    let Two := fun (f : V → ZMod 2) =>
      ∃ g, One g ∧ ∃ a b u, ∀ x, f x = Aff u x + (Aff a x + g x) * Aff b x
    let hh := fun (x : V) (i : Fin 5) => x i + (1 + x (i + 1)) * x (i + 2)

    (∀ i p, ((∀ x, hh x i * Aff p x = 0) ↔ p = 0)
      ∧ (One (fun x => hh x i * Aff p x)
        ↔ p.1 i = 0 ∧ p.1 (i + 3) = 0 ∧ p.1 (i + 4) = 0)
      ∧ Two (fun x => hh x i * Aff p x))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2))

def SupportValSum : Prop :=
    let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × ZMod 2) (x : V) => (∑ j, p.1 j * x j) + p.2
    let One := fun (f : V → ZMod 2) =>
      ∃ a b u, ∀ x, f x = Aff u x + Aff a x * Aff b x
    let Two := fun (f : V → ZMod 2) =>
      ∃ g, One g ∧ ∃ a b u, ∀ x, f x = Aff u x + (Aff a x + g x) * Aff b x
    let hh := fun (x : V) (i : Fin 5) => x i + (1 + x (i + 1)) * x (i + 2)

    (∀ i p, ((∀ x, hh x i * Aff p x = 0) ↔ p = 0)
      ∧ (One (fun x => hh x i * Aff p x)
        ↔ (p.1 i).val + (p.1 (i + 3)).val + (p.1 (i + 4)).val = 0)
      ∧ Two (fun x => hh x i * Aff p x))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2))

def SupportForallNoZero : Prop :=
    let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × ZMod 2) (x : V) => (∑ j, p.1 j * x j) + p.2
    let One := fun (f : V → ZMod 2) =>
      ∃ a b u, ∀ x, f x = Aff u x + Aff a x * Aff b x
    let Two := fun (f : V → ZMod 2) =>
      ∃ g, One g ∧ ∃ a b u, ∀ x, f x = Aff u x + (Aff a x + g x) * Aff b x
    let hh := fun (x : V) (i : Fin 5) => x i + (1 + x (i + 1)) * x (i + 2)

    (∀ i p, (One (fun x => hh x i * Aff p x)
        ↔ ∀ j, j ≠ i + 1 → j ≠ i + 2 → p.1 j = 0)
      ∧ Two (fun x => hh x i * Aff p x))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2))


end Probe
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
elab "#canon_val" n:ident : command => do
  let env ← getEnv
  match env.find? n.getId with
  | some info => logInfo m!"CANON_VAL {n.getId} {10 + canonSize (info.value?.getD info.type)}"
  | none => logError m!"not found {n.getId}"
#canon_val Probe.SupportForall
#canon_val Probe.NoZero
#canon_val Probe.ExplicitSum
#canon_val Probe.SupportValSum
#canon_val Probe.SupportForallNoZero
