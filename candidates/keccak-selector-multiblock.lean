import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State
import Mathlib.Tactic

namespace Contribution
def d1 (k : Nat) (L x : Fin k → ZMod 2) : ZMod 2 := ∑ p, L p * x p
def d2 (k : Nat) (L x : Fin k → ZMod 2) : ZMod 2 := Matrix.dotProduct L x
def d3 (k m : Nat) (Dm : Fin k → Fin m → ZMod 2) (B : Fin m → ZMod 2)
    (i : Fin k) : ZMod 2 := ∑ j, Dm i j * B j
def d4 (k m : Nat) (Dm : Fin k → Fin m → ZMod 2) (B : Fin m → ZMod 2)
    (i : Fin k) : ZMod 2 := Matrix.dotProduct (Dm i) B
def d5 (k : Nat) (Bil : Fin k → Fin k → ZMod 2) (x y : Fin k → ZMod 2) :
    ZMod 2 := ∑ p, ∑ q, Bil p q * x p * y q
def d6 (k : Nat) (Bil : Fin k → Fin k → ZMod 2) (x y : Fin k → ZMod 2) :
    ZMod 2 := Matrix.dotProduct x (Matrix.mulVec Bil y)
def d7 (k : Nat) (w : Fin k → Nat) (f : Fin k → Fin k → ZMod 2 → Nat) :
    Nat := ∑ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2, ∑ i, w i * f i x
def d8 (A : EthLib.Cryptography.Hash.Keccak.State) (x y : Fin 5) (z : Fin 64) :
    Bool := (EthLib.Cryptography.Hash.Keccak.chi A).bit
      (EthLib.Cryptography.Hash.Keccak.bitIndex x y z)
def d9 (A : EthLib.Cryptography.Hash.Keccak.State) : UInt64 :=
  (EthLib.Cryptography.Hash.Keccak.chi A).a0
theorem result : True := trivial
end Contribution
open Lean in
partial def canonSize2 : Expr → Nat
  | .app f a => 7 + canonSize2 f + canonSize2 a
  | .lam _ t b _ => 10 + canonSize2 t + canonSize2 b
  | .forallE _ t b _ => 10 + canonSize2 t + canonSize2 b
  | .letE _ t v b _ => 8 + canonSize2 t + canonSize2 v + canonSize2 b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort l => 8
  | .lit (.natVal n) => (toString n).length
  | .lit (.strVal s) => s.length + 2
  | .proj n i e => 8 + n.toString.length + (toString i).length + canonSize2 e
  | .mdata _ e => canonSize2 e
  | _ => 4
open Lean Elab Command in
elab "#canon2" n:ident : command => do
  let env ← getEnv
  match env.find? n.getId with
  | some info =>
      logInfo m!"CANON2 {n.getId} type {canonSize2 info.type} value {info.value?.map canonSize2}"
  | none => logError m!"not found {n.getId}"
#canon2 Contribution.d1
#canon2 Contribution.d2
#canon2 Contribution.d3
#canon2 Contribution.d4
#canon2 Contribution.d5
#canon2 Contribution.d6
#canon2 Contribution.d7
#canon2 Contribution.d8
#canon2 Contribution.d9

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
