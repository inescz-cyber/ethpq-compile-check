import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State
import Mathlib.Tactic

namespace Contribution
#check @Finset.exists_subset_card_eq
#check @Finset.exists_subset_card_le
#check @exists_smaller_set
#check @Finset.exists_subset_or_subset_of_two_mul_lt_card
theorem result :
    let Dec := fun (k m : Nat) (c : Fin m → ZMod 2)
        (L R : Fin m → Fin k → ZMod 2)
        (Bil : Fin m → Fin k → Fin k → ZMod 2) (d0 : Fin k → ZMod 2)
        (Dm : Fin k → Fin m → ZMod 2) (i : Fin k) (x y : Fin k → ZMod 2) =>
      d0 i + ∑ j, Dm i j * (c j + (∑ p, L j p * x p) + (∑ q, R j q * y q) +
        ∑ p, ∑ q, Bil j p q * x p * y q)
    let Err := fun (k m : Nat) (c : Fin m → ZMod 2)
        (L R : Fin m → Fin k → ZMod 2)
        (Bil : Fin m → Fin k → Fin k → ZMod 2) (d0 : Fin k → ZMod 2)
        (Dm : Fin k → Fin m → ZMod 2) (w : Fin k → Nat) =>
      ∑ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2, ∑ i,
        w i * (if Dec k m c L R Bil d0 Dm i x y = x i * y i then 0 else 1)
    (∀ k m : Nat, m ≤ k → ∀ w : Fin k → Nat,
      ∃ s : Finset (Fin k), s.card = k - m ∧
        (∀ t : Finset (Fin k), t.card = k - m →
          (∑ i ∈ s, w i) ≤ ∑ i ∈ t, w i) ∧
        (∀ c : Fin m → ZMod 2, ∀ L R : Fin m → Fin k → ZMod 2,
          ∀ Bil : Fin m → Fin k → Fin k → ZMod 2, ∀ d0 : Fin k → ZMod 2,
            ∀ Dm : Fin k → Fin m → ZMod 2,
              2 ^ (2 * k) * (∑ i ∈ s, w i) ≤
                4 * Err k m c L R Bil d0 Dm w) ∧
        (∃ c : Fin m → ZMod 2, ∃ L R : Fin m → Fin k → ZMod 2,
          ∃ Bil : Fin m → Fin k → Fin k → ZMod 2, ∃ d0 : Fin k → ZMod 2,
            ∃ Dm : Fin k → Fin m → ZMod 2,
              4 * Err k m c L R Bil d0 Dm w =
                2 ^ (2 * k) * (∑ i ∈ s, w i))) ∧
    (∀ k m : Nat, ∀ c : Fin m → ZMod 2, ∀ L R : Fin m → Fin k → ZMod 2,
      ∀ Bil : Fin m → Fin k → Fin k → ZMod 2, ∀ d0 : Fin k → ZMod 2,
        ∀ Dm : Fin k → Fin m → ZMod 2,
          (∀ i (x y : Fin k → ZMod 2),
            Dec k m c L R Bil d0 Dm i x y = x i * y i) → k ≤ m) ∧
    (∀ k m : Nat, m < k → ∀ c : Fin m → ZMod 2,
      ∀ L R : Fin m → Fin k → ZMod 2,
        ∀ Bil : Fin m → Fin k → Fin k → ZMod 2, ∀ d0 : Fin k → ZMod 2,
          ∀ Dm : Fin k → Fin m → ZMod 2,
            2 ^ (2 * k) * (k - m) ≤
              4 * Err k m c L R Bil d0 Dm (fun _ => 1)) ∧
    (∀ A : EthLib.Cryptography.Hash.Keccak.State, ∀ x y : Fin 5,
      ∀ z : Fin 64,
        (EthLib.Cryptography.Hash.Keccak.chi A).bit
            (EthLib.Cryptography.Hash.Keccak.bitIndex x y z) =
          A.bit (EthLib.Cryptography.Hash.Keccak.bitIndex x y z) ^^
            ((!(A.bit (EthLib.Cryptography.Hash.Keccak.bitIndex (x + 1) y z))) &&
              A.bit (EthLib.Cryptography.Hash.Keccak.bitIndex (x + 2) y z))) := by sorry
theorem result2 :
    let Dec := fun (k m : Nat) (c : Fin m → ZMod 2)
        (L R : Fin m → Fin k → ZMod 2)
        (Bil : Fin m → Fin k → Fin k → ZMod 2) (d0 : Fin k → ZMod 2)
        (Dm : Fin k → Fin m → ZMod 2) (i : Fin k) (x y : Fin k → ZMod 2) =>
      d0 i + ∑ j, Dm i j * (c j + (∑ p, L j p * x p) + (∑ q, R j q * y q) +
        ∑ p, ∑ q, Bil j p q * x p * y q)
    let Err := fun (k m : Nat) (c : Fin m → ZMod 2)
        (L R : Fin m → Fin k → ZMod 2)
        (Bil : Fin m → Fin k → Fin k → ZMod 2) (d0 : Fin k → ZMod 2)
        (Dm : Fin k → Fin m → ZMod 2) (w : Fin k → Nat) =>
      ∑ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2, ∑ i,
        w i * (if Dec k m c L R Bil d0 Dm i x y = x i * y i then 0 else 1)
    (∀ k m : Nat, m ≤ k → ∀ w : Fin k → Nat,
      ∃ s : Finset (Fin k), s.card = k - m ∧
        (∀ t : Finset (Fin k), t.card = k - m →
          (∑ i ∈ s, w i) ≤ ∑ i ∈ t, w i) ∧
        (∀ c L R Bil d0 Dm,
          2 ^ (2 * k) * (∑ i ∈ s, w i) ≤ 4 * Err k m c L R Bil d0 Dm w ∧
          ((∀ i x y, Dec k m c L R Bil d0 Dm i x y = x i * y i) → m = k) ∧
          (m < k → 2 ^ (2 * k) * (k - m) ≤
            4 * Err k m c L R Bil d0 Dm (fun _ => 1))) ∧
        (∃ c L R Bil d0 Dm,
          4 * Err k m c L R Bil d0 Dm w = 2 ^ (2 * k) * (∑ i ∈ s, w i))) ∧
    (∀ A : EthLib.Cryptography.Hash.Keccak.State, ∀ x y : Fin 5,
      ∀ z : Fin 64,
        (EthLib.Cryptography.Hash.Keccak.chi A).bit
            (EthLib.Cryptography.Hash.Keccak.bitIndex x y z) =
          A.bit (EthLib.Cryptography.Hash.Keccak.bitIndex x y z) ^^
            ((!(A.bit (EthLib.Cryptography.Hash.Keccak.bitIndex (x + 1) y z))) &&
              A.bit (EthLib.Cryptography.Hash.Keccak.bitIndex (x + 2) y z)))
:= by sorry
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
      logInfo m!"CANON2 {n.getId} {10 + canonSize2 info.type}"
      match info.type with
      | .letE _ t1 v1 (.letE _ t2 v2 body _) _ =>
          logInfo m!"CANON2PARTS tDec {canonSize2 t1} vDec {canonSize2 v1} tErr {canonSize2 t2} vErr {canonSize2 v2} body {canonSize2 body}"
      | _ => logInfo "CANON2PARTS none"
  | none => logError m!"not found {n.getId}"
#canon2 Contribution.result
#canon2 Contribution.result2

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
