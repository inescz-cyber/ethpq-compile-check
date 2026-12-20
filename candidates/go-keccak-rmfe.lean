import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State
import Mathlib.Tactic

namespace Contribution
#check @Finset.exists_smaller_set
#check @Finset.exists_min_image
#check @Fintype.exists_ne_map_eq_of_card_lt
#check @Fintype.card_fun
#check @Finset.sum_mul_sum
#check @Finset.equivFinOfCardEq
#check @Equiv.addRight
#check @Finset.sum_filter
#check @Finset.sum_le_sum_of_subset_of_nonneg
#check @Fintype.card_coe
#check @Finset.sum_comm
#check @Finset.mul_sum
#check @Finset.sum_mul

theorem z2a : ∀ a : ZMod 2, a + a = 0 := by decide
theorem z2b : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
theorem z2c : ∀ a b : ZMod 2, a ≠ b → a + b ≠ 0 := by decide
theorem z2d : ∀ α a b m : ZMod 2, α + (α + a) + (α + b) + (α + a + b + m) = m := by decide
theorem z2e : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

example {k : Nat} (a : Fin k → ZMod 2) (p : Fin k) :
    ∑ r, a r * Pi.single p 1 r = a p := by
  simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']

example {k : Nat} (M : Fin k → Fin k → ZMod 2) (p q : Fin k) :
    ∑ r, ∑ s, M r s * Pi.single p 1 r * Pi.single q 1 s = M p q := by
  simp [Pi.single_apply, mul_ite, ite_mul, Finset.sum_ite_eq']

example {k m : Nat} (c : Fin m → ZMod 2) (L R : Fin m → Fin k → ZMod 2)
    (Bil : Fin m → Fin k → Fin k → ZMod 2) (d0 : Fin k → ZMod 2)
    (Dm : Fin k → Fin m → ZMod 2) (i : Fin k) (x y : Fin k → ZMod 2) :
    d0 i + ∑ j, Dm i j * (c j + (∑ p, L j p * x p) + (∑ q, R j q * y q)
        + ∑ p, ∑ q, Bil j p q * x p * y q)
      = (d0 i + ∑ j, Dm i j * c j) + (∑ p, (∑ j, Dm i j * L j p) * x p)
        + (∑ q, (∑ j, Dm i j * R j q) * y q)
        + ∑ p, ∑ q, (∑ j, Dm i j * Bil j p q) * x p * y q := by
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j p => Dm i j * (L j p * x p))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j q => Dm i j * (R j q * y q))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j p => ∑ q, Dm i j * (Bil j p q * x p * y q))]
  congr 1
  · congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
  · apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem chi_bit (A : EthLib.Cryptography.Hash.Keccak.State)
    (x y : Fin 5) (z : Fin 64) :
    (EthLib.Cryptography.Hash.Keccak.chi A).bit
        (EthLib.Cryptography.Hash.Keccak.bitIndex x y z) =
      A.bit (EthLib.Cryptography.Hash.Keccak.bitIndex x y z) ^^
        ((!(A.bit (EthLib.Cryptography.Hash.Keccak.bitIndex (x + 1) y z))) &&
          A.bit (EthLib.Cryptography.Hash.Keccak.bitIndex (x + 2) y z)) := by
  have h : EthLib.Cryptography.Hash.Keccak.State.get
        (EthLib.Cryptography.Hash.Keccak.chi A)
        (EthLib.Cryptography.Hash.Keccak.laneIndex x y) =
      EthLib.Cryptography.Hash.Keccak.State.get A
          (EthLib.Cryptography.Hash.Keccak.laneIndex x y) ^^^
        (~~~EthLib.Cryptography.Hash.Keccak.State.get A
            (EthLib.Cryptography.Hash.Keccak.laneIndex (x + 1) y) &&&
          EthLib.Cryptography.Hash.Keccak.State.get A
            (EthLib.Cryptography.Hash.Keccak.laneIndex (x + 2) y)) := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    interval_cases x <;> interval_cases y <;> rfl
  have hdiv : ∀ a : Nat, (64 * a + z.val) / 64 = a := by
    intro a
    rw [Nat.mul_add_div_of_lt] <;> omega
  have hmod : ∀ a : Nat, (64 * a + z.val) % 64 = z.val := by
    intro a
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
  simp only [EthLib.Cryptography.Hash.Keccak.State.bit,
    EthLib.Cryptography.Hash.Keccak.bitIndex, hdiv, hmod]
  rw [h]
  simp [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not]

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
