import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Contribution

/-- Column-parity plane of Keccak theta: `C x z`, `x` in `ZMod 5`,
`z` in `ZMod 64`, values in `ZMod 2`. -/
abbrev Par := ZMod 5 → ZMod 64 → ZMod 2

/-- Theta induced on column parities:
`(M C) x z = C x z + C (x-1) z + C (x+1) (z-1)`. -/
def Mop (C : Par) : Par := fun x z => C x z + C (x - 1) z + C (x + 1) (z - 1)

/-- Theta correction on parities, so `Mop = id + Eop` pointwise. -/
def Eop (C : Par) : Par := fun x z => C (x - 1) z + C (x + 1) (z - 1)

/-- Periodicity defect at scale `2^a`: `C x z + C x (z - 2^a)`. -/
def Pop (a : Nat) (C : Par) : Par :=
  fun x z => C x z + C x (z - ((2 ^ a : Nat) : ZMod 64))

/-- The operator `Q0` with `Pop a (Q0op a C) = Eop^[2^a] C +
Eop^[2^(a+1)] C + Eop^[3 * 2^a] C` (checked below). -/
def Q0op (a : Nat) (C : Par) : Par := fun x z =>
  C (x + 4 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
    + C (x + 2 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + 2 * ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
    + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
    + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) (z - 2 * ((2 ^ a : Nat) : ZMod 64))

/-- Inverse of the `x`-shift operator `S^s + S^(3s) + S^(4s)`,
`s = 2^a` in `ZMod 5`. -/
def Q1invop (a : Nat) (C : Par) : Par := fun x z =>
  C x z + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + 4 * ((2 ^ a : Nat) : ZMod 5)) z

/-- Remainder operator in `Q1invop a (Q0op a C) = C + Pop a (Rop a C)`. -/
def Rop (a : Nat) (C : Par) : Par := fun x z =>
  C (x + 2 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
    + C (x + 4 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
    + C (x + 2 * ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))

theorem add_self (u : ZMod 2) : u + u = 0 := by
  revert u
  decide

theorem eq_of_add_eq_zero {u v : ZMod 2} (h : u + v = 0) : u = v := by
  revert u v
  decide +kernel

theorem Mop_add (C D : Par) : Mop (C + D) = Mop C + Mop D := by
  funext x z
  simp only [Mop, Pi.add_apply]
  ring

theorem Eop_add (C D : Par) : Eop (C + D) = Eop C + Eop D := by
  funext x z
  simp only [Eop, Pi.add_apply]
  ring

theorem Pop_add (a : Nat) (C D : Par) : Pop a (C + D) = Pop a C + Pop a D := by
  funext x z
  simp only [Pop, Pi.add_apply]
  ring

theorem Q1invop_add (a : Nat) (C D : Par) :
    Q1invop a (C + D) = Q1invop a C + Q1invop a D := by
  funext x z
  simp only [Q1invop, Pi.add_apply]
  ring

theorem iterate_add_of_add {F : Par → Par}
    (hF : ∀ C D, F (C + D) = F C + F D) (n : Nat) (C D : Par) :
    F^[n] (C + D) = F^[n] C + F^[n] D := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, ih, hF]

theorem par_add_self (C : Par) : C + C = 0 := by
  funext x z
  simp only [Pi.add_apply, Pi.zero_apply]
  exact add_self _

/-- Frobenius for the correction: `Eop^[2^a]` is the two-tap operator
`C (x - 2^a) z + C (x + 2^a) (z - 2^a)`. -/
theorem Epow (a : Nat) (C : Par) (x : ZMod 5) (z : ZMod 64) :
    Eop^[2 ^ a] C x z
      = C (x - ((2 ^ a : Nat) : ZMod 5)) z
        + C (x + ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64)) := by
  induction a with
  | zero =>
    simp only [pow_zero, Function.iterate_one, Nat.cast_one, Eop]
  | succ a ih =>
    have h2 : (2 : Nat) ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
    rw [h2, Function.iterate_add_apply, ih, ih, ih]
    have h5 : ((2 ^ (a + 1) : Nat) : ZMod 5)
        = ((2 ^ a : Nat) : ZMod 5) + ((2 ^ a : Nat) : ZMod 5) := by
      push_cast
      ring
    have h64 : ((2 ^ (a + 1) : Nat) : ZMod 64)
        = ((2 ^ a : Nat) : ZMod 64) + ((2 ^ a : Nat) : ZMod 64) := by
      push_cast
      ring
    rw [h5, h64]
    ring_nf
    exact add_self _

/-- `Mop^[2^a] C = C + Eop^[2^a] C`. -/
theorem Mpow_eq (a : Nat) (C : Par) :
    Mop^[2 ^ a] C = C + Eop^[2 ^ a] C := by
  induction a with
  | zero =>
    funext x z
    simp only [pow_zero, Function.iterate_one, Mop, Eop, Pi.add_apply]
    ring
  | succ a ih =>
    have h2 : (2 : Nat) ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
    rw [h2, Function.iterate_add_apply, ih,
      iterate_add_of_add Mop_add, ih, ih]
    have hE : Eop^[2 ^ a] (Eop^[2 ^ a] C) = Eop^[2 ^ a + 2 ^ a] C := by
      rw [Function.iterate_add_apply]
    rw [hE]
    funext x z
    simp only [Pi.add_apply]
    ring_nf
    exact add_self _

/-- `Eop^[3 * 2^a]` expanded: four taps. -/
theorem Epow_three (a : Nat) (C : Par) (x : ZMod 5) (z : ZMod 64) :
    Eop^[3 * 2 ^ a] C x z
      = C (x - 3 * ((2 ^ a : Nat) : ZMod 5)) z
        + C (x - ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
        + C (x + ((2 ^ a : Nat) : ZMod 5)) (z - 2 * ((2 ^ a : Nat) : ZMod 64))
        + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) (z - 3 * ((2 ^ a : Nat) : ZMod 64)) := by
  have h3 : 3 * 2 ^ a = 2 ^ a + 2 ^ (a + 1) := by ring
  rw [h3, Function.iterate_add_apply, Epow, Epow, Epow]
  have h5 : ((2 ^ (a + 1) : Nat) : ZMod 5) = 2 * ((2 ^ a : Nat) : ZMod 5) := by
    push_cast
    ring
  have h64 : ((2 ^ (a + 1) : Nat) : ZMod 64) = 2 * ((2 ^ a : Nat) : ZMod 64) := by
    push_cast
    ring
  rw [h5, h64]
  ring_nf

/-- Cube of the dyadic block `B = Mop^[2^a]`:
`B^[3] C = C + Eop^[2^a] C + Eop^[2^(a+1)] C + Eop^[3 * 2^a] C`. -/
theorem Bcube (a : Nat) (C : Par) :
    (Mop^[2 ^ a])^[3] C
      = C + Eop^[2 ^ a] C + Eop^[2 ^ (a + 1)] C + Eop^[3 * 2 ^ a] C := by
  have hB : ∀ D : Par, Mop^[2 ^ a] D = D + Eop^[2 ^ a] D :=
    fun D => Mpow_eq a D
  have h2 : (Mop^[2 ^ a])^[2] C = C + Eop^[2 ^ (a + 1)] C := by
    have : (Mop^[2 ^ a])^[2] = Mop^[2 ^ (a + 1)] := by
      rw [← Function.iterate_mul]
      congr 1
      ring
    rw [this, Mpow_eq]
  show (Mop^[2 ^ a])^[2 + 1] C = _
  rw [Function.iterate_succ_apply, h2,
    iterate_add_of_add Mop_add, hB, hB]
  have hE : Eop^[2 ^ a] (Eop^[2 ^ (a + 1)] C) = Eop^[3 * 2 ^ a] C := by
    rw [← Function.iterate_add_apply]
    congr 2
    ring
  rw [hE]
  funext x z
  simp only [Pi.add_apply]
  ring

/-- If `C` is `2^a`-periodic in `z`, the dyadic block cubed fixes it:
the three correction terms cancel in pairs. -/
theorem Bcube_fixed_of_periodic (a : Nat) (C : Par)
    (hper : ∀ x t z, C x (z + t * ((2 ^ a : Nat) : ZMod 64)) = C x z) :
    (Mop^[2 ^ a])^[3] C = C := by
  rw [Bcube]
  funext x z
  simp only [Pi.add_apply]
  rw [Epow, Epow, Epow_three]
  have hp1 : ∀ y : ZMod 5, C y (z - ((2 ^ a : Nat) : ZMod 64)) = C y z := by
    intro y
    have := hper y (-1) z
    rwa [neg_one_mul] at this
  have hp2 : ∀ y : ZMod 5, C y (z - 2 * ((2 ^ a : Nat) : ZMod 64)) = C y z := by
    intro y
    have := hper y (-2) z
    rwa [show (-2 : ZMod 64) * ((2 ^ a : Nat) : ZMod 64)
      = - (2 * ((2 ^ a : Nat) : ZMod 64)) by ring, ← sub_eq_add_neg] at this
  have hp3 : ∀ y : ZMod 5, C y (z - 3 * ((2 ^ a : Nat) : ZMod 64)) = C y z := by
    intro y
    have := hper y (-3) z
    rwa [show (-3 : ZMod 64) * ((2 ^ a : Nat) : ZMod 64)
      = - (3 * ((2 ^ a : Nat) : ZMod 64)) by ring, ← sub_eq_add_neg] at this
  have h5 : ((2 ^ (a + 1) : Nat) : ZMod 5) = 2 * ((2 ^ a : Nat) : ZMod 5) := by
    push_cast
    ring
  have h64 : ((2 ^ (a + 1) : Nat) : ZMod 64) = 2 * ((2 ^ a : Nat) : ZMod 64) := by
    push_cast
    ring
  rw [h5, h64, hp1, hp1, hp1, hp2, hp2, hp3]
  ring_nf

/-- Theta on parities has period dividing 192. -/
theorem Mpow192 (C : Par) : Mop^[192] C = C := by
  have h : Mop^[192] C = (Mop^[2 ^ 6])^[3] C := by
    rw [← Function.iterate_mul]
  rw [h]
  apply Bcube_fixed_of_periodic
  intro x t z
  have h64 : ((2 ^ 6 : Nat) : ZMod 64) = 0 := by decide
  rw [h64, mul_zero, add_zero]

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
