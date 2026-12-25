import Spec.Aggregate
import Security.GuestSoundness

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

/-! ## Field arithmetic facts (characteristic two, limbwise) -/

theorem E_ext {x y : E} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x; cases y; simp_all

theorem K_add_self (a : K) : a + a = 0 := by
  show (⟨a.lane ^^^ a.lane⟩ : K) = 0
  rw [UInt64.xor_self]
  rfl

theorem K_add_comm (a b : K) : a + b = b + a := by
  show (⟨a.lane ^^^ b.lane⟩ : K) = ⟨b.lane ^^^ a.lane⟩
  rw [UInt64.xor_comm]

theorem K_add_assoc (a b c : K) : a + b + c = a + (b + c) := by
  show (⟨(a.lane ^^^ b.lane) ^^^ c.lane⟩ : K) = ⟨a.lane ^^^ (b.lane ^^^ c.lane)⟩
  rw [UInt64.xor_assoc]

theorem K_zero_add (a : K) : (0 : K) + a = a := by
  cases a
  show (⟨(0 : UInt64) ^^^ _⟩ : K) = _
  simp

theorem K_add_zero (a : K) : a + (0 : K) = a := by
  cases a
  show (⟨_ ^^^ (0 : UInt64)⟩ : K) = _
  simp

theorem E_add_self (x : E) : x + x = 0 :=
  E_ext (K_add_self _) (K_add_self _) (K_add_self _)

theorem E_add_comm (x y : E) : x + y = y + x :=
  E_ext (K_add_comm _ _) (K_add_comm _ _) (K_add_comm _ _)

theorem E_add_assoc (x y z : E) : x + y + z = x + (y + z) :=
  E_ext (K_add_assoc _ _ _) (K_add_assoc _ _ _) (K_add_assoc _ _ _)

theorem E_zero_add (x : E) : (0 : E) + x = x :=
  E_ext (K_zero_add _) (K_zero_add _) (K_zero_add _)

theorem E_add_zero (x : E) : x + (0 : E) = x :=
  E_ext (K_add_zero _) (K_add_zero _) (K_add_zero _)

theorem clmul_zero_left (n : Nat) (bhi blo hi lo : UInt64) :
    K.clmul n 0 bhi blo hi lo = (hi, lo) := by
  induction n generalizing bhi blo hi lo with
  | zero => rfl
  | succ n ih =>
    unfold K.clmul
    simp [ih]

theorem clmul_zero_right (n : Nat) (a hi lo : UInt64) :
    K.clmul n a 0 0 hi lo = (hi, lo) := by
  induction n generalizing a hi lo with
  | zero => rfl
  | succ n ih =>
    unfold K.clmul
    simp [ih]

theorem K_zero_mul (a : K) : (0 : K) * a = 0 := by
  show K.mul 0 a = 0
  unfold K.mul
  rw [show (0 : K).lane = 0 from rfl, clmul_zero_left]
  rfl

theorem K_mul_zero (a : K) : a * (0 : K) = 0 := by
  show K.mul a 0 = 0
  unfold K.mul
  rw [show (0 : K).lane = 0 from rfl, clmul_zero_right]
  rfl

theorem K_one_mul (a : K) : (1 : K) * a = a := by
  cases a with
  | ofLane lane =>
    show K.mul 1 ⟨lane⟩ = ⟨lane⟩
    unfold K.mul
    have step : K.clmul 64 1 0 lane 0 0 = (0, lane) := by
      unfold K.clmul
      rw [show ((1 : UInt64) >>> 1) = 0 from by decide, clmul_zero_left]
      simp
    rw [show (1 : K).lane = 1 from rfl, show (⟨lane⟩ : K).lane = lane from rfl, step]
    show (⟨K.reduce 0 lane⟩ : K) = ⟨lane⟩
    unfold K.reduce K.tailLow K.tailHigh
    simp

theorem E_zero_mul (x : E) : (0 : E) * x = 0 := by
  show E.mul 0 x = 0
  apply E_ext <;> simp [E.mul, show (0 : E).c0 = (0 : K) from rfl,
    show (0 : E).c1 = (0 : K) from rfl, show (0 : E).c2 = (0 : K) from rfl,
    K_zero_mul, K_add_zero, K_zero_add]

theorem E_mul_zero (x : E) : x * (0 : E) = 0 := by
  show E.mul x 0 = 0
  apply E_ext <;> simp [E.mul, show (0 : E).c0 = (0 : K) from rfl,
    show (0 : E).c1 = (0 : K) from rfl, show (0 : E).c2 = (0 : K) from rfl,
    K_mul_zero, K_add_zero, K_zero_add]

theorem E_one_mul (x : E) : (1 : E) * x = x := by
  show E.mul 1 x = x
  apply E_ext <;> simp [E.mul, show (1 : E).c0 = (1 : K) from rfl,
    show (1 : E).c1 = (0 : K) from rfl, show (1 : E).c2 = (0 : K) from rfl,
    K_one_mul, K_zero_mul, K_add_zero, K_zero_add]

theorem foldl_add_zeros (l : List E) (acc : E) (h : ∀ x ∈ l, x = 0) :
    l.foldl (· + ·) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]

end Aux
