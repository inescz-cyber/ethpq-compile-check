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
  simp [K.add]

theorem K_add_comm (a b : K) : a + b = b + a := by
  show (⟨a.lane ^^^ b.lane⟩ : K) = ⟨b.lane ^^^ a.lane⟩
  rw [UInt64.xor_comm]

theorem K_add_assoc (a b c : K) : a + b + c = a + (b + c) := by
  show (⟨(a.lane ^^^ b.lane) ^^^ c.lane⟩ : K) = ⟨a.lane ^^^ (b.lane ^^^ c.lane)⟩
  rw [UInt64.xor_assoc]

theorem K_zero_add (a : K) : (0 : K) + a = a := by
  cases a; rfl

theorem K_add_zero (a : K) : a + (0 : K) = a := by
  cases a; simp [K.add]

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
  rw [clmul_zero_left]
  simp [K.reduce, K.tailLow, K.tailHigh]

theorem K_mul_zero (a : K) : a * (0 : K) = 0 := by
  show K.mul a 0 = 0
  unfold K.mul
  rw [clmul_zero_right]
  simp [K.reduce, K.tailLow, K.tailHigh]

theorem K_one_mul (a : K) : (1 : K) * a = a := by
  cases a with
  | ofLane lane =>
    show K.mul 1 ⟨lane⟩ = ⟨lane⟩
    unfold K.mul
    have step : K.clmul 64 1 0 lane 0 0 = (0, lane) := by
      unfold K.clmul
      rw [clmul_zero_left]
      simp
    rw [step]
    simp [K.reduce, K.tailLow, K.tailHigh]

theorem E_zero_mul (x : E) : (0 : E) * x = 0 := by
  apply E_ext <;> simp [E.mul, K_zero_mul, K_add_zero, K_zero_add]

theorem E_mul_zero (x : E) : x * (0 : E) = 0 := by
  apply E_ext <;> simp [E.mul, K_mul_zero, K_add_zero, K_zero_add]

theorem E_one_mul (x : E) : (1 : E) * x = x := by
  apply E_ext <;> simp [E.mul, K_one_mul, K_zero_mul, K_add_zero, K_zero_add]

theorem foldl_add_zeros (l : List E) (acc : E) (h : ∀ x ∈ l, x = 0) :
    l.foldl (· + ·) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp), E_add_zero]
    exact ih acc (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem sumE_replicate_zero (k : Nat) : sumE (List.replicate k (0 : E)) = 0 :=
  foldl_add_zeros _ _ (by simp)

theorem foldl_mul_ones (l : List E) (h : ∀ x ∈ l, x = 1) :
    l.foldl (· * ·) 1 = 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp), E_one_mul]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem prodE_replicate_one (k : Nat) : prodE (List.replicate k (1 : E)) = 1 :=
  foldl_mul_ones _ (by simp)

theorem prodE_replicate_zero_succ (k : Nat) :
    prodE (List.replicate (k + 1) (0 : E)) = 0 := by
  show prodE (0 :: List.replicate k 0) = 0
  unfold prodE
  simp only [List.foldl_cons]
  rw [show (1 : E) * 0 = 0 from E_mul_zero 1]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    rw [E_zero_mul]
    exact ih

theorem foldr_poly_zeros (c : E) (k : Nat) :
    (List.replicate k (0 : E)).foldr (fun coeff acc => acc * c + coeff) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.foldr_cons, ih, E_zero_mul, E_add_zero]

theorem polyEval_cons_zeros (a c : E) (k : Nat) :
    polyEval (a :: List.replicate k 0) c = a := by
  unfold polyEval
  simp only [List.foldr_cons, foldr_poly_zeros, E_zero_mul, E_zero_add]

theorem polyEval_001 (c : E) : polyEval [0, 0, 1] c = c * c := by
  unfold polyEval
  simp [E_zero_mul, E_zero_add, E_add_zero, E_one_mul]

theorem foldPairs_replicate (r v : E) (hv : v = 0 ∨ v = 1) (k : Nat) :
    foldPairs r (List.replicate (2 * k) v) = List.replicate k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlen : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hlen]
    show foldPairs r (v :: v :: List.replicate (2 * k) v) = v :: List.replicate k v
    unfold foldPairs
    rw [ih]
    congr 1
    rcases hv with rfl | rfl
    · simp [E_zero_mul, E_add_zero]
    · rw [E_one_mul, E_one_mul, ← E_add_assoc, E_add_self, E_add_zero]

theorem multilinearEval_replicate (point : List E) (v : E) (hv : v = 0 ∨ v = 1) :
    multilinearEval (List.replicate (2 ^ point.length) v) point = v := by
  induction point with
  | nil => rfl
  | cons r point ih =>
    have hlen : (2 : Nat) ^ (r :: point).length = 2 * 2 ^ point.length := by
      simp [pow_succ]; omega
    unfold multilinearEval at ih ⊢
    simp only [List.length_cons] at hlen
    rw [hlen]
    show ((r :: point).foldl (fun cur x => foldPairs x cur)
        (List.replicate (2 * 2 ^ point.length) v)).headD 0 = v
    simp only [List.foldl_cons]
    rw [foldPairs_replicate r v hv]
    exact ih


/-! ## The concrete layout the announced sizes give -/

theorem guestBytecode_length : guestBytecode.length = 2 ^ 23 := by
  unfold guestBytecode bytecodeWords Guest.guestProgram
  simp [List.length_flatMap, List.length_map]

theorem bytecodeVars_eq : bytecodeVars = 23 := by
  unfold bytecodeVars
  rw [guestBytecode_length]
  decide

/-- The layout `buildLayout` gives the announced sizes: log-memory `1`, every table
row count `0`, so the table log-heights are the floors. -/
def layout0 : Layout :=
  ⟨1, 19, guestBytecode,
    (busBlocks [0, 0, 0, 0, 0, 9] [0, 0, 0, 0, 0, 0]).1,
    (busBlocks [0, 0, 0, 0, 0, 9] [0, 0, 0, 0, 0, 0]).2.1,
    (busBlocks [0, 0, 0, 0, 0, 9] [0, 0, 0, 0, 0, 0]).2.2,
    (placementsOf (columnKappas 1 19 [0, 0, 0, 0, 0, 9])).1,
    (placementsOf (columnKappas 1 19 [0, 0, 0, 0, 0, 9])).2.1,
    (placementsOf (columnKappas 1 19 [0, 0, 0, 0, 0, 9])).2.2,
    [0, 0, 0, 0, 0, 9]⟩

theorem buildLayout_eq : buildLayout guestBytecode 1 [0, 0, 0, 0, 0, 0] = some layout0 := by
  unfold buildLayout layout0
  rw [guestBytecode_length]
  rfl

theorem layout0_logMemory : layout0.logMemory = 1 := rfl
theorem layout0_logBytecode : layout0.logBytecode = 19 := rfl
theorem layout0_tableLogHeights : layout0.tableLogHeights = [0, 0, 0, 0, 0, 9] := rfl

set_option maxHeartbeats 4000000 in
theorem layout0_stackLog_window :
    Whir.minLogStack ≤ layout0.stackLog ∧ layout0.stackLog ≤ Whir.maxLogStack := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem layout0_ladder_ne :
    ∃ level rest, Whir.ladder layout0.stackLog 1 = some (level :: rest) := by
  have h1 : Whir.ladder layout0.stackLog 1 ≠ none := by decide +kernel
  have h2 : Whir.ladder layout0.stackLog 1 ≠ some [] := by decide +kernel
  cases h : Whir.ladder layout0.stackLog 1 with
  | none => exact absurd h h1
  | some config =>
    cases config with
    | nil => exact absurd h h2
    | cons level rest => exact ⟨level, rest, h⟩

/-- The push bus depth of `layout0`: the GKR walk's depth. -/
def depth0 : Nat := (busLayout [0, layout0.logMemory, layout0.logBytecode] layout0.push).depth

set_option maxHeartbeats 4000000 in
theorem depth0_eq : depth0 = 20 := by
  decide +kernel


end Aux
