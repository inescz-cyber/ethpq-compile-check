import Spec.Aggregate
import Security.GuestSoundness

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Aux

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate

/-! ## Field arithmetic facts (characteristic two, limbwise) -/

#eval IO.eprintln "STAGE E_ext"
theorem E_ext {x y : E} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x; cases y; simp_all

#eval IO.eprintln "STAGE K_add_self"
theorem K_add_self (a : K) : a + a = 0 := by
  show (⟨a.lane ^^^ a.lane⟩ : K) = 0
  rw [UInt64.xor_self]
  rfl

#eval IO.eprintln "STAGE K_add_comm"
theorem K_add_comm (a b : K) : a + b = b + a := by
  show (⟨a.lane ^^^ b.lane⟩ : K) = ⟨b.lane ^^^ a.lane⟩
  rw [UInt64.xor_comm]

#eval IO.eprintln "STAGE K_add_assoc"
theorem K_add_assoc (a b c : K) : a + b + c = a + (b + c) := by
  show (⟨(a.lane ^^^ b.lane) ^^^ c.lane⟩ : K) = ⟨a.lane ^^^ (b.lane ^^^ c.lane)⟩
  rw [UInt64.xor_assoc]

#eval IO.eprintln "STAGE K_zero_add"
theorem K_zero_add (a : K) : (0 : K) + a = a := by
  cases a
  show (⟨(0 : UInt64) ^^^ _⟩ : K) = _
  simp

#eval IO.eprintln "STAGE K_add_zero"
theorem K_add_zero (a : K) : a + (0 : K) = a := by
  cases a
  show (⟨_ ^^^ (0 : UInt64)⟩ : K) = _
  simp

#eval IO.eprintln "STAGE E_add_self"
theorem E_add_self (x : E) : x + x = 0 :=
  E_ext (K_add_self _) (K_add_self _) (K_add_self _)

#eval IO.eprintln "STAGE E_add_comm"
theorem E_add_comm (x y : E) : x + y = y + x :=
  E_ext (K_add_comm _ _) (K_add_comm _ _) (K_add_comm _ _)

#eval IO.eprintln "STAGE E_add_assoc"
theorem E_add_assoc (x y z : E) : x + y + z = x + (y + z) :=
  E_ext (K_add_assoc _ _ _) (K_add_assoc _ _ _) (K_add_assoc _ _ _)

#eval IO.eprintln "STAGE E_zero_add"
theorem E_zero_add (x : E) : (0 : E) + x = x :=
  E_ext (K_zero_add _) (K_zero_add _) (K_zero_add _)

#eval IO.eprintln "STAGE E_add_zero"
theorem E_add_zero (x : E) : x + (0 : E) = x :=
  E_ext (K_add_zero _) (K_add_zero _) (K_add_zero _)

#eval IO.eprintln "STAGE clmul_zero_left"
theorem clmul_zero_left (n : Nat) (bhi blo hi lo : UInt64) :
    K.clmul n 0 bhi blo hi lo = (hi, lo) := by
  induction n generalizing bhi blo hi lo with
  | zero => rfl
  | succ n ih =>
    unfold K.clmul
    simp [ih]

#eval IO.eprintln "STAGE clmul_zero_right"
theorem clmul_zero_right (n : Nat) (a hi lo : UInt64) :
    K.clmul n a 0 0 hi lo = (hi, lo) := by
  induction n generalizing a hi lo with
  | zero => rfl
  | succ n ih =>
    unfold K.clmul
    simp [ih]

#eval IO.eprintln "STAGE K_zero_mul"
theorem K_zero_mul (a : K) : (0 : K) * a = 0 := by
  show K.mul 0 a = 0
  unfold K.mul
  rw [show (0 : K).lane = 0 from rfl, clmul_zero_left]
  rfl

#eval IO.eprintln "STAGE K_mul_zero"
theorem K_mul_zero (a : K) : a * (0 : K) = 0 := by
  show K.mul a 0 = 0
  unfold K.mul
  rw [show (0 : K).lane = 0 from rfl, clmul_zero_right]
  rfl

#eval IO.eprintln "STAGE K_one_mul"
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

#eval IO.eprintln "STAGE E_zero_mul"
theorem E_zero_mul (x : E) : (0 : E) * x = 0 := by
  show E.mul 0 x = 0
  apply E_ext <;> simp [E.mul, show (0 : E).c0 = (0 : K) from rfl,
    show (0 : E).c1 = (0 : K) from rfl, show (0 : E).c2 = (0 : K) from rfl,
    K_zero_mul, K_add_zero, K_zero_add]

#eval IO.eprintln "STAGE E_mul_zero"
theorem E_mul_zero (x : E) : x * (0 : E) = 0 := by
  show E.mul x 0 = 0
  apply E_ext <;> simp [E.mul, show (0 : E).c0 = (0 : K) from rfl,
    show (0 : E).c1 = (0 : K) from rfl, show (0 : E).c2 = (0 : K) from rfl,
    K_mul_zero, K_add_zero, K_zero_add]

#eval IO.eprintln "STAGE E_one_mul"
theorem E_one_mul (x : E) : (1 : E) * x = x := by
  show E.mul 1 x = x
  apply E_ext <;> simp [E.mul, show (1 : E).c0 = (1 : K) from rfl,
    show (1 : E).c1 = (0 : K) from rfl, show (1 : E).c2 = (0 : K) from rfl,
    K_one_mul, K_zero_mul, K_add_zero, K_zero_add]

#eval IO.eprintln "STAGE foldl_add_zeros"
theorem foldl_add_zeros (l : List E) (acc : E) (h : ∀ x ∈ l, x = 0) :
    l.foldl (· + ·) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp), E_add_zero]
    exact ih acc (fun y hy => h y (List.mem_cons_of_mem x hy))

#eval IO.eprintln "STAGE sumE_replicate_zero"
theorem sumE_replicate_zero (k : Nat) : sumE (List.replicate k (0 : E)) = 0 :=
  foldl_add_zeros _ _ (by simp)

#eval IO.eprintln "STAGE foldl_mul_ones"
theorem foldl_mul_ones (l : List E) (h : ∀ x ∈ l, x = 1) :
    l.foldl (· * ·) 1 = 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp), E_one_mul]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

#eval IO.eprintln "STAGE prodE_replicate_one"
theorem prodE_replicate_one (k : Nat) : prodE (List.replicate k (1 : E)) = 1 :=
  foldl_mul_ones _ (by simp)

#eval IO.eprintln "STAGE prodE_replicate_zero_succ"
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

#eval IO.eprintln "STAGE foldr_poly_zeros"
theorem foldr_poly_zeros (c : E) (k : Nat) :
    (List.replicate k (0 : E)).foldr (fun coeff acc => acc * c + coeff) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.foldr_cons, ih, E_zero_mul, E_add_zero]

#eval IO.eprintln "STAGE polyEval_cons_zeros"
theorem polyEval_cons_zeros (a c : E) (k : Nat) :
    polyEval (a :: List.replicate k 0) c = a := by
  unfold polyEval
  simp only [List.foldr_cons, foldr_poly_zeros, E_zero_mul, E_zero_add]

#eval IO.eprintln "STAGE polyEval_001"
theorem polyEval_001 (c : E) : polyEval [0, 0, 1] c = c * c := by
  unfold polyEval
  simp [E_zero_mul, E_zero_add, E_add_zero, E_one_mul]

#eval IO.eprintln "STAGE foldPairs_replicate"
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
    · rw [E_one_mul, E_one_mul, E_add_assoc, E_add_self, E_add_zero]

#eval IO.eprintln "STAGE multilinearEval_replicate"
theorem multilinearEval_replicate (point : List E) (v : E) (hv : v = 0 ∨ v = 1) :
    multilinearEval (List.replicate (2 ^ point.length) v) point = v := by
  induction point with
  | nil => rfl
  | cons r point ih =>
    have hlen : (2 : Nat) ^ (r :: point).length = 2 * 2 ^ point.length := by
      simp only [List.length_cons, Nat.pow_succ]
      omega
    unfold multilinearEval at ih ⊢
    rw [hlen]
    show ((r :: point).foldl (fun cur x => foldPairs x cur)
        (List.replicate (2 * 2 ^ point.length) v)).headD 0 = v
    simp only [List.foldl_cons]
    rw [foldPairs_replicate r v hv]
    exact ih


/-! ## The concrete layout the announced sizes give -/

#eval IO.eprintln "STAGE sum_map_const_nat"
theorem sum_map_const_nat {α : Type} (l : List α) (k : Nat) :
    (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

#eval IO.eprintln "STAGE replicate_add_nat"
theorem replicate_add_nat {α : Type} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih => simp only [Nat.succ_add, List.replicate_succ, ih, List.cons_append]

#eval IO.eprintln "STAGE sum_replicate_nat"
theorem sum_replicate_nat (n k : Nat) : (List.replicate n k).sum = n * k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]
    omega

#eval IO.eprintln "STAGE map_const_replicate"
theorem map_const_replicate {α : Type} (l : List α) (k : Nat) :
    l.map (fun _ => k) = List.replicate l.length k := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.length_cons, ih, List.replicate_succ]

#eval IO.eprintln "STAGE bytecodeWords_length"
theorem bytecodeWords_length (program : LeanIsaProgram) :
    (bytecodeWords program).length = 16 * 2 ^ program.logSize := by
  unfold bytecodeWords
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange]
  show ((List.finRange 16).map fun _ => 2 ^ program.logSize).sum =
    16 * 2 ^ program.logSize
  rw [sum_map_const_nat, List.length_finRange]

#eval IO.eprintln "STAGE guestBytecode_length"
theorem guestBytecode_length : guestBytecode.length = 2 ^ 23 := by
  unfold guestBytecode
  rw [bytecodeWords_length, show Guest.guestProgram.logSize = 19 from rfl]

#eval IO.eprintln "STAGE bytecodeVars_eq"
theorem bytecodeVars_eq : bytecodeVars = 23 := by
  unfold bytecodeVars
  rw [guestBytecode_length]
  decide

/-- The table log-heights `buildLayout` computes from row counts `0`: the floors. -/
#eval IO.eprintln "STAGE heights0"
def heights0 : List Nat :=
  List.zipWith (fun rows floor => max (log2Ceil rows) floor) [0, 0, 0, 0, 0, 0]
    tableLogFloors

/-- The layout `buildLayout` gives the announced sizes: log-memory `1`, every table
row count `0`, so the table log-heights are the floors. -/
#eval IO.eprintln "STAGE layout0"
def layout0 : Layout :=
  (buildLayout guestBytecode 1 [0, 0, 0, 0, 0, 0]).getD ⟨0, 0, [], [], [], [], [], 0, 0, []⟩

#eval IO.eprintln "STAGE tables_length"
theorem tables_length : tables.length = 6 := rfl

#eval IO.eprintln "STAGE log2Strict_pow23"
theorem log2Strict_pow23 : log2Strict (2 ^ 23) = some 23 := by decide

#eval IO.eprintln "STAGE buildLayout_some_of"
theorem buildLayout_some_of {bytecode : List K} {logMemory logLength : Nat}
    {rows : List Nat}
    (hlog : log2Strict bytecode.length = some logLength)
    (hcond : busBits ≤ logLength ∧ minLogMem ≤ logMemory ∧
      logMemory ≤ maxLogMem ∧ rows.all (· ≤ 2 ^ 30) = true ∧
      logLength - busBits ≤ 30 ∧ rows.length = tables.length) :
    ∃ layout, buildLayout bytecode logMemory rows = some layout ∧
      layout = (⟨logMemory, logLength - busBits, bytecode,
        (busBlocks (List.zipWith (fun r floor => max (log2Ceil r) floor) rows
          tableLogFloors) rows).1,
        (busBlocks (List.zipWith (fun r floor => max (log2Ceil r) floor) rows
          tableLogFloors) rows).2.1,
        (busBlocks (List.zipWith (fun r floor => max (log2Ceil r) floor) rows
          tableLogFloors) rows).2.2,
        (placementsOf (columnKappas logMemory (logLength - busBits)
          (List.zipWith (fun r floor => max (log2Ceil r) floor) rows
            tableLogFloors))).1,
        (placementsOf (columnKappas logMemory (logLength - busBits)
          (List.zipWith (fun r floor => max (log2Ceil r) floor) rows
            tableLogFloors))).2.1,
        (placementsOf (columnKappas logMemory (logLength - busBits)
          (List.zipWith (fun r floor => max (log2Ceil r) floor) rows
            tableLogFloors))).2.2,
        List.zipWith (fun r floor => max (log2Ceil r) floor) rows
          tableLogFloors⟩ : Layout) := by
  unfold buildLayout
  rw [hlog]
  simp only [Id, Bind.bind, Functor.map, pure]
  rw [if_pos hcond]
  generalize busBlocks (List.zipWith (fun r floor => max (log2Ceil r) floor) rows
      tableLogFloors) rows = blocks
  generalize placementsOf (columnKappas logMemory (logLength - busBits)
      (List.zipWith (fun r floor => max (log2Ceil r) floor) rows
        tableLogFloors)) = placements
  cases blocks with
  | mk push rest =>
    cases rest with
    | mk pull count =>
      cases placements with
      | mk placed rest2 =>
        cases rest2 with
        | mk stackLog stackLanes =>
          exact ⟨⟨logMemory, logLength - busBits, bytecode, push, pull, count,
            placed, stackLog, stackLanes,
            List.zipWith (fun r floor => max (log2Ceil r) floor) rows
              tableLogFloors⟩, rfl, rfl⟩

#eval IO.eprintln "STAGE buildLayout_isSome"
theorem buildLayout_isSome :
    (buildLayout guestBytecode 1 [0, 0, 0, 0, 0, 0]).isSome = true := by
  obtain ⟨layout, h, -⟩ := buildLayout_some_of
    (bytecode := guestBytecode) (logMemory := 1) (logLength := 23)
    (rows := [0, 0, 0, 0, 0, 0])
    (by rw [guestBytecode_length]; exact log2Strict_pow23)
    ⟨by decide, by decide, by decide, by decide, by decide, tables_length.symm⟩
  rw [h]
  rfl

#eval IO.eprintln "STAGE buildLayout_eq"
theorem buildLayout_eq : buildLayout guestBytecode 1 [0, 0, 0, 0, 0, 0] = some layout0 := by
  unfold layout0
  cases h : buildLayout guestBytecode 1 [0, 0, 0, 0, 0, 0] with
  | none =>
    have his := buildLayout_isSome
    rw [h] at his
    exact absurd his (by decide)
  | some layout => simp [h]

#eval IO.eprintln "STAGE layout0_fields"
set_option maxRecDepth 100000 in
theorem layout0_fields : layout0 = (⟨1, 23 - busBits, guestBytecode,
      (busBlocks (List.zipWith (fun r floor => max (log2Ceil r) floor)
        [0, 0, 0, 0, 0, 0] tableLogFloors) [0, 0, 0, 0, 0, 0]).1,
      (busBlocks (List.zipWith (fun r floor => max (log2Ceil r) floor)
        [0, 0, 0, 0, 0, 0] tableLogFloors) [0, 0, 0, 0, 0, 0]).2.1,
      (busBlocks (List.zipWith (fun r floor => max (log2Ceil r) floor)
        [0, 0, 0, 0, 0, 0] tableLogFloors) [0, 0, 0, 0, 0, 0]).2.2,
      (placementsOf (columnKappas 1 (23 - busBits)
        (List.zipWith (fun r floor => max (log2Ceil r) floor)
          [0, 0, 0, 0, 0, 0] tableLogFloors))).1,
      (placementsOf (columnKappas 1 (23 - busBits)
        (List.zipWith (fun r floor => max (log2Ceil r) floor)
          [0, 0, 0, 0, 0, 0] tableLogFloors))).2.1,
      (placementsOf (columnKappas 1 (23 - busBits)
        (List.zipWith (fun r floor => max (log2Ceil r) floor)
          [0, 0, 0, 0, 0, 0] tableLogFloors))).2.2,
      List.zipWith (fun r floor => max (log2Ceil r) floor)
        [0, 0, 0, 0, 0, 0] tableLogFloors⟩ : Layout) := by
  obtain ⟨layout, h, hfields⟩ := buildLayout_some_of
    (bytecode := guestBytecode) (logMemory := 1) (logLength := 23)
    (rows := [0, 0, 0, 0, 0, 0])
    (by rw [guestBytecode_length]; exact log2Strict_pow23)
    ⟨by decide, by decide, by decide, by decide, by decide, tables_length.symm⟩
  rw [buildLayout_eq] at h
  have h' := Option.some.inj h
  subst hfields
  rw [h']
#eval IO.eprintln "STAGE layout0_logMemory"
theorem layout0_logMemory : layout0.logMemory = 1 := by
  rw [layout0_fields]
#eval IO.eprintln "STAGE layout0_logBytecode"
theorem layout0_logBytecode : layout0.logBytecode = 19 := by
  rw [layout0_fields]
  decide
#eval IO.eprintln "STAGE layout0_tableLogHeights"
theorem layout0_tableLogHeights : layout0.tableLogHeights = [0, 0, 0, 0, 0, 9] := by
  rw [layout0_fields]
  rfl

/-- `stackOffsets`' depth is the log-ceiling of the total placed size: the placement
order is a permutation, so the placed total is the sum of `2 ^ size`. -/
#eval IO.eprintln "STAGE foldl_placed_snd"
theorem foldl_placed_snd (sizes order : List Nat) (init : List Nat) (total : Nat) :
    (order.foldl (fun (acc : List Nat × Nat) i =>
      (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)) (init, total)).2 =
      total + (order.map fun i => 2 ^ sizes.getD i 0).sum := by
  induction order generalizing init total with
  | nil => simp
  | cons i order ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

#eval IO.eprintln "STAGE map_succ_range_append"
theorem map_succ_range_append (n : Nat) :
    (List.range n).map Nat.succ ++ [n + 1] =
      1 :: (List.range n).map (Nat.succ ∘ Nat.succ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, List.map_append]
    have h := congrArg (· ++ [n + 1 + 1]) ih
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    exact h

#eval IO.eprintln "STAGE range_succ_map"
theorem range_succ_map (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, ih]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_map]
    rw [map_succ_range_append]
#eval IO.eprintln "STAGE sum_pow_getD_range"
theorem sum_pow_getD_range (sizes : List Nat) :
    ((List.range sizes.length).map fun i => 2 ^ sizes.getD i 0).sum =
      (sizes.map fun s => 2 ^ s).sum := by
  induction sizes with
  | nil => rfl
  | cons s sizes ih =>
    simp only [List.length_cons, range_succ_map, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]
#eval IO.eprintln "STAGE perm_sum_eq"
theorem perm_sum_eq {l₁ l₂ : List Nat} (h : List.Perm l₁ l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [Nat.add_comm, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

#eval IO.eprintln "STAGE stackOffsets_snd"
theorem stackOffsets_snd (sizes : List Nat) :
    (stackOffsets sizes).2 = log2Ceil (sizes.map fun s => 2 ^ s).sum := by
  unfold stackOffsets
  show log2Ceil (((List.range sizes.length).mergeSort fun i j =>
      decide (sizes.getD j 0 < sizes.getD i 0) ||
        (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j))).foldl
      (fun (acc : List Nat × Nat) i =>
        (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0))
      (List.replicate sizes.length 0, 0)).2 =
    log2Ceil (sizes.map fun s => 2 ^ s).sum
  rw [foldl_placed_snd]
  congr 1
  simp only [Nat.zero_add]
  have hperm := (List.mergeSort_perm (List.range sizes.length)
    (fun i j => decide (sizes.getD j 0 < sizes.getD i 0) ||
      (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j)))).map
    (fun i => 2 ^ sizes.getD i 0)
  rw [perm_sum_eq hperm, sum_pow_getD_range]

#eval IO.eprintln "STAGE layout0_stackLog"
theorem layout0_stackLog : layout0.stackLog = 20 := by
  have hsum : (((List.range (columnKappas 1 (23 - busBits) (List.zipWith (fun r floor => max (log2Ceil r) floor) [0, 0, 0, 0, 0, 0] tableLogFloors)).length).filter fun c =>
        (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns).map
      fun c => 2 ^ (columnKappas 1 (23 - busBits) (List.zipWith (fun r floor => max (log2Ceil r) floor) [0, 0, 0, 0, 0, 0] tableLogFloors)).getD c 0).sum = 575051 := by
    decide +kernel
  rw [layout0_fields]
  show (placementsOf (columnKappas 1 (23 - busBits) (List.zipWith (fun r floor => max (log2Ceil r) floor) [0, 0, 0, 0, 0, 0] tableLogFloors))).2.1 = 20
  show max Whir.minLogStack (stackOffsets
    (((List.range (columnKappas 1 (23 - busBits) (List.zipWith (fun r floor => max (log2Ceil r) floor) [0, 0, 0, 0, 0, 0] tableLogFloors)).length).filter fun c =>
      (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns).map
      fun c => (columnKappas 1 (23 - busBits) (List.zipWith (fun r floor => max (log2Ceil r) floor) [0, 0, 0, 0, 0, 0] tableLogFloors)).getD c 0)).2 = 20
  rw [stackOffsets_snd]
  simp only [List.map_map, Function.comp_def]
  rw [hsum]
  decide

#eval IO.eprintln "STAGE layout0_stackLog_window"
theorem layout0_stackLog_window :
    Whir.minLogStack ≤ layout0.stackLog ∧ layout0.stackLog ≤ Whir.maxLogStack := by
  rw [layout0_stackLog]
  decide

#eval IO.eprintln "STAGE layout0_ladder_ne"
theorem layout0_ladder_ne :
    ∃ level rest, Whir.ladder layout0.stackLog 1 = some (level :: rest) := by
  rw [layout0_stackLog]
  have h1 : Whir.ladder 20 1 ≠ none := by decide +kernel
  have h2 : Whir.ladder 20 1 ≠ some [] := by decide +kernel
  cases h : Whir.ladder 20 1 with
  | none => exact absurd h h1
  | some config =>
    cases config with
    | nil => exact absurd h h2
    | cons level rest => exact ⟨level, rest, rfl⟩

/-- The push bus depth of `layout0`: the GKR walk's depth. -/
#eval IO.eprintln "STAGE depth0"
def depth0 : Nat := (busLayout [0, layout0.logMemory, layout0.logBytecode] layout0.push).depth

#eval IO.eprintln "STAGE pair_push_length"
theorem pair_push_length (f : Flushes) (push pull : List Form) :
    (f.pair push pull).push.length = f.push.length + 1 := by
  simp [Flushes.pair]

#eval IO.eprintln "STAGE counted_push_length"
theorem counted_push_length (f : Flushes) (pre : List Form) (counter : Form)
    (count : Nat) (suffix : List Form) :
    (f.counted pre counter count suffix).push.length = f.push.length + 1 :=
  pair_push_length f _ _

#eval IO.eprintln "STAGE memory_push_length"
theorem memory_push_length (f : Flushes) (address : Form) (count : Nat)
    (values : List Form) :
    (f.memory address count values).push.length = f.push.length + 1 :=
  pair_push_length f _ _

#eval IO.eprintln "STAGE memoryIfAny_push_length"
theorem memoryIfAny_push_length (f : Flushes) (flags : List Nat) (address : Form)
    (count : Nat) (values : List Form) :
    (f.memoryIfAny flags address count values).push.length = f.push.length + 1 :=
  pair_push_length f _ _

#eval IO.eprintln "STAGE memoryCols_push_length"
theorem memoryCols_push_length (f : Flushes) (address : Form) (count : Nat)
    (columns : List Nat) :
    (f.memoryCols address count columns).push.length = f.push.length + 1 :=
  pair_push_length f _ _

#eval IO.eprintln "STAGE bytecode_push_length"
theorem bytecode_push_length (f : Flushes) (pc count opcode : Nat)
    (operands : List Form) :
    (f.bytecode pc count opcode operands).push.length = f.push.length + 1 :=
  pair_push_length f _ _

#eval IO.eprintln "STAGE stateStep_push_length"
theorem stateStep_push_length (f : Flushes) (pc fp : Nat) :
    (f.stateStep pc fp).push.length = f.push.length + 1 :=
  pair_push_length f _ _

#eval IO.eprintln "STAGE stateDerived_push_length"
theorem stateDerived_push_length (f : Flushes) (pc fp : Nat) (npc nfp : Form) :
    (f.stateDerived pc fp npc nfp).push.length = f.push.length + 1 :=
  pair_push_length f _ _

#eval IO.eprintln "STAGE foldl_push_length"
theorem foldl_push_length {α : Type} (step : Flushes → α → Flushes)
    (h : ∀ f a, (step f a).push.length = f.push.length + 1)
    (l : List α) (f : Flushes) :
    (l.foldl step f).push.length = f.push.length + l.length := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, h]
    omega

#eval IO.eprintln "STAGE flushesArith_push_length"
theorem flushesArith_push_length (opcode : Nat) (multiply : Bool) :
    (flushesArith opcode multiply).push.length = 5 := by
  unfold flushesArith
  simp [stateStep_push_length, bytecode_push_length, memoryCols_push_length,
    memory_push_length]

#eval IO.eprintln "STAGE flushesSet_push_length"
theorem flushesSet_push_length : flushesSet.push.length = 3 := by
  unfold flushesSet
  simp [stateStep_push_length, bytecode_push_length, memoryCols_push_length]

#eval IO.eprintln "STAGE flushesDeref_push_length"
theorem flushesDeref_push_length : flushesDeref.push.length = 5 := by
  unfold flushesDeref
  simp [stateStep_push_length, bytecode_push_length, memoryCols_push_length,
    memory_push_length]

#eval IO.eprintln "STAGE flushesJump_push_length"
theorem flushesJump_push_length : flushesJump.push.length = 5 := by
  unfold flushesJump
  simp [stateDerived_push_length, bytecode_push_length, memoryCols_push_length]

#eval IO.eprintln "STAGE flushesKeccak_push_length"
theorem flushesKeccak_push_length : flushesKeccak.push.length = 32 := by
  unfold flushesKeccak
  simp [stateStep_push_length, bytecode_push_length,
    foldl_push_length _ (fun f cell => memory_push_length f _ _ _),
    foldl_push_length _ (fun f k => memory_push_length f _ _ _)]
  decide

#eval IO.eprintln "STAGE heights0_eq"
theorem heights0_eq : heights0 = [0, 0, 0, 0, 0, 9] := rfl

#eval IO.eprintln "STAGE layout0_push_logRows"
theorem layout0_push_logRows :
    layout0.push.map BusBlock.logRows =
      List.replicate 23 0 ++ List.replicate 32 9 := by
  rw [layout0_fields]
  show ((busBlocks (List.zipWith (fun r floor => max (log2Ceil r) floor) [0, 0, 0, 0, 0, 0] tableLogFloors) [0, 0, 0, 0, 0, 0]).1).map BusBlock.logRows = _
  unfold busBlocks tables
  simp [keccakMinStepsLog, tableLogFloors, log2Ceil, bitLength, Function.comp_def, map_const_replicate, flushesArith_push_length,
    flushesSet_push_length, flushesDeref_push_length,
    flushesJump_push_length, flushesKeccak_push_length]

#eval IO.eprintln "STAGE depth0_eq"
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem depth0_eq : depth0 = 20 := by
  show (busLayout [0, layout0.logMemory, layout0.logBytecode] layout0.push).depth = 20
  rw [layout0_logMemory, layout0_logBytecode]
  show (stackOffsets ([0, 1, 19] ++ layout0.push.map BusBlock.logRows)).2 = 20
  rw [stackOffsets_snd, layout0_push_logRows]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_replicate, sum_replicate_nat]
  decide

/-! ## Running verifier programs (any permutation, in `Id`) -/

#eval IO.eprintln "STAGE absorb_ground"
theorem absorb_ground (π : KeccakState → Id KeccakState) (sp : Sponge) (x : E) (tag : Nat) :
    (absorb π sp x tag).ground = sp.ground := by
  unfold absorb duplex
  by_cases h : sp.pending.length = rateScalars <;> simp [h] <;> rfl

#eval IO.eprintln "STAGE squeeze_ground"
theorem squeeze_ground (π : KeccakState → Id KeccakState) (sp : Sponge) :
    (squeeze π sp).2.ground = none := by
  unfold squeeze duplex
  cases sp.ground <;> simp <;> rfl

#eval IO.eprintln "STAGE run_bind_eq"
theorem run_bind_eq {α β : Type} (π : KeccakState → Id KeccakState)
    (p : VerifierProgram α) (f : α → VerifierProgram β) (s : VerifierProgramState) :
    (match Compile.run π p s with
     | some (a, s') => Compile.run π (f a) s'
     | none => none) = Compile.run π (p.bind f) s := by
  induction p generalizing s with
  | ret a => rfl
  | fail => rfl
  | read k ih =>
    show (match Compile.run π (VerifierProgram.read k) s with
          | some (a, s') => Compile.run π (f a) s'
          | none => none) =
        Compile.run π (VerifierProgram.read fun x => (k x).bind f) s
    simp only [Compile.run]
    cases htake : takeScalar s.proof with
    | none => simp [htake]; simp only [Id, Bind.bind, Functor.map, pure]
    | some xr =>
      cases hground : s.sponge.ground with
      | some g => simp [htake, hground]; simp only [Id, Bind.bind, Functor.map, pure]
      | none =>
        obtain ⟨x, rest⟩ := xr
        simp only [htake, hground]
        simp only [Id, Bind.bind, Functor.map, pure]
        exact ih x _
  | sample k ih =>
    show (match Compile.run π (VerifierProgram.sample k) s with
          | some (a, s') => Compile.run π (f a) s'
          | none => none) =
        Compile.run π (VerifierProgram.sample fun x => (k x).bind f) s
    simp only [Compile.run]
    simp only [Id, Bind.bind, Functor.map, pure]
    exact ih _ _
  | grind bits k ih =>
    show (match Compile.run π (VerifierProgram.grind bits k) s with
          | some (a, s') => Compile.run π (f a) s'
          | none => none) =
        Compile.run π (VerifierProgram.grind bits (k.bind f)) s
    simp only [Compile.run]
    cases htake : takeScalar s.proof with
    | none => simp [htake]; simp only [Id, Bind.bind, Functor.map, pure]
    | some xr =>
      cases hground : s.sponge.ground with
      | some g => simp [htake, hground]; simp only [Id, Bind.bind, Functor.map, pure]
      | none =>
        obtain ⟨x, rest⟩ := xr
        simp only [htake, hground]
        cases hpow : powOk bits (absorbNonce π s.sponge x).1 with
        | false =>
          simp only [hpow, Bool.false_eq_true, if_false, Id, Bind.bind, Functor.map, pure]
        | true =>
          simp only [hpow, if_true, Id, Bind.bind, Functor.map, pure]
          exact ih _
  | commit height width row k ih =>
    show (match Compile.run π (VerifierProgram.commit height width row k) s with
          | some (a, s') => Compile.run π (f a) s'
          | none => none) =
        Compile.run π (VerifierProgram.commit height width row (k.bind f)) s
    simp only [Compile.run]
    cases htake : takeDigest s.proof with
    | none => simp [htake]; simp only [Id, Bind.bind, Functor.map, pure]
    | some xr =>
      cases hground : s.sponge.ground with
      | some g => simp [htake, hground]; simp only [Id, Bind.bind, Functor.map, pure]
      | none =>
        obtain ⟨x, rest⟩ := xr
        simp only [htake, hground]
        simp only [Id, Bind.bind, Functor.map, pure]
        exact ih _
  | query i ps k ih =>
    show (match Compile.run π (VerifierProgram.query i ps k) s with
          | some (a, s') => Compile.run π (f a) s'
          | none => none) =
        Compile.run π (VerifierProgram.query i ps fun r => (k r).bind f) s
    simp only [Compile.run]
    cases hroot : s.roots[i]? with
    | none => simp [hroot]; simp only [Id, Bind.bind, Functor.map, pure]
    | some root =>
      obtain ⟨root, height, width, row⟩ := root
      cases hopen : openWith π root height width row ps s.proof with
      | none => simp [hroot, hopen]; simp only [Id, Bind.bind, Functor.map, pure]
      | some xr =>
        obtain ⟨openings, rest⟩ := xr
        simp only [hroot, hopen]
        simp only [Id, Bind.bind, Functor.map, pure]
        exact ih _ _

#eval IO.eprintln "STAGE run_bind_some"
theorem run_bind_some {α β : Type} (π : KeccakState → Id KeccakState)
    {p : VerifierProgram α} {f : α → VerifierProgram β} {s s' : VerifierProgramState}
    {a : α} (h : Compile.run π p s = some (a, s')) :
    Compile.run π (p.bind f) s = Compile.run π (f a) s' := by
  rw [← run_bind_eq π p f s, h]

#eval IO.eprintln "STAGE run_bind_some_bind"
theorem run_bind_some_bind {α β : Type} (π : KeccakState → Id KeccakState)
    {p : VerifierProgram α} {f : α → VerifierProgram β} {s s' : VerifierProgramState}
    {a : α} (h : Compile.run π p s = some (a, s')) :
    Compile.run π (Bind.bind p f) s = Compile.run π (f a) s' :=
  run_bind_some π h

#eval IO.eprintln "STAGE run_bind_none"
theorem run_bind_none {α β : Type} (π : KeccakState → Id KeccakState)
    {p : VerifierProgram α} {f : α → VerifierProgram β} {s : VerifierProgramState}
    (h : Compile.run π p s = none) :
    Compile.run π (p.bind f) s = none := by
  rw [← run_bind_eq π p f s, h]

#eval IO.eprintln "STAGE run_ret"
theorem run_ret (π : KeccakState → Id KeccakState) {α : Type} (a : α)
    (s : VerifierProgramState) :
    Compile.run π (VerifierProgram.ret a) s = some (a, s) := rfl

#eval IO.eprintln "STAGE run_require"
theorem run_require (π : KeccakState → Id KeccakState) {c : Prop} [Decidable c]
    (hc : c) (s : VerifierProgramState) :
    Compile.run π (VerifierProgram.require c) s = some ((), s) := by
  unfold VerifierProgram.require
  rw [if_pos hc]
  rfl

/-- A scalar's bytes: `1`, and `k` zero scalars / one scalars. -/
#eval IO.eprintln "STAGE enc1"
def enc1 : Bytes := 1 :: List.replicate 23 0
#eval IO.eprintln "STAGE zeroScalars"
def zeroScalars (k : Nat) : Bytes := List.replicate (24 * k) 0
#eval IO.eprintln "STAGE oneScalars"
def oneScalars : Nat → Bytes
  | 0 => []
  | k + 1 => enc1 ++ oneScalars k

#eval IO.eprintln "STAGE enc1_length"
theorem enc1_length : enc1.length = 24 := rfl
#eval IO.eprintln "STAGE zeroScalars_length"
theorem zeroScalars_length (k : Nat) : (zeroScalars k).length = 24 * k := by
  simp [zeroScalars]
#eval IO.eprintln "STAGE oneScalars_length"
theorem oneScalars_length (k : Nat) : (oneScalars k).length = 24 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [oneScalars, enc1_length, ih]; omega

#eval IO.eprintln "STAGE takeScalar_append"
theorem takeScalar_append {bytes rest : Bytes} {x : E}
    (hlen : bytes.length = 24) (h : takeScalar bytes = some (x, [])) :
    takeScalar (bytes ++ rest) = some (x, rest) := by
  have h8 : (bytes.drop 8).length = 16 := by simp [hlen]
  have h16 : ((bytes.drop 8).drop 8).length = 8 := by simp [List.length_drop, hlen]
  unfold takeScalar takeWord takeBytes at h ⊢
  simp [hlen, h8, h16, List.take_append_of_le_length,
    List.drop_append_of_le_length, List.length_append,
    show min 8 (16 + rest.length) = 8 by omega,
    show (List.drop 16 bytes ++ rest).length = 8 + rest.length by
      simp [List.length_append, List.length_drop, hlen],
    show List.take 8 (List.drop 16 bytes) = List.drop 16 bytes from
      List.take_of_length_le (by simp [List.length_drop, hlen])] at h ⊢
  exact h


#eval IO.eprintln "STAGE takeScalar_enc1"
theorem takeScalar_enc1 (rest : Bytes) : takeScalar (enc1 ++ rest) = some (1, rest) :=
  takeScalar_append enc1_length (by rfl)

#eval IO.eprintln "STAGE takeScalar_zero"
theorem takeScalar_zero (rest : Bytes) :
    takeScalar (zeroScalars 1 ++ rest) = some (0, rest) :=
  takeScalar_append (by simp [zeroScalars]) (by rfl)

#eval IO.eprintln "STAGE run_readScalar_of_take"
theorem run_readScalar_of_take (π : KeccakState → Id KeccakState)
    {s : VerifierProgramState} {x : E} {rest : Bytes}
    (hground : s.sponge.ground = none) (htake : takeScalar s.proof = some (x, rest)) :
    ∃ s', Compile.run π VerifierProgram.readScalar s = some (x, s') ∧
      s'.proof = rest ∧ s'.sponge.ground = none := by
  unfold VerifierProgram.readScalar Compile.run
  simp only [htake, hground]
  exact ⟨_, rfl, rfl, by rw [absorb_ground]; exact hground⟩

#eval IO.eprintln "STAGE run_readScalars_zero"
theorem run_readScalars_zero (π : KeccakState → Id KeccakState) (k : Nat)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none) (hproof : s.proof = zeroScalars k ++ rest) :
    ∃ s', Compile.run π (VerifierProgram.readScalars k) s =
        some (List.replicate k 0, s') ∧
      s'.proof = rest ∧ s'.sponge.ground = none := by
  induction k generalizing s with
  | zero =>
    refine ⟨s, ?_, ?_, hground⟩
    · rfl
    · simpa [zeroScalars] using hproof
  | succ k ih =>
    have hsplit : zeroScalars (k + 1) ++ rest = zeroScalars 1 ++ (zeroScalars k ++ rest) := by
      unfold zeroScalars
      rw [show 24 * (k + 1) = 24 * 1 + 24 * k by omega, replicate_add_nat,
        List.append_assoc]
    obtain ⟨s1, hrun1, hproof1, hground1⟩ := run_readScalar_of_take π hground
      (by rw [hproof, hsplit]; exact takeScalar_zero _)
    obtain ⟨s2, hrun2, hproof2, hground2⟩ := ih hground1 hproof1
    refine ⟨s2, ?_, hproof2, hground2⟩
    show Compile.run π ((VerifierProgram.readScalar).bind
      fun x => (VerifierProgram.readScalars k).bind fun xs =>
        VerifierProgram.ret (x :: xs)) s = _
    rw [run_bind_some π hrun1, run_bind_some π hrun2]
    rfl

#eval IO.eprintln "STAGE run_readScalars_one"
theorem run_readScalars_one (π : KeccakState → Id KeccakState) (k : Nat)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none) (hproof : s.proof = oneScalars k ++ rest) :
    ∃ s', Compile.run π (VerifierProgram.readScalars k) s =
        some (List.replicate k 1, s') ∧
      s'.proof = rest ∧ s'.sponge.ground = none := by
  induction k generalizing s with
  | zero =>
    refine ⟨s, rfl, ?_, hground⟩
    simpa [oneScalars] using hproof
  | succ k ih =>
    have hsplit : oneScalars (k + 1) ++ rest = enc1 ++ (oneScalars k ++ rest) := by
      simp [oneScalars, List.append_assoc]
    obtain ⟨s1, hrun1, hproof1, hground1⟩ := run_readScalar_of_take π hground
      (by rw [hproof, hsplit]; exact takeScalar_enc1 _)
    obtain ⟨s2, hrun2, hproof2, hground2⟩ := ih hground1 hproof1
    refine ⟨s2, ?_, hproof2, hground2⟩
    show Compile.run π ((VerifierProgram.readScalar).bind
      fun x => (VerifierProgram.readScalars k).bind fun xs =>
        VerifierProgram.ret (x :: xs)) s = _
    rw [run_bind_some π hrun1, run_bind_some π hrun2]
    rfl

#eval IO.eprintln "STAGE run_sample"
theorem run_sample (π : KeccakState → Id KeccakState) (s : VerifierProgramState) :
    ∃ c s', Compile.run π VerifierProgram.sampleChallenge s = some (c, s') ∧
      s'.proof = s.proof ∧ s'.sponge.ground = none := by
  unfold VerifierProgram.sampleChallenge Compile.run
  exact ⟨_, _, rfl, rfl, squeeze_ground π s.sponge⟩

#eval IO.eprintln "STAGE run_sampleChallenges"
theorem run_sampleChallenges (π : KeccakState → Id KeccakState) (k : Nat)
    (s : VerifierProgramState) (hground : s.sponge.ground = none) :
    ∃ cs s', Compile.run π (VerifierProgram.sampleChallenges k) s = some (cs, s') ∧
      cs.length = k ∧ s'.proof = s.proof ∧ s'.sponge.ground = none := by
  induction k generalizing s with
  | zero => exact ⟨[], s, rfl, rfl, rfl, hground⟩
  | succ k ih =>
    obtain ⟨c, s1, hrun1, hproof1, hground1⟩ := run_sample π s
    obtain ⟨cs, s2, hrun2, hlen, hproof2, hground2⟩ := ih s1 hground1
    refine ⟨c :: cs, s2, ?_, by simp [hlen], by rw [hproof2, hproof1], hground2⟩
    show Compile.run π ((VerifierProgram.sampleChallenge).bind
      fun x => (VerifierProgram.sampleChallenges k).bind fun xs =>
        VerifierProgram.ret (x :: xs)) s = _
    rw [run_bind_some π hrun1, run_bind_some π hrun2]
    rfl


#eval IO.eprintln "STAGE takeDigest_zero"
theorem takeDigest_zero (rest : Bytes) :
    takeDigest (List.replicate 32 0 ++ rest) = some (Vector.replicate 4 0, rest) := by
  unfold takeDigest takeBytes
  simp [List.take_append_of_le_length, List.drop_append_of_le_length, littleEndianLane]
  decide

#eval IO.eprintln "STAGE run_commit_zero"
theorem run_commit_zero (π : KeccakState → Id KeccakState) (height width row : Nat)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = List.replicate 32 0 ++ rest) :
    ∃ s', Compile.run π (VerifierProgram.readCommitment height width row) s =
        some ((), s') ∧
      s'.proof = rest ∧ s'.sponge.ground = none := by
  unfold VerifierProgram.readCommitment Compile.run
  simp only [hproof, takeDigest_zero, hground]
  refine ⟨_, rfl, rfl, ?_⟩
  rw [absorb_ground, absorb_ground]
  exact hground

/-! ## Sumchecks on zero messages -/

#eval IO.eprintln "STAGE run_sumcheck_eq_zeros"
theorem run_sumcheck_eq_zeros (π : KeccakState → Id KeccakState)
    (eqs : List E) (k : Nat) (claim : E)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = zeroScalars (eqs.length * k) ++ rest) :
    ∃ point s', Compile.run π (sumcheck claim (k + 1) (eqs.map some)) s =
        some ((point, claim), s') ∧
      point.length = eqs.length ∧ s'.proof = rest ∧ s'.sponge.ground = none := by
  induction eqs generalizing claim s with
  | nil =>
    refine ⟨[], s, rfl, rfl, ?_, hground⟩
    simpa [zeroScalars] using hproof
  | cons eq eqs ih =>
    have hsplit : zeroScalars ((eq :: eqs).length * k) ++ rest =
        zeroScalars k ++ (zeroScalars (eqs.length * k) ++ rest) := by
      unfold zeroScalars
      have hmul : (eq :: eqs).length * k = k + eqs.length * k := by
        simp [List.length_cons, Nat.succ_mul, Nat.add_comm]
      rw [hmul, show 24 * (k + eqs.length * k) = 24 * k + 24 * (eqs.length * k) by omega,
        replicate_add_nat, List.append_assoc]
    -- one equality round: read `k` zero scalars
    obtain ⟨s1, hrun1, hproof1, hground1⟩ := run_readScalars_zero π k hground
      (by rw [hproof, hsplit])
    obtain ⟨challenge, s2, hrun2, hproof2, hground2⟩ := run_sample π s1
    have hmessage : (claim + eq * sumE (List.replicate k 0)) :: List.replicate k 0 =
        claim :: List.replicate k 0 := by
      rw [sumE_replicate_zero, E_mul_zero, E_add_zero]
    obtain ⟨point, s3, hrun3, hlen, hproof3, hground3⟩ :=
      ih (claim := claim) hground2 (by rw [hproof2, hproof1])
    refine ⟨challenge :: point, s3, ?_, by simp [hlen], hproof3, hground3⟩
    show Compile.run π ((sumcheckRoundPoly (k + 1) claim (some eq)).bind
      fun message => VerifierProgram.sampleChallenge.bind fun challenge =>
        (sumcheck (polyEval message challenge) (k + 1) (eqs.map some)).bind
          fun result => VerifierProgram.ret (challenge :: result.1, result.2)) s = _
    have hround : Compile.run π (sumcheckRoundPoly (k + 1) claim (some eq)) s =
        some (claim :: List.replicate k 0, s1) := by
      show Compile.run π ((VerifierProgram.readScalars ((k + 1) - 1)).bind
        fun tail => VerifierProgram.ret ((claim + eq * sumE tail) :: tail)) s = _
      rw [show (k + 1) - 1 = k from rfl, run_bind_some π hrun1, hmessage]
      rfl
    rw [run_bind_some π hround, run_bind_some π hrun2,
      polyEval_cons_zeros, run_bind_some π hrun3]
    rfl

#eval IO.eprintln "STAGE run_sumcheck_plain_zero"
theorem run_sumcheck_plain_zero (π : KeccakState → Id KeccakState)
    (n count : Nat) (hcount : 2 ≤ count)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = zeroScalars (n * (count - 1)) ++ rest) :
    ∃ point s', Compile.run π (sumcheck 0 count (List.replicate n none)) s =
        some ((point, 0), s') ∧
      point.length = n ∧ s'.proof = rest ∧ s'.sponge.ground = none := by
  induction n generalizing s with
  | zero =>
    refine ⟨[], s, rfl, rfl, ?_, hground⟩
    simpa [zeroScalars] using hproof
  | succ n ih =>
    have hsplit : zeroScalars ((n + 1) * (count - 1)) ++ rest =
        zeroScalars 1 ++ (zeroScalars (count - 2) ++
          (zeroScalars (n * (count - 1)) ++ rest)) := by
      unfold zeroScalars
      have hmul : (n + 1) * (count - 1) = 1 + ((count - 2) + n * (count - 1)) := by
        rw [Nat.succ_mul]
        omega
      rw [hmul,
        show 24 * (1 + ((count - 2) + n * (count - 1))) =
          24 * 1 + (24 * (count - 2) + 24 * (n * (count - 1))) by omega,
        replicate_add_nat, replicate_add_nat, List.append_assoc, List.append_assoc]
    obtain ⟨s1, hrun1, hproof1, hground1⟩ := run_readScalar_of_take π hground
      (by rw [hproof, hsplit]; exact takeScalar_zero _)
    obtain ⟨s2, hrun2, hproof2, hground2⟩ := run_readScalars_zero π (count - 2) hground1
      hproof1
    obtain ⟨challenge, s3, hrun3, hproof3, hground3⟩ := run_sample π s2
    have hmessage : (0 : E) :: ((0 : E) + sumE (List.replicate (count - 2) 0)) ::
        List.replicate (count - 2) 0 = 0 :: List.replicate (count - 1) 0 := by
      rw [sumE_replicate_zero, E_add_zero]
      congr 1
      have : count - 1 = (count - 2) + 1 := by omega
      rw [this]
      rfl
    obtain ⟨point, s4, hrun4, hlen, hproof4, hground4⟩ :=
      ih hground3 (by rw [hproof3, hproof2])
    refine ⟨challenge :: point, s4, ?_, by simp [hlen], hproof4, hground4⟩
    show Compile.run π ((sumcheckRoundPoly count 0 none).bind
      fun message => VerifierProgram.sampleChallenge.bind fun challenge =>
        (sumcheck (polyEval message challenge) count (List.replicate n none)).bind
          fun result => VerifierProgram.ret (challenge :: result.1, result.2)) s = _
    have hround : Compile.run π (sumcheckRoundPoly count 0 none) s =
        some (0 :: List.replicate (count - 1) 0, s2) := by
      show Compile.run π (VerifierProgram.readScalar.bind fun constant =>
        (VerifierProgram.readScalars (count - 2)).bind fun tail =>
          VerifierProgram.ret (constant :: (0 + sumE tail) :: tail)) s = _
      rw [run_bind_some π hrun1, run_bind_some π hrun2, hmessage]
      rfl
    rw [run_bind_some π hround, run_bind_some π hrun3,
      polyEval_cons_zeros, run_bind_some π hrun4]
    rfl

/-! ## The GKR walk on the invariant values `[0, 0, 1]` -/

#eval IO.eprintln "STAGE stepBytes"
def stepBytes (step pointLength : Nat) : Bytes :=
  zeroScalars (pointLength * 2 ^ step) ++ zeroScalars (2 ^ step) ++
    zeroScalars (2 ^ step) ++ oneScalars (2 ^ step)

#eval IO.eprintln "STAGE gkrBytes"
def gkrBytes : Nat → Nat → Bytes
  | 0, _ => []
  | 1, p => stepBytes 1 p ++ gkrBytes 0 (p + 1)
  | n + 2, p =>
    if n % 2 = 1 then stepBytes 1 p ++ gkrBytes (n + 1) (p + 1)
    else stepBytes 2 p ++ gkrBytes n (p + 2)

#eval IO.eprintln "STAGE gkrBytes_length_20"
theorem gkrBytes_length_20 : (gkrBytes 20 0).length = 11520 := by
  decide +kernel

#eval IO.eprintln "STAGE run_gkrStep"
theorem run_gkrStep (π : KeccakState → Id KeccakState) (step : Nat)
    (point : List E) {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = stepBytes step point.length ++ rest) :
    ∃ point' s', Compile.run π (gkrStep step ⟨[0, 0, 1], point⟩) s =
        some (⟨[0, 0, 1], point'⟩, s') ∧
      point'.length = point.length + step ∧ s'.proof = rest ∧
      s'.sponge.ground = none := by
  obtain ⟨combiner, s1, hrun1, hproof1, hground1⟩ := run_sample π s
  have hclaim : polyEval [0, 0, 1] combiner = combiner * combiner := polyEval_001 combiner
  -- sumcheck over the point's equality factors, zero messages
  have hsplit1 : stepBytes step point.length ++ rest =
      zeroScalars (point.length * 2 ^ step) ++
        (zeroScalars (2 ^ step) ++ zeroScalars (2 ^ step) ++
          oneScalars (2 ^ step) ++ rest) := by
    simp [stepBytes, List.append_assoc]
  obtain ⟨x, s2, hrun2, hxlen, hproof2, hground2⟩ :=
    run_sumcheck_eq_zeros π point (2 ^ step) (combiner * combiner) hground1
      (by rw [hproof1, hproof, hsplit1])
  -- the three child lists: zeros, zeros, ones
  have hsplit2 : zeroScalars (2 ^ step) ++ zeroScalars (2 ^ step) ++
        oneScalars (2 ^ step) ++ rest =
      zeroScalars (2 ^ step) ++ (zeroScalars (2 ^ step) ++
        (oneScalars (2 ^ step) ++ rest)) := by
    simp [List.append_assoc]
  obtain ⟨s3, hrun3, hproof3, hground3⟩ := run_readScalars_zero π (2 ^ step) hground2
    (by rw [hproof2, hsplit2])
  obtain ⟨s4, hrun4, hproof4, hground4⟩ := run_readScalars_zero π (2 ^ step) hground3
    hproof3
  obtain ⟨s5, hrun5, hproof5, hground5⟩ := run_readScalars_one π (2 ^ step) hground4
    hproof4
  obtain ⟨y, s6, hrun6, hylen, hproof6, hground6⟩ :=
    run_sampleChallenges π step s5 hground5
  have hprod0 : prodE (List.replicate (2 ^ step) 0) = 0 := by
    have hpos : 0 < 2 ^ step := Nat.pow_pos (by decide : (0 : Nat) < 2)
    have hsucc : (2 : Nat) ^ step = (2 ^ step - 1) + 1 := by omega
    rw [hsucc]
    exact prodE_replicate_zero_succ _
  have hproducts : [List.replicate (2 ^ step) 0, List.replicate (2 ^ step) 0,
        List.replicate (2 ^ step) 1].map prodE = [0, 0, 1] := by
    simp only [List.map_cons, List.map_nil]
    rw [hprod0, prodE_replicate_one]
  have hvalues : [List.replicate (2 ^ step) 0, List.replicate (2 ^ step) 0,
        List.replicate (2 ^ step) 1].map (multilinearEval · y) = [0, 0, 1] := by
    have hlen : (2 : Nat) ^ step = 2 ^ y.length := by rw [hylen]
    simp only [List.map_cons, List.map_nil]
    rw [hlen, multilinearEval_replicate y 0 (Or.inl rfl),
      multilinearEval_replicate y 1 (Or.inr rfl)]
  refine ⟨y ++ x, s6, ?_, by simp [hxlen, hylen]; omega, by rw [hproof6, hproof5],
    hground6⟩
  show Compile.run π (VerifierProgram.sampleChallenge.bind fun combiner =>
    (sumcheck (polyEval [0, 0, 1] combiner) (2 ^ step + 1) (point.map some)).bind
      fun result =>
        (VerifierProgram.readScalars (2 ^ step)).bind fun child0 =>
          (VerifierProgram.readScalars (2 ^ step)).bind fun child1 =>
            (VerifierProgram.readScalars (2 ^ step)).bind fun child2 =>
              (VerifierProgram.require
                (result.2 = polyEval ([child0, child1, child2].map prodE) combiner)).bind
                fun _ => (VerifierProgram.sampleChallenges step).bind fun y =>
                  VerifierProgram.ret
                    (⟨[child0, child1, child2].map (multilinearEval · y),
                      y ++ result.1⟩ : GkrState)) s = _
  rw [run_bind_some π hrun1, hclaim, run_bind_some π hrun2,
    run_bind_some π hrun3, run_bind_some π hrun4, run_bind_some π hrun5,
    hproducts, polyEval_001,
    run_bind_some π (run_require π rfl s5), run_bind_some π hrun6, hvalues]
  rfl


#eval IO.eprintln "STAGE run_gkrLayers"
theorem run_gkrLayers (π : KeccakState → Id KeccakState) :
    ∀ (depth : Nat) (point : List E) (s : VerifierProgramState) (rest : Bytes),
      s.sponge.ground = none →
      s.proof = gkrBytes depth point.length ++ rest →
      ∃ point' s', Compile.run π (gkrLayers depth ⟨[0, 0, 1], point⟩) s =
          some (⟨[0, 0, 1], point'⟩, s') ∧
        point'.length = point.length + depth ∧ s'.proof = rest ∧
        s'.sponge.ground = none := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro point s rest hground hproof
    cases depth with
    | zero =>
      refine ⟨point, s, rfl, by simp, ?_, hground⟩
      simpa [gkrBytes] using hproof
    | succ depth =>
      cases depth with
      | zero =>
        -- depth 1: one step of size 1
        obtain ⟨point1, s1, hrun1, hlen1, hproof1, hground1⟩ :=
          run_gkrStep π 1 point hground (by simpa only [gkrBytes, List.append_nil] using hproof)
        refine ⟨point1, s1, ?_, by omega, hproof1, hground1⟩
        show Compile.run π ((gkrStep 1 ⟨[0, 0, 1], point⟩).bind
          fun state => gkrLayers 0 state) s = _
        rw [run_bind_some π hrun1]
        rfl
      | succ n =>
        by_cases hpar : n % 2 = 1
        · obtain ⟨point1, s1, hrun1, hlen1, hproof1, hground1⟩ :=
            run_gkrStep π 1 point hground
              (by
                have hbytes : gkrBytes (n + 2) point.length =
                    stepBytes 1 point.length ++ gkrBytes (n + 1) (point.length + 1) := by
                  show (if n % 2 = 1 then stepBytes 1 point.length ++
                    gkrBytes (n + 1) (point.length + 1) else
                    stepBytes 2 point.length ++ gkrBytes n (point.length + 2)) = _
                  rw [if_pos hpar]
                rw [hproof, hbytes, List.append_assoc])
          obtain ⟨point2, s2, hrun2, hlen2, hproof2, hground2⟩ :=
            ih (n + 1) (by omega) point1 s1 rest hground1
              (by rw [hproof1, hlen1])
          refine ⟨point2, s2, ?_, by omega, hproof2, hground2⟩
          show Compile.run π (if n % 2 = 1 then (gkrStep 1 ⟨[0, 0, 1], point⟩).bind
            fun state => gkrLayers (n + 1) state else (gkrStep 2 ⟨[0, 0, 1], point⟩).bind
            fun state => gkrLayers n state) s = _
          rw [if_pos hpar]
          rw [run_bind_some π hrun1]
          exact hrun2
        · obtain ⟨point1, s1, hrun1, hlen1, hproof1, hground1⟩ :=
            run_gkrStep π 2 point hground
              (by
                have hbytes : gkrBytes (n + 2) point.length =
                    stepBytes 2 point.length ++ gkrBytes n (point.length + 2) := by
                  show (if n % 2 = 1 then stepBytes 1 point.length ++
                    gkrBytes (n + 1) (point.length + 1) else
                    stepBytes 2 point.length ++ gkrBytes n (point.length + 2)) = _
                  rw [if_neg hpar]
                rw [hproof, hbytes, List.append_assoc])
          obtain ⟨point2, s2, hrun2, hlen2, hproof2, hground2⟩ :=
            ih n (by omega) point1 s1 rest hground1
              (by rw [hproof1, hlen1])
          refine ⟨point2, s2, ?_, by omega, hproof2, hground2⟩
          show Compile.run π (if n % 2 = 1 then (gkrStep 1 ⟨[0, 0, 1], point⟩).bind
            fun state => gkrLayers (n + 1) state else (gkrStep 2 ⟨[0, 0, 1], point⟩).bind
            fun state => gkrLayers n state) s = _
          rw [if_neg hpar]
          rw [run_bind_some π hrun1]
          exact hrun2

/-! ## The child proof prefix: 506 scalars and a zero root -/

/-- The prefix bytes: announced sizes `[1, 0, 0, 0, 0, 0, 0, 1]`, the zero stack
root, the out-of-domain value `0`, the GKR roots `shared = 0`, `count = 1`, the
GKR walk at `layout0`'s push depth, five zero memory/final scalars, and the
bytecode share `0` with its plain sumcheck and value `0`. The proof stops
exactly after the bus phase. -/
#eval IO.eprintln "STAGE proofBytes"
def proofBytes : Bytes :=
  enc1 ++ zeroScalars 6 ++ enc1 ++ List.replicate 32 0 ++ zeroScalars 2 ++ enc1 ++
    gkrBytes depth0 0 ++ zeroScalars 15

#eval IO.eprintln "STAGE proofBytes_length"
theorem proofBytes_length : proofBytes.length = 12176 := by
  unfold proofBytes
  rw [depth0_eq]
  simp [enc1_length, zeroScalars_length, gkrBytes_length_20, List.length_append]


#eval IO.eprintln "STAGE encVal"
def encVal (v : E) : Bytes := if v = 0 then zeroScalars 1 else enc1

#eval IO.eprintln "STAGE run_readScalars_encVal"
theorem run_readScalars_encVal (π : KeccakState → Id KeccakState)
    (values : List E) (hvalues : ∀ v ∈ values, v = 0 ∨ v = 1)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = values.flatMap encVal ++ rest) :
    ∃ s', Compile.run π (VerifierProgram.readScalars values.length) s =
        some (values, s') ∧
      s'.proof = rest ∧ s'.sponge.ground = none := by
  induction values generalizing s with
  | nil =>
    refine ⟨s, rfl, ?_, hground⟩
    simpa using hproof
  | cons v values ih =>
    have hv := hvalues v List.mem_cons_self
    have hsplit : (v :: values).flatMap encVal ++ rest =
        encVal v ++ (values.flatMap encVal ++ rest) := by
      simp [List.append_assoc]
    obtain ⟨s1, hrun1, hproof1, hground1⟩ := run_readScalar_of_take π (x := v) (rest := values.flatMap encVal ++ rest) hground
      (by
        rw [hproof, hsplit]
        rcases hv with rfl | rfl
        · simp [encVal, takeScalar_zero]
        · have h10 : (1 : E) ≠ 0 := by intro h; have h0 := congrArg E.c0 h; exact (by decide : (1 : K) ≠ 0) h0
          simp [encVal, h10, takeScalar_enc1])
    obtain ⟨s2, hrun2, hproof2, hground2⟩ :=
      ih (fun w hw => hvalues w (List.mem_cons_of_mem v hw)) hground1 hproof1
    refine ⟨s2, ?_, hproof2, hground2⟩
    show Compile.run π ((VerifierProgram.readScalar).bind
      fun x => (VerifierProgram.readScalars values.length).bind fun xs =>
        VerifierProgram.ret (x :: xs)) s = _
    rw [run_bind_some π hrun1, run_bind_some π hrun2]
    rfl

#eval IO.eprintln "STAGE run_readAnnounced"
theorem run_readAnnounced (π : KeccakState → Id KeccakState)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = enc1 ++ zeroScalars 6 ++ enc1 ++ rest) :
    ∃ s', Compile.run π (readAnnouncedSizes guestBytecode) s =
        some ((layout0, 1), s') ∧
      s'.proof = rest ∧ s'.sponge.ground = none := by
  have hbytes : enc1 ++ zeroScalars 6 ++ enc1 ++ rest =
      [1, 0, 0, 0, 0, 0, 0, 1].flatMap encVal ++ rest := by
    congr 1
  obtain ⟨s1, hrun1, hproof1, hground1⟩ :=
    run_readScalars_encVal π [1, 0, 0, 0, 0, 0, 0, 1]
      (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      hground (by rw [hproof, hbytes])
  refine ⟨s1, ?_, hproof1, hground1⟩
  show Compile.run π ((VerifierProgram.readScalars (2 + tables.length)).bind
    fun announced =>
      (VerifierProgram.require
        ((announced.all fun value => decide (value.limb 1 = 0 ∧ value.limb 2 = 0)) = true)).bind
        fun _ =>
          let logMemory : Nat := kToNat ((announced.headD 0).limb 0)
          let tableRows : List Nat :=
            List.map (fun value => kToNat (value.limb 0))
              (List.take tables.length (List.drop 1 announced))
          let logInverseRate : Nat := kToNat ((announced.getLastD 0).limb 0)
          (VerifierProgram.require
            (1 ≤ logInverseRate ∧ logInverseRate ≤ 4)).bind
            fun _ => (Verifier.liftOption
              (buildLayout guestBytecode logMemory tableRows)).bind
              fun layout => (VerifierProgram.require
                (Whir.minLogStack ≤ layout.stackLog ∧
                  layout.stackLog ≤ Whir.maxLogStack)).bind
                fun _ => VerifierProgram.ret (layout, logInverseRate)) s = _
  rw [show (2 + tables.length) = [1, 0, 0, 0, 0, 0, 0, 1].length from rfl]
  refine Eq.trans (run_bind_some π hrun1) ?_
  refine Eq.trans (run_bind_some π (run_require π (by decide) s1)) ?_
  refine Eq.trans (run_bind_some π (run_require π (by decide) s1)) ?_
  show Compile.run π ((Verifier.liftOption (buildLayout guestBytecode 1 [0, 0, 0, 0, 0, 0])).bind
      fun layout =>
        (VerifierProgram.require
          (Whir.minLogStack ≤ layout.stackLog ∧
            layout.stackLog ≤ Whir.maxLogStack)).bind
          fun _ => VerifierProgram.ret (layout, 1)) s1 = _
  rw [buildLayout_eq]
  refine Eq.trans (run_bind_some π (run_ret π layout0 s1)) ?_
  refine Eq.trans (run_bind_some π (run_require π layout0_stackLog_window s1)) ?_
  rfl
#eval IO.eprintln "STAGE run_commitStack"
theorem run_commitStack (π : KeccakState → Id KeccakState)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = List.replicate 32 0 ++ rest) :
    ∃ s', Compile.run π (commitStack layout0.stackLog 1 layout0.stackLanes) s =
        some ((), s') ∧
      s'.proof = rest ∧ s'.sponge.ground = none := by
  obtain ⟨level, restLevels, hladder⟩ := layout0_ladder_ne
  unfold commitStack
  rw [hladder]
  show ∃ s', Compile.run π (VerifierProgram.readCommitment
    (levelHeight layout0.stackLog level) (2 ^ level.fold) layout0.stackLanes) s =
      some ((), s') ∧ s'.proof = rest ∧ s'.sponge.ground = none
  exact run_commit_zero π _ _ _ hground hproof

#eval IO.eprintln "STAGE run_readOod"
theorem run_readOod (π : KeccakState → Id KeccakState)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = zeroScalars 1 ++ rest) :
    ∃ ood s', Compile.run π (readOod layout0.stackLog) s = some (ood, s') ∧
      s'.proof = rest ∧ s'.sponge.ground = none := by
  obtain ⟨z, s1, hrun1, hzlen, hproof1, hground1⟩ :=
    run_sampleChallenges π layout0.stackLog s hground
  obtain ⟨s2, hrun2, hproof2, hground2⟩ := run_readScalar_of_take π hground1
    (by rw [hproof1, hproof]; exact takeScalar_zero _)
  refine ⟨(fun x => eqEval z x, 0), s2, ?_, hproof2, hground2⟩
  show Compile.run π ((VerifierProgram.sampleChallenges layout0.stackLog).bind
    fun z => VerifierProgram.readScalar.bind fun value =>
      VerifierProgram.ret (fun x => eqEval z x, value)) s = _
  rw [run_bind_some π hrun1, run_bind_some π hrun2]
  rfl


#eval IO.eprintln "STAGE run_verifyGkr"
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem run_verifyGkr (π : KeccakState → Id KeccakState) (depth : Nat)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = zeroScalars 1 ++ enc1 ++ gkrBytes depth 0 ++ rest) :
    ∃ point s', Compile.run π (verifyGkrGrandProducts depth) s =
        some ((1, point, [0, 0, 1]), s') ∧
      point.length = depth ∧ s'.proof = rest ∧ s'.sponge.ground = none := by
  obtain ⟨s1, hrun1, hproof1, hground1⟩ := run_readScalar_of_take π hground
    (by rw [hproof]; exact takeScalar_zero _)
  obtain ⟨s2, hrun2, hproof2, hground2⟩ := run_readScalar_of_take π hground1
    (by rw [hproof1]; exact takeScalar_enc1 _)
  obtain ⟨point, s3, hrun3, hlen, hproof3, hground3⟩ :=
    run_gkrLayers π depth [] s2 rest hground2 hproof2
  refine ⟨point, s3, ?_, by simpa using hlen, hproof3, hground3⟩
  unfold verifyGkrGrandProducts
  refine Eq.trans (run_bind_some π hrun1) ?_
  refine Eq.trans (run_bind_some π hrun2) ?_
  refine Eq.trans (run_bind_some π hrun3) ?_
  rfl
#eval IO.eprintln "STAGE run_bytecodeShare"
theorem run_bytecodeShare (π : KeccakState → Id KeccakState)
    (weights bytecodeLow : List E)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = zeroScalars 10 ++ rest) :
    ∃ slotPoint s', Compile.run π (bytecodeShare weights bytecodeLow) s =
        some ((0, bytecodeLow ++ slotPoint, 0), s') ∧
      slotPoint.length = 4 ∧ s'.proof = rest ∧ s'.sponge.ground = none := by
  have hsplit : zeroScalars 10 ++ rest =
      zeroScalars 1 ++ (zeroScalars 8 ++ (zeroScalars 1 ++ rest)) := by
    unfold zeroScalars
    rw [show 24 * 10 = 24 * 1 + (24 * 8 + 24 * 1) by omega, replicate_add_nat,
      replicate_add_nat, List.append_assoc, List.append_assoc]
  obtain ⟨s1, hrun1, hproof1, hground1⟩ := run_readScalar_of_take π hground
    (by rw [hproof, hsplit]; exact takeScalar_zero _)
  obtain ⟨slotPoint, s2, hrun2, hlen, hproof2, hground2⟩ :=
    run_sumcheck_plain_zero π 4 3 (by decide) hground1
      (by rw [hproof1])
  obtain ⟨s3, hrun3, hproof3, hground3⟩ := run_readScalar_of_take π hground2
    (by rw [hproof2]; exact takeScalar_zero _)
  refine ⟨slotPoint, s3, ?_, hlen, hproof3, hground3⟩
  unfold bytecodeShare
  refine Eq.trans (run_bind_some π hrun1) ?_
  have hbusBits : busBits = 4 := rfl
  rw [hbusBits]
  refine Eq.trans (run_bind_some π hrun2) ?_
  refine Eq.trans (run_bind_some π hrun3) ?_
  rw [E_mul_zero]
  refine Eq.trans (run_bind_some π (run_require π rfl s3)) ?_
  rfl
#eval IO.eprintln "STAGE run_verifyBus"
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem run_verifyBus (π : KeccakState → Id KeccakState) (layout : Layout)
    (hdepth : (busLayout [0, layout.logMemory, layout.logBytecode]
      layout.push).depth = depth0)
    (hlogBytecode : layout.logBytecode = 19)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = zeroScalars 1 ++ enc1 ++ gkrBytes depth0 0 ++
      zeroScalars 15 ++ rest) :
    ∃ bus s', Compile.run π (verifyBusBalance layout) s = some (bus, s') ∧
      bus.bytecodePoint.length = 23 ∧ s'.proof = rest ∧
      s'.sponge.ground = none := by
  obtain ⟨weights, s1, hrun1, hwlen, hproof1, hground1⟩ :=
    run_sampleChallenges π (2 ^ busBits) s hground
  obtain ⟨beta, s2, hrun2, hproof2, hground2⟩ := run_sample π s1
  obtain ⟨point, s3, hrun3, hpointlen, hproof3, hground3⟩ :=
    run_verifyGkr π depth0 (rest := zeroScalars 15 ++ rest) hground2 (by rw [hproof2, hproof1, hproof]; simp [List.append_assoc])
  have hsplit15 : zeroScalars 15 ++ rest =
      zeroScalars 3 ++ (zeroScalars 1 ++ (zeroScalars 1 ++ (zeroScalars 10 ++ rest))) := by
    unfold zeroScalars
    rw [show 24 * 15 = 24 * 3 + (24 * 1 + (24 * 1 + 24 * 10)) by omega,
      replicate_add_nat, replicate_add_nat, replicate_add_nat,
      List.append_assoc, List.append_assoc, List.append_assoc]
  obtain ⟨s4, hrun4, hproof4, hground4⟩ := run_readScalars_zero π 3 hground3
    (by rw [hproof3, hsplit15])
  obtain ⟨s5, hrun5, hproof5, hground5⟩ := run_readScalar_of_take π hground4
    (by rw [hproof4]; exact takeScalar_zero _)
  obtain ⟨s6, hrun6, hproof6, hground6⟩ := run_readScalar_of_take π hground5
    (by rw [hproof5]; exact takeScalar_zero _)
  obtain ⟨slotPoint, s7, hrun7, hslotlen, hproof7, hground7⟩ :=
    run_bytecodeShare π weights (point.take 19) hground6 hproof6
  obtain ⟨bus, hrun, hlen⟩ : ∃ bus,
      Compile.run π (verifyBusBalance layout) s = some (bus, s7) ∧
        bus.bytecodePoint.length = 23 := by
    let claims : List ColumnClaim :=
      (List.zipWith (fun column value => ⟨column, point.take layout.logMemory, value⟩)
        [memory0, memory1, memory2] (List.replicate 3 0)) ++
      [⟨memoryFinalCounters, point.take layout.logMemory, 0⟩,
        ⟨bytecodeFinalCounters, point.take 19, 0⟩]
    let fp := fingerprints weights (List.replicate 3 0)
      (point.take layout.logMemory) (point.take 19) 0
    let forms0 : List (List Form) := tables.map fun _ => [{}, {}, {}]
    let pushLayout := busLayout [0, layout.logMemory, 19] layout.push
    let pullLayout := busLayout [0, layout.logMemory, 19] layout.pull
    let countLayout := busLayout [] layout.count
    let bus : BusResult :=
      match accumulateSide forms0 0 layout.push pushLayout
          (fp (gpow 0) 1 1) weights beta point ([0, 0, 1].getD 0 0) with
      | (forms1, total0) =>
        match accumulateSide forms1 1 layout.pull pullLayout
            (fp (gpow (2 ^ 19 - 1)) 0 0) weights beta point
            ([0, 0, 1].getD 1 0) with
        | (forms2, total1) =>
          match accumulateSide forms2 2 layout.count countLayout [] [1] 0 point
              ([0, 0, 1].getD 2 0) with
          | (forms3, total2) =>
            ⟨claims, point.take 19 ++ slotPoint, 0, point, forms3,
              [total0, total1, total2]⟩
    refine ⟨bus, ?_, ?_⟩
    · unfold verifyBusBalance
      refine Eq.trans (run_bind_some π hrun1) ?_
      refine Eq.trans (run_bind_some π hrun2) ?_
      rw [hdepth]
      refine Eq.trans (run_bind_some π hrun3) ?_
      refine Eq.trans (run_bind_some π (run_require π (by decide) s3)) ?_
      refine Eq.trans (run_bind_some π hrun4) ?_
      refine Eq.trans (run_bind_some π hrun5) ?_
      refine Eq.trans (run_bind_some π hrun6) ?_
      rw [hlogBytecode]
      refine Eq.trans (run_bind_some π hrun7) ?_
      rfl
    · dsimp only [bus]
      simp [List.length_append, List.length_take, hpointlen, depth0_eq, hslotlen]
  exact ⟨bus, s7, hrun, hlen, hproof7, hground7⟩

/-! ## The prefix succeeds; the full deferring verifier then runs out of proof -/

#eval IO.eprintln "STAGE prefix_steps"
theorem prefix_steps (π : KeccakState → Id KeccakState)
    {s : VerifierProgramState} {rest : Bytes}
    (hground : s.sponge.ground = none)
    (hproof : s.proof = proofBytes ++ rest) :
    ∃ bus s1 s2 s3 s4,
      Compile.run π (readAnnouncedSizes guestBytecode) s = some ((layout0, 1), s1) ∧
      Compile.run π (commitStack layout0.stackLog 1 layout0.stackLanes) s1 =
        some ((), s2) ∧
      (∃ ood, Compile.run π (readOod layout0.stackLog) s2 = some (ood, s3)) ∧
      Compile.run π (verifyBusBalance layout0) s3 = some (bus, s4) ∧
      bus.bytecodePoint.length = 23 ∧ s4.proof = rest ∧
      s4.sponge.ground = none := by
  have hz2 : ∀ X : Bytes, zeroScalars 2 ++ X = zeroScalars 1 ++ (zeroScalars 1 ++ X) := by
    intro X
    unfold zeroScalars
    rw [show 24 * 2 = 24 * 1 + 24 * 1 by omega, replicate_add_nat, List.append_assoc]
  obtain ⟨s1, hrun1, hproof1, hground1⟩ := run_readAnnounced π (rest := List.replicate 32 0 ++ zeroScalars 2 ++ enc1 ++ gkrBytes depth0 0 ++ zeroScalars 15 ++ rest) hground
    (by rw [hproof]; simp only [proofBytes, List.append_assoc])
  obtain ⟨s2, hrun2, hproof2, hground2⟩ := run_commitStack π (rest := zeroScalars 2 ++ enc1 ++ gkrBytes depth0 0 ++ zeroScalars 15 ++ rest) hground1
    (by rw [hproof1]; simp only [List.append_assoc])
  obtain ⟨ood, s3, hrun3, hproof3, hground3⟩ := run_readOod π (rest := zeroScalars 1 ++ enc1 ++ gkrBytes depth0 0 ++ zeroScalars 15 ++ rest) hground2
    (by rw [hproof2, hz2]; simp only [List.append_assoc])
  obtain ⟨bus, s4, hrun4, hbuslen, hproof4, hground4⟩ := run_verifyBus π layout0 rfl layout0_logBytecode (rest := rest) hground3
    (by rw [hproof3])
  exact ⟨bus, s1, s2, s3, s4, hrun1, hrun2, ⟨ood, hrun3⟩, hrun4, hbuslen,
    hproof4, hground4⟩

#eval IO.eprintln "STAGE freshPoint_some"
theorem freshPoint_some (iv publicInput : Digest256) :
    ∃ point, freshPoint iv publicInput proofBytes = some point ∧
      point.length = 23 := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, hrun2, ⟨ood, hrun3⟩, hrun4, hbuslen,
    hproof4, hground4⟩ :=
    prefix_steps keccakF1600 (s := ⟨⟨keccakF1600 (seedInput iv publicInput), [],
      none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by rw [List.append_nil])
  refine ⟨bus.bytecodePoint, ?_, hbuslen⟩
  have hrun : Compile.run (m := Id) keccakF1600 (do
        let (layout, logInverseRate) ← readAnnouncedSizes guestBytecode
        commitStack layout.stackLog logInverseRate layout.stackLanes
        let _ ← readOod layout.stackLog
        let bus ← verifyBusBalance layout
        return bus.bytecodePoint)
      ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proofBytes, [], {}⟩ =
      some (bus.bytecodePoint, s4) := by
    refine Eq.trans (run_bind_some _ hrun1) ?_
    refine Eq.trans (run_bind_some _ hrun2) ?_
    refine Eq.trans (run_bind_some _ hrun3) ?_
    refine Eq.trans (run_bind_some _ hrun4) ?_
    rfl
  simp only [freshPoint, hrun]
  rfl
#eval IO.eprintln "STAGE announced_isSome"
theorem announced_isSome :
    (announcedLayoutAndRate guestBytecode proofBytes).isSome = true := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, -, -, -, -, -, -⟩ :=
    prefix_steps (fun _ => (default : Id KeccakState))
      (s := ⟨⟨default, [], none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by rw [List.append_nil])
  unfold announcedLayoutAndRate Compile.runPure
  rw [hrun1]
  rfl

#eval IO.eprintln "STAGE run_readScalar_empty"
theorem run_readScalar_empty (π : KeccakState → Id KeccakState)
    {s : VerifierProgramState} (hproof : s.proof = []) :
    Compile.run π VerifierProgram.readScalar s = none := by
  unfold VerifierProgram.readScalar Compile.run
  simp only [hproof, takeScalar, takeWord, takeBytes, List.take_nil, List.length_nil, List.drop_nil]
  rfl

#eval IO.eprintln "STAGE tablePhase_none"
set_option maxRecDepth 100000 in
theorem tablePhase_none (π : KeccakState → Id KeccakState) (layout : Layout)
    (hheights : layout.tableLogHeights = [0, 0, 0, 0, 0, 9]) (bus : BusResult)
    {s : VerifierProgramState} (hproof : s.proof = []) :
    Compile.run π (tablePhase layout bus) s = none := by
  obtain ⟨xi, s1, hrun1, hproof1, -⟩ := run_sample π s
  unfold tablePhase
  refine Eq.trans (run_bind_some π hrun1) ?_
  unfold tableSumcheck
  rw [hheights]
  show Compile.run π ((sumcheck _ 4 (List.replicate
      ([0, 0, 0, 0, 0, 9].foldl max 0) none)).bind fun _ => _) s1 = none
  apply run_bind_none π
  unfold sumcheck
  show Compile.run π ((sumcheckRoundPoly 4 _ none).bind fun _ => _) s1 = none
  apply run_bind_none π
  unfold sumcheckRoundPoly
  show Compile.run π (VerifierProgram.readScalar.bind fun _ => _) s1 = none
  apply run_bind_none π
  exact run_readScalar_empty π (by rw [hproof1, hproof])
#eval IO.eprintln "STAGE verifyExecution_none"
theorem verifyExecution_none (π : KeccakState → Id KeccakState)
    (publicInput : Digest256) (claim : BytecodeClaim)
    {s s1 s2 s3 s4 : VerifierProgramState} {bus : BusResult} {ood : StackClaim}
    (hrun1 : Compile.run π (readAnnouncedSizes guestBytecode) s =
      some ((layout0, 1), s1))
    (hrun2 : Compile.run π (commitStack layout0.stackLog 1 layout0.stackLanes) s1 =
      some ((), s2))
    (hrun3 : Compile.run π (readOod layout0.stackLog) s2 = some (ood, s3))
    (hrun4 : Compile.run π (verifyBusBalance layout0) s3 = some (bus, s4))
    (hproof4 : s4.proof = []) :
    Compile.run π
      (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput) s =
      none := by
  show Compile.run π (do
        let (layout, logInverseRate) ← readAnnouncedSizes guestBytecode
        commitStack layout.stackLog logInverseRate layout.stackLanes
        let ood ← readOod layout.stackLog
        let bus ← verifyBusBalance layout
        let evaluations ← tablePhase layout bus
        let claims := bus.claims ++ tableColumnClaims evaluations
        let publicClaims ← publicInputPhase layout publicInput
        let claims := claims ++ publicClaims
        let (opening, slices) ← keccakPhase layout evaluations
        let (target, weight) ← ringSwitch opening slices
        verifyStackedOpening layout.stackLog logInverseRate
          (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])
        claimedBytecodeValue claim layout.bytecode bus.bytecodePoint bus.bytecodeValue) s =
      none
  refine Eq.trans (run_bind_some π hrun1) ?_
  refine Eq.trans (run_bind_some π hrun2) ?_
  refine Eq.trans (run_bind_some π hrun3) ?_
  refine Eq.trans (run_bind_some π hrun4) ?_
  apply run_bind_none π
  exact tablePhase_none π layout0 layout0_tableLogHeights bus hproof4

#eval IO.eprintln "STAGE runProof_false_of_none"
theorem runProof_false_of_none (π : KeccakState → Id KeccakState)
    (program : VerifierProgram Unit) (seed : KeccakState) (proof : Proof)
    (hnone : Compile.run π program ⟨⟨seed, [], none⟩, proof, [], {}⟩ = none) :
    Id.run (Compile.runProof π program seed proof) = false := by
  unfold Compile.runProof
  dsimp only [Bind.bind, Id, pure, Id.run]
  rw [hnone]
#eval IO.eprintln "STAGE verifyDeferred_false_of_none"
theorem verifyDeferred_false_of_none (iv publicInput : Digest256)
    (claim : BytecodeClaim)
    (hnone : Compile.run (m := Id) keccakF1600
      (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput)
      ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proofBytes, [], {}⟩ =
      none) :
    verifyDeferred guestBytecode iv publicInput claim proofBytes = false := by
  simp only [verifyDeferred, verifyDeferredWith]
  show Id.run (Compile.runProof (m := Id) keccakF1600
      (verifyExecution (claimedBytecodeValue claim) guestBytecode publicInput)
      (keccakF1600 (seedInput iv publicInput)) proofBytes) = false
  exact runProof_false_of_none keccakF1600 _ _ proofBytes hnone
#eval IO.eprintln "STAGE verifyDeferred_false"
theorem verifyDeferred_false (iv publicInput : Digest256) (claim : BytecodeClaim) :
    verifyDeferred guestBytecode iv publicInput claim proofBytes = false := by
  obtain ⟨bus, s1, s2, s3, s4, hrun1, hrun2, ⟨ood, hrun3⟩, hrun4, hbuslen,
    hproof4, hground4⟩ :=
    prefix_steps keccakF1600 (s := ⟨⟨keccakF1600 (seedInput iv publicInput), [],
      none⟩, proofBytes, [], {}⟩) (rest := []) rfl (by rw [List.append_nil])
  have hnone := verifyExecution_none keccakF1600 publicInput claim hrun1 hrun2 hrun3 hrun4 hproof4
  exact verifyDeferred_false_of_none iv publicInput claim hnone

/-! ## Assemble accepts the child; two `NodeRelation` components fail -/

#eval IO.eprintln "STAGE childClaims"
def childClaims : AggregateClaims := ⟨[], [], some (Vector.replicate 32 0)⟩
#eval IO.eprintln "STAGE childProof"
def childProof : AggregateProof := ⟨honestClaim (List.replicate 24 0), proofBytes⟩
#eval IO.eprintln "STAGE iv0"
def iv0 : Digest256 := deployedIv Guest.guestProgram
#eval IO.eprintln "STAGE childStatement"
def childStatement : NodeStatement :=
  ⟨childClaims.nodeClaims, honestClaim (List.replicate 24 0)⟩
#eval IO.eprintln "STAGE point23"
def point23 : List E :=
  (freshPoint iv0 (statementDigest iv0 childStatement) proofBytes).getD []

#eval IO.eprintln "STAGE freshPoint_eq"
theorem freshPoint_eq : freshPoint iv0 (statementDigest iv0 childStatement) proofBytes =
    some point23 ∧ point23.length = 23 := by
  obtain ⟨point, hpoint, hlen⟩ := freshPoint_some iv0 (statementDigest iv0 childStatement)
  unfold point23
  rw [hpoint]
  exact ⟨rfl, hlen⟩

#eval IO.eprintln "STAGE childW"
def childW : Child := ⟨childStatement, honestClaim point23, proofBytes⟩
#eval IO.eprintln "STAGE batchResult"
def batchResult : BatchingHints × BytecodeClaim :=
  Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
    [⟨statementDigest iv0 childW.statement, childW.freshClaim,
      childW.statement.deferredClaim⟩]
#eval IO.eprintln "STAGE claimsOut"
def claimsOut : AggregateClaims := childClaims
#eval IO.eprintln "STAGE statementOut"
def statementOut : NodeStatement := ⟨claimsOut.nodeClaims, batchResult.2⟩
#eval IO.eprintln "STAGE witnessOut"
def witnessOut : NodeWitness := ⟨[childW], [], [], none, batchResult.1⟩

#eval IO.eprintln "STAGE child_eq"
theorem child_eq :
    child (deployedIv Guest.guestProgram) childClaims childProof = some childW := by
  unfold child
  show (do
      let statement : NodeStatement := childStatement
      let point ← freshPoint iv0 (statementDigest iv0 childStatement) proofBytes
      pure ⟨statement, honestClaim point, proofBytes⟩) = some childW
  rw [freshPoint_eq.1]
  rfl

#eval IO.eprintln "STAGE sortDedup_nil"
theorem sortDedup_nil {α : Type} (key : α → List UInt8) :
    sortDedup key [] = [] := by unfold sortDedup; simp [sortDedup.dedup]

#eval IO.eprintln "STAGE honest_value"
theorem honest_value (point : List E) :
    (honestClaim point).bytecodeValue =
      multilinearEval (guestBytecode.map ofK) point := rfl

#eval IO.eprintln "STAGE honest_point"
theorem honest_point (point : List E) :
    (honestClaim point).bytecodePoint = point := rfl

#eval IO.eprintln "STAGE assemble_general"
theorem assemble_general (claims : AggregateClaims) (proof : AggregateProof)
    (root : Vector UInt8 32) (childW' : Child) (hints : BatchingHints)
    (deferred : BytecodeClaim)
    (hxmss : claims.xmss = []) (hsphincs : claims.sphincs = [])
    (hda : claims.daCommitment = some root)
    (hvalue : proof.deferredClaim.bytecodeValue =
      multilinearEval (guestBytecode.map ofK) proof.deferredClaim.bytecodePoint)
    (hannounced : (announcedLayoutAndRate guestBytecode proof.proof).isSome = true)
    (hchild : child iv0 claims proof = some childW')
    (hbatch : Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
      [⟨statementDigest iv0 childW'.statement, childW'.freshClaim,
        childW'.statement.deferredClaim⟩] = (hints, deferred)) :
    assemble [(claims, proof)] [] [] none .all 1 =
      .ok (⟨[], [], some root⟩, ⟨(⟨[], [], some root⟩ : AggregateClaims).nodeClaims,
        deferred⟩, ⟨[childW'], [], [], none, hints⟩) := by
  unfold assemble
  simp [publishedDaRoot, published, sortDedup_nil, AggregateClaims.Sorted,
    StrictlySorted, nodeWeight, nodeBudget, Guest.Batch.maxRecursions,
    hxmss, hsphincs, hda, hvalue, hannounced]
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [if_neg (by simp)]
  unfold iv0 at hchild hbatch
  rw [hchild]
  simp only [Option.bind_some]
  rw [if_neg (by simp)]
  simp only [List.map_cons, List.map_nil]
  rw [hbatch]

#eval IO.eprintln "STAGE assemble_of"
set_option maxHeartbeats 400000 in
set_option maxRecDepth 1000000 in
theorem assemble_of (hints : BatchingHints) (deferred : BytecodeClaim)
    (hbatch : Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
      [⟨statementDigest iv0 childW.statement, childW.freshClaim,
        childW.statement.deferredClaim⟩] = (hints, deferred)) :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (⟨[], [], some (Vector.replicate 32 0)⟩,
        ⟨(⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims).nodeClaims,
          deferred⟩, ⟨[childW], [], [], none, hints⟩) :=
  assemble_general childClaims childProof (Vector.replicate 32 0) childW hints
    deferred rfl rfl rfl (honest_value _) announced_isSome child_eq hbatch
#eval IO.eprintln "STAGE assemble_eq"
set_option maxRecDepth 100000 in
theorem assemble_eq :
    assemble [(childClaims, childProof)] [] [] none .all 1 =
      .ok (⟨[], [], some (Vector.replicate 32 0)⟩,
        ⟨(⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims).nodeClaims,
          batchResult.2⟩, ⟨[childW], [], [], none, batchResult.1⟩) :=
  assemble_of batchResult.1 batchResult.2 (by
    unfold batchResult
    cases Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
      [⟨statementDigest iv0 childW.statement, childW.freshClaim,
        childW.statement.deferredClaim⟩] <;> rfl)
#eval IO.eprintln "STAGE childrenProven_not_of"
theorem childrenProven_not_of (hints : BatchingHints) :
    ¬ ChildrenProven guestBytecode iv0 ⟨[childW], [], [], none, hints⟩ := by
  intro h
  have hchild := h childW (by simp)
  unfold childW at hchild
  rw [verifyDeferred_false] at hchild
  exact Bool.false_ne_true hchild

#eval IO.eprintln "STAGE childrenProven_not"
theorem childrenProven_not : ¬ ChildrenProven guestBytecode iv0 ⟨[childW], [], [], none, batchResult.1⟩ :=
  childrenProven_not_of batchResult.1

#eval IO.eprintln "STAGE deferredClaimBatched_not_of"
theorem deferredClaimBatched_not_of (hints : BatchingHints)
    (statement : NodeStatement) :
    ¬ DeferredClaimBatched guestBytecode iv0 statement
      ⟨[childW], [], [], none, hints⟩ := by
  intro h
  unfold DeferredClaimBatched at h
  rw [if_neg (by simp)] at h
  have hbatch : Guest.Batch.batch (Nat.log2 guestBytecode.length)
      ((⟨[childW], [], [], none, hints⟩ : NodeWitness).childClaims iv0)
      hints = none := by
    unfold Guest.Batch.batch Guest.Batch.batchWith
    refine Eq.trans (if_neg ?_) rfl
    intro hgate
    have hmem : (⟨statementDigest iv0 childStatement, honestClaim point23,
        honestClaim (List.replicate 24 0)⟩ : ChildClaims) ∈
        (⟨[childW], [], [], none, hints⟩ : NodeWitness).childClaims iv0 := by
      simp [NodeWitness.childClaims, childW, childStatement]
    have hlen := (hgate.2.2 _ hmem).2
    rw [guestBytecode_length] at hlen
    exact absurd hlen (by decide +kernel)
  rw [hbatch] at h
  exact absurd h (by simp)

#eval IO.eprintln "STAGE deferredClaimBatched_not"
set_option maxRecDepth 100000 in
theorem deferredClaimBatched_not :
    ¬ DeferredClaimBatched guestBytecode iv0
      ⟨(⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims).nodeClaims,
        batchResult.2⟩ ⟨[childW], [], [], none, batchResult.1⟩ :=
  deferredClaimBatched_not_of batchResult.1 _

#eval IO.eprintln "STAGE witness_children_length"
theorem witness_children_length : (⟨[childW], [], [], none, batchResult.1⟩ : NodeWitness).children.length = 1 := rfl
#eval IO.eprintln "STAGE childProof_point_length"
theorem childProof_point_length :
    childProof.deferredClaim.bytecodePoint.length = 24 := rfl
#eval IO.eprintln "STAGE childProof_proof_length"
theorem childProof_proof_length : childProof.proof.length = 12176 :=
  proofBytes_length
#eval IO.eprintln "STAGE witness_fresh_length_of"
set_option maxHeartbeats 400000 in
set_option maxRecDepth 1000000 in
theorem witness_fresh_length_of (hints : BatchingHints) :
    ∀ c ∈ (⟨[childW], [], [], none, hints⟩ : NodeWitness).children,
      c.freshClaim.bytecodePoint.length = 23 := by
  intro c hc
  have hcc : c = childW := List.mem_singleton.mp hc
  rw [hcc]
  have hpoint : childW.freshClaim.bytecodePoint = point23 := honest_point point23
  rw [hpoint]
  exact freshPoint_eq.2

#eval IO.eprintln "STAGE witness_fresh_length"
theorem witness_fresh_length :
    ∀ c ∈ (⟨[childW], [], [], none, batchResult.1⟩ : NodeWitness).children,
      c.freshClaim.bytecodePoint.length = 23 :=
  witness_fresh_length_of batchResult.1
end Aux

namespace Contribution

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Aggregate

#eval IO.eprintln "STAGE result"
set_option maxRecDepth 100000 in
theorem result :
    ∃ (cc : AggregateClaims) (cp : AggregateProof)
        (cl : AggregateClaims) (st : NodeStatement)
        (wi : NodeWitness),
      assemble [(cc, cp)] [] [] none .all 1 =
          .ok (cl, st, wi) ∧
        wi.children.length = 1 ∧
        cp.deferredClaim.bytecodePoint.length = 24 ∧
        cp.proof.length = 12176 ∧
        (∀ c ∈ wi.children, c.freshClaim.bytecodePoint.length = 23) ∧
        ¬ ChildrenProven guestBytecode (deployedIv Guest.guestProgram) wi ∧
        ¬ DeferredClaimBatched guestBytecode (deployedIv Guest.guestProgram)
          st wi :=
  ⟨Aux.childClaims, Aux.childProof,
    ⟨[], [], some (Vector.replicate 32 0)⟩,
    ⟨(⟨[], [], some (Vector.replicate 32 0)⟩ : AggregateClaims).nodeClaims,
      Aux.batchResult.2⟩, ⟨[Aux.childW], [], [], none, Aux.batchResult.1⟩,
    Aux.assemble_eq, Aux.witness_children_length,
    Aux.childProof_point_length, Aux.childProof_proof_length,
    Aux.witness_fresh_length, Aux.childrenProven_not,
    Aux.deferredClaimBatched_not⟩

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
