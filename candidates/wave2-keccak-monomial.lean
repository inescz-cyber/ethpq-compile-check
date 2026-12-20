import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import EthLib.Cryptography.Proofs.Models.KeccakBits
import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Contribution

open EthLib.Cryptography.Models.KeccakBits

/-- One row of the chi layer: output bit at column `x` from the five
row bits `s0 .. s4`. -/
def chiBit (s0 s1 s2 s3 s4 : Bool) (x : Fin 5) : Bool :=
  if x = 0 then s0 ^^ ((!s1) && s2)
  else if x = 1 then s1 ^^ ((!s2) && s3)
  else if x = 2 then s2 ^^ ((!s3) && s4)
  else if x = 3 then s3 ^^ ((!s4) && s0)
  else s4 ^^ ((!s0) && s1)

/-- Row bit of the `k`-fold chi iterate. -/
def powBit : Nat → Bool → Bool → Bool → Bool → Bool → Fin 5 → Bool
  | 0, s0, s1, s2, s3, s4, x =>
      if x = 0 then s0
      else if x = 1 then s1
      else if x = 2 then s2
      else if x = 3 then s3
      else s4
  | k + 1, s0, s1, s2, s3, s4, x =>
      chiBit (powBit k s0 s1 s2 s3 s4 0) (powBit k s0 s1 s2 s3 s4 1)
        (powBit k s0 s1 s2 s3 s4 2) (powBit k s0 s1 s2 s3 s4 3)
        (powBit k s0 s1 s2 s3 s4 4) x

theorem chi_bit (s : State) (x : Fin 5) (y : Fin 5) (z : Fin 64) :
    chi s x y z =
      chiBit (s 0 y z) (s 1 y z) (s 2 y z) (s 3 y z) (s 4 y z) x := by
  fin_cases x <;> rfl

theorem pow_bit (k : Nat) (s : State) (x : Fin 5) (y : Fin 5) (z : Fin 64) :
    (chi^[k] s) x y z =
      powBit k (s 0 y z) (s 1 y z) (s 2 y z) (s 3 y z) (s 4 y z) x := by
  induction k generalizing s x with
  | zero =>
      fin_cases x <;> rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', chi_bit, ih, ih, ih, ih, ih]
      rfl

theorem chi_pow_four (s : State) : chi^[4] s = s := by
  funext x y z
  rw [pow_bit]
  fin_cases x <;>
    cases h0 : s 0 y z <;> cases h1 : s 1 y z <;> cases h2 : s 2 y z <;>
    cases h3 : s 3 y z <;> cases h4 : s 4 y z <;>
    simp [powBit, chiBit, h0, h1, h2, h3, h4]

/-- Generic one-way tensor lemma over the 320 row positions `(y, z)`:
a row task with symbol type `S`, row classifier `sym`, representatives
`rep`, row decoder `decRow` and row target `tgt`, where Alice holds the
columns with `colsA x = true`, has exact message alphabet
`Fintype.card S ^ 320`. The upper bound sends one symbol per row
position; the lower bound is the fooling family of representative
states, separated row by row by `hwit`. -/
theorem generic_cut {S O : Type} [Fintype S] (colsA : Fin 5 → Bool)
    (sym : (Fin 5 → Bool) → S) (rep : S → Fin 5 → Bool)
    (decRow : S → (Fin 5 → Bool) → Fin 5 → O)
    (tgt : (Fin 5 → Bool) → Fin 5 → O)
    (hsym : ∀ r r', (∀ x, colsA x = true → r x = r' x) → sym r = sym r')
    (hrep : ∀ s, sym (rep s) = s)
    (hdec : ∀ r q x, colsA x = false →
      decRow (sym r) q x =
        tgt (fun x' => if colsA x' then r x' else q x') x)
    (hwit : ∀ s t, s ≠ t →
      ∃ q x, colsA x = false ∧ decRow s q x ≠ decRow t q x) :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → O),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ x y z, colsA x = true → a x y z = a' x y z) →
        sk a = sk a') ∧
      (∀ a b x, colsA x = false → ∀ y z, dec (sk a) b x y z =
        tgt (fun x' => if colsA x' then a x' y z else b x' y z) x)}
      (Fintype.card S ^ 320) := by
  have hcardS : Fintype.card (Fin 5 → Fin 64 → S) =
      Fintype.card S ^ 320 := by
    rw [Fintype.card_fun, Fintype.card_fun]
    simp only [Fintype.card_fin]
    rw [← pow_mul]
  constructor
  · refine ⟨Fin 5 → Fin 64 → S, inferInstance,
      fun a y z => sym (fun x => a x y z),
      fun s b x y z => decRow (s y z) (fun x' => b x' y z) x,
      hcardS, ?_, ?_⟩
    · intro a a' h
      funext y z
      apply hsym
      intro x hx
      exact h x y z hx
    · intro a b x hx y z
      exact hdec (fun x' => a x' y z) (fun x' => b x' y z) x hx
  · rintro n ⟨M, inst, sk, dec, rfl, hloc, hcorr⟩
    have hinj : Function.Injective
        (fun t : Fin 5 → Fin 64 → S =>
          sk (fun x' y' z' => rep (t y' z') x')) := by
      intro t u htu
      change sk (fun x' y' z' => rep (t y' z') x') =
        sk (fun x' y' z' => rep (u y' z') x') at htu
      funext y z
      by_contra hne
      obtain ⟨q, x, hx, hdiff⟩ := hwit (t y z) (u y z) hne
      let b : State := fun x' y' z' =>
        if y' = y ∧ z' = z then q x' else false
      have key : ∀ v : Fin 5 → Fin 64 → S,
          dec (sk (fun x' y' z' => rep (v y' z') x')) b x y z =
            decRow (v y z) q x := by
        intro v
        rw [hcorr _ b x hx y z]
        have hb : ∀ x', b x' y z = q x' := fun x' => by simp [b]
        simp only [hb]
        rw [← hdec (rep (v y z)) q x hx, hrep]
      have e1 := key t
      have e2 := key u
      rw [htu] at e1
      exact hdiff (e1.symm.trans e2)
    have hle : Fintype.card (Fin 5 → Fin 64 → S) ≤
        @Fintype.card M inst :=
      @Fintype.card_le_of_injective _ _ _ inst _ hinj
    rwa [hcardS] at hle

/-- The one-way task form used in the final statement: Alice holds the
columns with `colsA x = true`, sends one message whose sketch depends
only on her columns, and Bob must output the `chi^[k]` bit on each of
his columns of the columnwise merged state. Exact alphabet `m ^ 320`. -/
def TaskForm (colsA : Fin 5 → Bool) (k m : Nat) : Prop :=
  IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
    (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool),
    @Fintype.card M inst = n ∧
    (∀ a a', (∀ x y z, colsA x = true → a x y z = a' x y z) →
      sk a = sk a') ∧
    (∀ a b x, colsA x = false → ∀ y z, dec (sk a) b x y z =
      (chi^[k] (fun x' y' z' => if colsA x' then a x' y' z'
        else b x' y' z')) x y z)}
    (m ^ 320)

theorem task_of_generic (colsA : Fin 5 → Bool) (k m : Nat)
    (h : IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ x y z, colsA x = true → a x y z = a' x y z) →
        sk a = sk a') ∧
      (∀ a b x, colsA x = false → ∀ y z, dec (sk a) b x y z =
        powBit k ((fun x' => if colsA x' then a x' y z else b x' y z) 0)
          ((fun x' => if colsA x' then a x' y z else b x' y z) 1)
          ((fun x' => if colsA x' then a x' y z else b x' y z) 2)
          ((fun x' => if colsA x' then a x' y z else b x' y z) 3)
          ((fun x' => if colsA x' then a x' y z else b x' y z) 4) x)}
      (m ^ 320)) :
    TaskForm colsA k m := by
  obtain ⟨hmem, hmin⟩ := h
  constructor
  · obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hmem
    refine ⟨M, inst, sk, dec, hcard, hloc, ?_⟩
    intro a b x hx y z
    rw [hcorr a b x hx y z, pow_bit]
  · intro n hn
    apply hmin
    obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hn
    refine ⟨M, inst, sk, dec, hcard, hloc, ?_⟩
    intro a b x hx y z
    rw [hcorr a b x hx y z, pow_bit]

def symS0k2 (a0 : Bool) : Fin 2 :=
  if (a0 = false) then 0
  else 1

def repS0k2 (s : Fin 2) : Bool :=
  if s = 0 then false
  else true

def decS0k2 (s : Fin 2) (b1 b2 b3 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 2 (repS0k2 s) b1 b2 b3 b4 x

theorem row_decS0k2 (a0 b1 b2 b3 b4 : Bool) (x : Fin 5)
    (hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) :
    decS0k2 (symS0k2 a0) b1 b2 b3 b4 x =
      powBit 2 a0 b1 b2 b3 b4 x := by
  rcases hx with rfl | rfl | rfl | rfl <;> cases a0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem sym_repS0k2 (s : Fin 2) :
    symS0k2 (repS0k2 s) = s := by
  fin_cases s <;> rfl

theorem witS0k2 (s t : Fin 2) (h : s ≠ t) :
    ∃ b1 b2 b3 b4 : Bool, ∃ x : Fin 5,
      (x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) ∧
      decS0k2 s b1 b2 b3 b4 x ≠ decS0k2 t b1 b2 b3 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS0k2 : TaskForm (fun x => decide (x = 0)) 2 2 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0)) (fun r => symS0k2 (r 0))
    (fun s x => if x = 0 then (repS0k2 s) else false)
    (fun s q x => decS0k2 s (q 1) (q 2) (q 3) (q 4) x) (fun r x => powBit 2 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS0k2 (r 0) = symS0k2 (r' 0)
    rw [h 0 (by decide)]
  · intro s
    show symS0k2 (repS0k2 s) = s
    exact sym_repS0k2 s
  · intro r q x hx
    have hx' : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      fin_cases x <;> first | decide | exact absurd hx (by decide)
    show decS0k2 (symS0k2 (r 0)) (q 1) (q 2) (q 3) (q 4) x =
      powBit 2 ((fun x' => if (fun x => decide (x = 0)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0)) x' then r x' else q x') 4) x
    rw [row_decS0k2 (r 0) (q 1) (q 2) (q 3) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b1, b2, b3, b4, x, hx, hd⟩ := witS0k2 s t hst
    refine ⟨fun x' => if x' = 1 then b1 else if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl | rfl | rfl <;> decide
    · show decS0k2 s ((fun x' => if x' = 1 then b1 else if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 1) ((fun x' => if x' = 1 then b1 else if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 1 then b1 else if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 1 then b1 else if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x ≠
        decS0k2 t ((fun x' => if x' = 1 then b1 else if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 1) ((fun x' => if x' = 1 then b1 else if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 1 then b1 else if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 1 then b1 else if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS01k1 (a0 a1 : Bool) : Fin 3 :=
  if (a0 = false ∧ a1 = false) then 0
  else if (a0 = false ∧ a1 = true) then 1
  else 2

def repS01k1 (s : Fin 3) : Bool × Bool :=
  if s = 0 then (false, false)
  else if s = 1 then (false, true)
  else (true, false)

def decS01k1 (s : Fin 3) (b2 b3 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 1 (repS01k1 s).1 (repS01k1 s).2 b2 b3 b4 x

theorem row_decS01k1 (a0 a1 b2 b3 b4 : Bool) (x : Fin 5)
    (hx : x = 2 ∨ x = 3 ∨ x = 4) :
    decS01k1 (symS01k1 a0 a1) b2 b3 b4 x =
      powBit 1 a0 a1 b2 b3 b4 x := by
  rcases hx with rfl | rfl | rfl <;> cases a0 <;> cases a1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem sym_repS01k1 (s : Fin 3) :
    symS01k1 (repS01k1 s).1 (repS01k1 s).2 = s := by
  fin_cases s <;> rfl

theorem witS01k1 (s t : Fin 3) (h : s ≠ t) :
    ∃ b2 b3 b4 : Bool, ∃ x : Fin 5,
      (x = 2 ∨ x = 3 ∨ x = 4) ∧
      decS01k1 s b2 b3 b4 x ≠ decS01k1 t b2 b3 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS01k1 : TaskForm (fun x => decide (x = 0 ∨ x = 1)) 1 3 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 1)) (fun r => symS01k1 (r 0) (r 1))
    (fun s x => if x = 0 then (repS01k1 s).1 else if x = 1 then (repS01k1 s).2 else false)
    (fun s q x => decS01k1 s (q 2) (q 3) (q 4) x) (fun r x => powBit 1 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS01k1 (r 0) (r 1) = symS01k1 (r' 0) (r' 1)
    rw [h 0 (by decide), h 1 (by decide)]
  · intro s
    show symS01k1 (repS01k1 s).1 (repS01k1 s).2 = s
    exact sym_repS01k1 s
  · intro r q x hx
    have hx' : x = 2 ∨ x = 3 ∨ x = 4 := by
      fin_cases x <;> first | decide | exact absurd hx (by decide)
    show decS01k1 (symS01k1 (r 0) (r 1)) (q 2) (q 3) (q 4) x =
      powBit 1 ((fun x' => if (fun x => decide (x = 0 ∨ x = 1)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1)) x' then r x' else q x') 4) x
    rw [row_decS01k1 (r 0) (r 1) (q 2) (q 3) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b2, b3, b4, x, hx, hd⟩ := witS01k1 s t hst
    refine ⟨fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl | rfl <;> decide
    · show decS01k1 s ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x ≠
        decS01k1 t ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS01k2 (a0 a1 : Bool) : Fin 4 :=
  if (a0 = false ∧ a1 = false) then 0
  else if (a0 = false ∧ a1 = true) then 1
  else if (a0 = true ∧ a1 = false) then 2
  else 3

def repS01k2 (s : Fin 4) : Bool × Bool :=
  if s = 0 then (false, false)
  else if s = 1 then (false, true)
  else if s = 2 then (true, false)
  else (true, true)

def decS01k2 (s : Fin 4) (b2 b3 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 2 (repS01k2 s).1 (repS01k2 s).2 b2 b3 b4 x

theorem row_decS01k2 (a0 a1 b2 b3 b4 : Bool) (x : Fin 5)
    (hx : x = 2 ∨ x = 3 ∨ x = 4) :
    decS01k2 (symS01k2 a0 a1) b2 b3 b4 x =
      powBit 2 a0 a1 b2 b3 b4 x := by
  rcases hx with rfl | rfl | rfl <;> cases a0 <;> cases a1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem sym_repS01k2 (s : Fin 4) :
    symS01k2 (repS01k2 s).1 (repS01k2 s).2 = s := by
  fin_cases s <;> rfl

theorem witS01k2 (s t : Fin 4) (h : s ≠ t) :
    ∃ b2 b3 b4 : Bool, ∃ x : Fin 5,
      (x = 2 ∨ x = 3 ∨ x = 4) ∧
      decS01k2 s b2 b3 b4 x ≠ decS01k2 t b2 b3 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS01k2 : TaskForm (fun x => decide (x = 0 ∨ x = 1)) 2 4 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 1)) (fun r => symS01k2 (r 0) (r 1))
    (fun s x => if x = 0 then (repS01k2 s).1 else if x = 1 then (repS01k2 s).2 else false)
    (fun s q x => decS01k2 s (q 2) (q 3) (q 4) x) (fun r x => powBit 2 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS01k2 (r 0) (r 1) = symS01k2 (r' 0) (r' 1)
    rw [h 0 (by decide), h 1 (by decide)]
  · intro s
    show symS01k2 (repS01k2 s).1 (repS01k2 s).2 = s
    exact sym_repS01k2 s
  · intro r q x hx
    have hx' : x = 2 ∨ x = 3 ∨ x = 4 := by
      fin_cases x <;> first | decide | exact absurd hx (by decide)
    show decS01k2 (symS01k2 (r 0) (r 1)) (q 2) (q 3) (q 4) x =
      powBit 2 ((fun x' => if (fun x => decide (x = 0 ∨ x = 1)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1)) x' then r x' else q x') 4) x
    rw [row_decS01k2 (r 0) (r 1) (q 2) (q 3) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b2, b3, b4, x, hx, hd⟩ := witS01k2 s t hst
    refine ⟨fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl | rfl <;> decide
    · show decS01k2 s ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x ≠
        decS01k2 t ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 2 then b2 else if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS02k1 (a0 a2 : Bool) : Fin 4 :=
  if (a0 = false ∧ a2 = false) then 0
  else if (a0 = false ∧ a2 = true) then 1
  else if (a0 = true ∧ a2 = false) then 2
  else 3

def repS02k1 (s : Fin 4) : Bool × Bool :=
  if s = 0 then (false, false)
  else if s = 1 then (false, true)
  else if s = 2 then (true, false)
  else (true, true)

def decS02k1 (s : Fin 4) (b1 b3 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 1 (repS02k1 s).1 b1 (repS02k1 s).2 b3 b4 x

theorem row_decS02k1 (a0 a2 b1 b3 b4 : Bool) (x : Fin 5)
    (hx : x = 1 ∨ x = 3 ∨ x = 4) :
    decS02k1 (symS02k1 a0 a2) b1 b3 b4 x =
      powBit 1 a0 b1 a2 b3 b4 x := by
  rcases hx with rfl | rfl | rfl <;> cases a0 <;> cases a2 <;> cases b1 <;> cases b3 <;> cases b4 <;> decide

theorem sym_repS02k1 (s : Fin 4) :
    symS02k1 (repS02k1 s).1 (repS02k1 s).2 = s := by
  fin_cases s <;> rfl

theorem witS02k1 (s t : Fin 4) (h : s ≠ t) :
    ∃ b1 b3 b4 : Bool, ∃ x : Fin 5,
      (x = 1 ∨ x = 3 ∨ x = 4) ∧
      decS02k1 s b1 b3 b4 x ≠ decS02k1 t b1 b3 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS02k1 : TaskForm (fun x => decide (x = 0 ∨ x = 2)) 1 4 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 2)) (fun r => symS02k1 (r 0) (r 2))
    (fun s x => if x = 0 then (repS02k1 s).1 else if x = 2 then (repS02k1 s).2 else false)
    (fun s q x => decS02k1 s (q 1) (q 3) (q 4) x) (fun r x => powBit 1 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS02k1 (r 0) (r 2) = symS02k1 (r' 0) (r' 2)
    rw [h 0 (by decide), h 2 (by decide)]
  · intro s
    show symS02k1 (repS02k1 s).1 (repS02k1 s).2 = s
    exact sym_repS02k1 s
  · intro r q x hx
    have hx' : x = 1 ∨ x = 3 ∨ x = 4 := by
      fin_cases x <;> first | decide | exact absurd hx (by decide)
    show decS02k1 (symS02k1 (r 0) (r 2)) (q 1) (q 3) (q 4) x =
      powBit 1 ((fun x' => if (fun x => decide (x = 0 ∨ x = 2)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 2)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 2)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 2)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 2)) x' then r x' else q x') 4) x
    rw [row_decS02k1 (r 0) (r 2) (q 1) (q 3) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b1, b3, b4, x, hx, hd⟩ := witS02k1 s t hst
    refine ⟨fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl | rfl <;> decide
    · show decS02k1 s ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 1) ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x ≠
        decS02k1 t ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 1) ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS02k2 (a0 a2 : Bool) : Fin 3 :=
  if (a0 = false ∧ a2 = false) then 0
  else if (a0 = false ∧ a2 = true) ∨ (a0 = true ∧ a2 = true) then 1
  else 2

def repS02k2 (s : Fin 3) : Bool × Bool :=
  if s = 0 then (false, false)
  else if s = 1 then (false, true)
  else (true, false)

def decS02k2 (s : Fin 3) (b1 b3 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 2 (repS02k2 s).1 b1 (repS02k2 s).2 b3 b4 x

theorem row_decS02k2 (a0 a2 b1 b3 b4 : Bool) (x : Fin 5)
    (hx : x = 1 ∨ x = 3 ∨ x = 4) :
    decS02k2 (symS02k2 a0 a2) b1 b3 b4 x =
      powBit 2 a0 b1 a2 b3 b4 x := by
  rcases hx with rfl | rfl | rfl <;> cases a0 <;> cases a2 <;> cases b1 <;> cases b3 <;> cases b4 <;> decide

theorem sym_repS02k2 (s : Fin 3) :
    symS02k2 (repS02k2 s).1 (repS02k2 s).2 = s := by
  fin_cases s <;> rfl

theorem witS02k2 (s t : Fin 3) (h : s ≠ t) :
    ∃ b1 b3 b4 : Bool, ∃ x : Fin 5,
      (x = 1 ∨ x = 3 ∨ x = 4) ∧
      decS02k2 s b1 b3 b4 x ≠ decS02k2 t b1 b3 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS02k2 : TaskForm (fun x => decide (x = 0 ∨ x = 2)) 2 3 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 2)) (fun r => symS02k2 (r 0) (r 2))
    (fun s x => if x = 0 then (repS02k2 s).1 else if x = 2 then (repS02k2 s).2 else false)
    (fun s q x => decS02k2 s (q 1) (q 3) (q 4) x) (fun r x => powBit 2 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS02k2 (r 0) (r 2) = symS02k2 (r' 0) (r' 2)
    rw [h 0 (by decide), h 2 (by decide)]
  · intro s
    show symS02k2 (repS02k2 s).1 (repS02k2 s).2 = s
    exact sym_repS02k2 s
  · intro r q x hx
    have hx' : x = 1 ∨ x = 3 ∨ x = 4 := by
      fin_cases x <;> first | decide | exact absurd hx (by decide)
    show decS02k2 (symS02k2 (r 0) (r 2)) (q 1) (q 3) (q 4) x =
      powBit 2 ((fun x' => if (fun x => decide (x = 0 ∨ x = 2)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 2)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 2)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 2)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 2)) x' then r x' else q x') 4) x
    rw [row_decS02k2 (r 0) (r 2) (q 1) (q 3) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b1, b3, b4, x, hx, hd⟩ := witS02k2 s t hst
    refine ⟨fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl | rfl <;> decide
    · show decS02k2 s ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 1) ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x ≠
        decS02k2 t ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 1) ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 1 then b1 else if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS012k1 (a0 a1 a2 : Bool) : Fin 3 :=
  if (a0 = false ∧ a1 = false ∧ a2 = false) ∨ (a0 = false ∧ a1 = false ∧ a2 = true) then 0
  else if (a0 = false ∧ a1 = true ∧ a2 = false) ∨ (a0 = false ∧ a1 = true ∧ a2 = true) then 1
  else 2

def repS012k1 (s : Fin 3) : Bool × Bool × Bool :=
  if s = 0 then (false, false, false)
  else if s = 1 then (false, true, false)
  else (true, false, false)

def decS012k1 (s : Fin 3) (b3 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 1 (repS012k1 s).1 (repS012k1 s).2.1 (repS012k1 s).2.2 b3 b4 x

theorem row_decS012k1 (a0 a1 a2 b3 b4 : Bool) (x : Fin 5)
    (hx : x = 3 ∨ x = 4) :
    decS012k1 (symS012k1 a0 a1 a2) b3 b4 x =
      powBit 1 a0 a1 a2 b3 b4 x := by
  rcases hx with rfl | rfl <;> cases a0 <;> cases a1 <;> cases a2 <;> cases b3 <;> cases b4 <;> decide

theorem sym_repS012k1 (s : Fin 3) :
    symS012k1 (repS012k1 s).1 (repS012k1 s).2.1 (repS012k1 s).2.2 = s := by
  fin_cases s <;> rfl

theorem witS012k1 (s t : Fin 3) (h : s ≠ t) :
    ∃ b3 b4 : Bool, ∃ x : Fin 5,
      (x = 3 ∨ x = 4) ∧
      decS012k1 s b3 b4 x ≠ decS012k1 t b3 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS012k1 : TaskForm (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) 1 3 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) (fun r => symS012k1 (r 0) (r 1) (r 2))
    (fun s x => if x = 0 then (repS012k1 s).1 else if x = 1 then (repS012k1 s).2.1 else if x = 2 then (repS012k1 s).2.2 else false)
    (fun s q x => decS012k1 s (q 3) (q 4) x) (fun r x => powBit 1 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS012k1 (r 0) (r 1) (r 2) = symS012k1 (r' 0) (r' 1) (r' 2)
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  · intro s
    show symS012k1 (repS012k1 s).1 (repS012k1 s).2.1 (repS012k1 s).2.2 = s
    exact sym_repS012k1 s
  · intro r q x hx
    have hx' : x = 3 ∨ x = 4 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
    show decS012k1 (symS012k1 (r 0) (r 1) (r 2)) (q 3) (q 4) x =
      powBit 1 ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 4) x
    rw [row_decS012k1 (r 0) (r 1) (r 2) (q 3) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b3, b4, x, hx, hd⟩ := witS012k1 s t hst
    refine ⟨fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · show decS012k1 s ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x ≠
        decS012k1 t ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS012k2 (a0 a1 a2 : Bool) : Fin 3 :=
  if (a0 = false ∧ a1 = false ∧ a2 = false) ∨ (a0 = false ∧ a1 = true ∧ a2 = false) then 0
  else if (a0 = false ∧ a1 = false ∧ a2 = true) ∨ (a0 = true ∧ a1 = false ∧ a2 = true) then 1
  else 2

def repS012k2 (s : Fin 3) : Bool × Bool × Bool :=
  if s = 0 then (false, false, false)
  else if s = 1 then (false, false, true)
  else (false, true, true)

def decS012k2 (s : Fin 3) (b3 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 2 (repS012k2 s).1 (repS012k2 s).2.1 (repS012k2 s).2.2 b3 b4 x

theorem row_decS012k2 (a0 a1 a2 b3 b4 : Bool) (x : Fin 5)
    (hx : x = 3 ∨ x = 4) :
    decS012k2 (symS012k2 a0 a1 a2) b3 b4 x =
      powBit 2 a0 a1 a2 b3 b4 x := by
  rcases hx with rfl | rfl <;> cases a0 <;> cases a1 <;> cases a2 <;> cases b3 <;> cases b4 <;> decide

theorem sym_repS012k2 (s : Fin 3) :
    symS012k2 (repS012k2 s).1 (repS012k2 s).2.1 (repS012k2 s).2.2 = s := by
  fin_cases s <;> rfl

theorem witS012k2 (s t : Fin 3) (h : s ≠ t) :
    ∃ b3 b4 : Bool, ∃ x : Fin 5,
      (x = 3 ∨ x = 4) ∧
      decS012k2 s b3 b4 x ≠ decS012k2 t b3 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS012k2 : TaskForm (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) 2 3 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) (fun r => symS012k2 (r 0) (r 1) (r 2))
    (fun s x => if x = 0 then (repS012k2 s).1 else if x = 1 then (repS012k2 s).2.1 else if x = 2 then (repS012k2 s).2.2 else false)
    (fun s q x => decS012k2 s (q 3) (q 4) x) (fun r x => powBit 2 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS012k2 (r 0) (r 1) (r 2) = symS012k2 (r' 0) (r' 1) (r' 2)
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  · intro s
    show symS012k2 (repS012k2 s).1 (repS012k2 s).2.1 (repS012k2 s).2.2 = s
    exact sym_repS012k2 s
  · intro r q x hx
    have hx' : x = 3 ∨ x = 4 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
    show decS012k2 (symS012k2 (r 0) (r 1) (r 2)) (q 3) (q 4) x =
      powBit 2 ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 4) x
    rw [row_decS012k2 (r 0) (r 1) (r 2) (q 3) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b3, b4, x, hx, hd⟩ := witS012k2 s t hst
    refine ⟨fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · show decS012k2 s ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x ≠
        decS012k2 t ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS012k3 (a0 a1 a2 : Bool) : Fin 5 :=
  if (a0 = false ∧ a1 = false ∧ a2 = false) then 0
  else if (a0 = false ∧ a1 = false ∧ a2 = true) ∨ (a0 = true ∧ a1 = false ∧ a2 = false) ∨ (a0 = true ∧ a1 = true ∧ a2 = false) ∨ (a0 = true ∧ a1 = true ∧ a2 = true) then 1
  else if (a0 = false ∧ a1 = true ∧ a2 = false) then 2
  else if (a0 = false ∧ a1 = true ∧ a2 = true) then 3
  else 4

def repS012k3 (s : Fin 5) : Bool × Bool × Bool :=
  if s = 0 then (false, false, false)
  else if s = 1 then (false, false, true)
  else if s = 2 then (false, true, false)
  else if s = 3 then (false, true, true)
  else (true, false, true)

def decS012k3 (s : Fin 5) (b3 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 3 (repS012k3 s).1 (repS012k3 s).2.1 (repS012k3 s).2.2 b3 b4 x

theorem row_decS012k3 (a0 a1 a2 b3 b4 : Bool) (x : Fin 5)
    (hx : x = 3 ∨ x = 4) :
    decS012k3 (symS012k3 a0 a1 a2) b3 b4 x =
      powBit 3 a0 a1 a2 b3 b4 x := by
  rcases hx with rfl | rfl <;> cases a0 <;> cases a1 <;> cases a2 <;> cases b3 <;> cases b4 <;> decide

theorem sym_repS012k3 (s : Fin 5) :
    symS012k3 (repS012k3 s).1 (repS012k3 s).2.1 (repS012k3 s).2.2 = s := by
  fin_cases s <;> rfl

theorem witS012k3 (s t : Fin 5) (h : s ≠ t) :
    ∃ b3 b4 : Bool, ∃ x : Fin 5,
      (x = 3 ∨ x = 4) ∧
      decS012k3 s b3 b4 x ≠ decS012k3 t b3 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS012k3 : TaskForm (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) 3 5 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) (fun r => symS012k3 (r 0) (r 1) (r 2))
    (fun s x => if x = 0 then (repS012k3 s).1 else if x = 1 then (repS012k3 s).2.1 else if x = 2 then (repS012k3 s).2.2 else false)
    (fun s q x => decS012k3 s (q 3) (q 4) x) (fun r x => powBit 3 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS012k3 (r 0) (r 1) (r 2) = symS012k3 (r' 0) (r' 1) (r' 2)
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  · intro s
    show symS012k3 (repS012k3 s).1 (repS012k3 s).2.1 (repS012k3 s).2.2 = s
    exact sym_repS012k3 s
  · intro r q x hx
    have hx' : x = 3 ∨ x = 4 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
    show decS012k3 (symS012k3 (r 0) (r 1) (r 2)) (q 3) (q 4) x =
      powBit 3 ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) x' then r x' else q x') 4) x
    rw [row_decS012k3 (r 0) (r 1) (r 2) (q 3) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b3, b4, x, hx, hd⟩ := witS012k3 s t hst
    refine ⟨fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · show decS012k3 s ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x ≠
        decS012k3 t ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 3) ((fun x' => if x' = 3 then b3 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS013k1 (a0 a1 a3 : Bool) : Fin 4 :=
  if (a0 = false ∧ a1 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = true ∧ a3 = false) then 0
  else if (a0 = false ∧ a1 = false ∧ a3 = true) ∨ (a0 = true ∧ a1 = false ∧ a3 = true) ∨ (a0 = true ∧ a1 = true ∧ a3 = true) then 1
  else if (a0 = false ∧ a1 = true ∧ a3 = false) then 2
  else 3

def repS013k1 (s : Fin 4) : Bool × Bool × Bool :=
  if s = 0 then (false, false, false)
  else if s = 1 then (false, false, true)
  else if s = 2 then (false, true, false)
  else (false, true, true)

def decS013k1 (s : Fin 4) (b2 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 1 (repS013k1 s).1 (repS013k1 s).2.1 b2 (repS013k1 s).2.2 b4 x

theorem row_decS013k1 (a0 a1 a3 b2 b4 : Bool) (x : Fin 5)
    (hx : x = 2 ∨ x = 4) :
    decS013k1 (symS013k1 a0 a1 a3) b2 b4 x =
      powBit 1 a0 a1 b2 a3 b4 x := by
  rcases hx with rfl | rfl <;> cases a0 <;> cases a1 <;> cases a3 <;> cases b2 <;> cases b4 <;> decide

theorem sym_repS013k1 (s : Fin 4) :
    symS013k1 (repS013k1 s).1 (repS013k1 s).2.1 (repS013k1 s).2.2 = s := by
  fin_cases s <;> rfl

theorem witS013k1 (s t : Fin 4) (h : s ≠ t) :
    ∃ b2 b4 : Bool, ∃ x : Fin 5,
      (x = 2 ∨ x = 4) ∧
      decS013k1 s b2 b4 x ≠ decS013k1 t b2 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS013k1 : TaskForm (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) 1 4 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) (fun r => symS013k1 (r 0) (r 1) (r 3))
    (fun s x => if x = 0 then (repS013k1 s).1 else if x = 1 then (repS013k1 s).2.1 else if x = 3 then (repS013k1 s).2.2 else false)
    (fun s q x => decS013k1 s (q 2) (q 4) x) (fun r x => powBit 1 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS013k1 (r 0) (r 1) (r 3) = symS013k1 (r' 0) (r' 1) (r' 3)
    rw [h 0 (by decide), h 1 (by decide), h 3 (by decide)]
  · intro s
    show symS013k1 (repS013k1 s).1 (repS013k1 s).2.1 (repS013k1 s).2.2 = s
    exact sym_repS013k1 s
  · intro r q x hx
    have hx' : x = 2 ∨ x = 4 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
    show decS013k1 (symS013k1 (r 0) (r 1) (r 3)) (q 2) (q 4) x =
      powBit 1 ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 4) x
    rw [row_decS013k1 (r 0) (r 1) (r 3) (q 2) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b2, b4, x, hx, hd⟩ := witS013k1 s t hst
    refine ⟨fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · show decS013k1 s ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 4) x ≠
        decS013k1 t ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS013k2 (a0 a1 a3 : Bool) : Fin 3 :=
  if (a0 = false ∧ a1 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = false ∧ a3 = true) ∨ (a0 = true ∧ a1 = true ∧ a3 = false) ∨ (a0 = true ∧ a1 = true ∧ a3 = true) then 0
  else if (a0 = false ∧ a1 = false ∧ a3 = true) ∨ (a0 = false ∧ a1 = true ∧ a3 = true) then 1
  else 2

def repS013k2 (s : Fin 3) : Bool × Bool × Bool :=
  if s = 0 then (false, false, false)
  else if s = 1 then (false, false, true)
  else (false, true, false)

def decS013k2 (s : Fin 3) (b2 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 2 (repS013k2 s).1 (repS013k2 s).2.1 b2 (repS013k2 s).2.2 b4 x

theorem row_decS013k2 (a0 a1 a3 b2 b4 : Bool) (x : Fin 5)
    (hx : x = 2 ∨ x = 4) :
    decS013k2 (symS013k2 a0 a1 a3) b2 b4 x =
      powBit 2 a0 a1 b2 a3 b4 x := by
  rcases hx with rfl | rfl <;> cases a0 <;> cases a1 <;> cases a3 <;> cases b2 <;> cases b4 <;> decide

theorem sym_repS013k2 (s : Fin 3) :
    symS013k2 (repS013k2 s).1 (repS013k2 s).2.1 (repS013k2 s).2.2 = s := by
  fin_cases s <;> rfl

theorem witS013k2 (s t : Fin 3) (h : s ≠ t) :
    ∃ b2 b4 : Bool, ∃ x : Fin 5,
      (x = 2 ∨ x = 4) ∧
      decS013k2 s b2 b4 x ≠ decS013k2 t b2 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS013k2 : TaskForm (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) 2 3 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) (fun r => symS013k2 (r 0) (r 1) (r 3))
    (fun s x => if x = 0 then (repS013k2 s).1 else if x = 1 then (repS013k2 s).2.1 else if x = 3 then (repS013k2 s).2.2 else false)
    (fun s q x => decS013k2 s (q 2) (q 4) x) (fun r x => powBit 2 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS013k2 (r 0) (r 1) (r 3) = symS013k2 (r' 0) (r' 1) (r' 3)
    rw [h 0 (by decide), h 1 (by decide), h 3 (by decide)]
  · intro s
    show symS013k2 (repS013k2 s).1 (repS013k2 s).2.1 (repS013k2 s).2.2 = s
    exact sym_repS013k2 s
  · intro r q x hx
    have hx' : x = 2 ∨ x = 4 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
    show decS013k2 (symS013k2 (r 0) (r 1) (r 3)) (q 2) (q 4) x =
      powBit 2 ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 4) x
    rw [row_decS013k2 (r 0) (r 1) (r 3) (q 2) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b2, b4, x, hx, hd⟩ := witS013k2 s t hst
    refine ⟨fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · show decS013k2 s ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 4) x ≠
        decS013k2 t ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS013k3 (a0 a1 a3 : Bool) : Fin 5 :=
  if (a0 = false ∧ a1 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = true ∧ a3 = false) then 0
  else if (a0 = false ∧ a1 = false ∧ a3 = true) then 1
  else if (a0 = false ∧ a1 = true ∧ a3 = false) then 2
  else if (a0 = false ∧ a1 = true ∧ a3 = true) then 3
  else 4

def repS013k3 (s : Fin 5) : Bool × Bool × Bool :=
  if s = 0 then (false, false, false)
  else if s = 1 then (false, false, true)
  else if s = 2 then (false, true, false)
  else if s = 3 then (false, true, true)
  else (true, false, true)

def decS013k3 (s : Fin 5) (b2 b4 : Bool) (x : Fin 5) : Bool :=
  powBit 3 (repS013k3 s).1 (repS013k3 s).2.1 b2 (repS013k3 s).2.2 b4 x

theorem row_decS013k3 (a0 a1 a3 b2 b4 : Bool) (x : Fin 5)
    (hx : x = 2 ∨ x = 4) :
    decS013k3 (symS013k3 a0 a1 a3) b2 b4 x =
      powBit 3 a0 a1 b2 a3 b4 x := by
  rcases hx with rfl | rfl <;> cases a0 <;> cases a1 <;> cases a3 <;> cases b2 <;> cases b4 <;> decide

theorem sym_repS013k3 (s : Fin 5) :
    symS013k3 (repS013k3 s).1 (repS013k3 s).2.1 (repS013k3 s).2.2 = s := by
  fin_cases s <;> rfl

theorem witS013k3 (s t : Fin 5) (h : s ≠ t) :
    ∃ b2 b4 : Bool, ∃ x : Fin 5,
      (x = 2 ∨ x = 4) ∧
      decS013k3 s b2 b4 x ≠ decS013k3 t b2 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS013k3 : TaskForm (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) 3 5 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) (fun r => symS013k3 (r 0) (r 1) (r 3))
    (fun s x => if x = 0 then (repS013k3 s).1 else if x = 1 then (repS013k3 s).2.1 else if x = 3 then (repS013k3 s).2.2 else false)
    (fun s q x => decS013k3 s (q 2) (q 4) x) (fun r x => powBit 3 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS013k3 (r 0) (r 1) (r 3) = symS013k3 (r' 0) (r' 1) (r' 3)
    rw [h 0 (by decide), h 1 (by decide), h 3 (by decide)]
  · intro s
    show symS013k3 (repS013k3 s).1 (repS013k3 s).2.1 (repS013k3 s).2.2 = s
    exact sym_repS013k3 s
  · intro r q x hx
    have hx' : x = 2 ∨ x = 4 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
    show decS013k3 (symS013k3 (r 0) (r 1) (r 3)) (q 2) (q 4) x =
      powBit 3 ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) x' then r x' else q x') 4) x
    rw [row_decS013k3 (r 0) (r 1) (r 3) (q 2) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b2, b4, x, hx, hd⟩ := witS013k3 s t hst
    refine ⟨fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · show decS013k3 s ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 4) x ≠
        decS013k3 t ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 2) ((fun x' => if x' = 2 then b2 else if x' = 4 then b4 else false) 4) x
      simpa using hd

def symS0123k2 (a0 a1 a2 a3 : Bool) : Fin 2 :=
  if (a0 = false ∧ a1 = false ∧ a2 = false ∧ a3 = false) ∨ (a0 = false ∧ a1 = false ∧ a2 = true ∧ a3 = false) ∨ (a0 = false ∧ a1 = false ∧ a2 = true ∧ a3 = true) ∨ (a0 = false ∧ a1 = true ∧ a2 = false ∧ a3 = false) ∨ (a0 = false ∧ a1 = true ∧ a2 = true ∧ a3 = false) ∨ (a0 = false ∧ a1 = true ∧ a2 = true ∧ a3 = true) ∨ (a0 = true ∧ a1 = false ∧ a2 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = false ∧ a2 = false ∧ a3 = true) ∨ (a0 = true ∧ a1 = false ∧ a2 = true ∧ a3 = false) ∨ (a0 = true ∧ a1 = false ∧ a2 = true ∧ a3 = true) ∨ (a0 = true ∧ a1 = true ∧ a2 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = true ∧ a2 = false ∧ a3 = true) ∨ (a0 = true ∧ a1 = true ∧ a2 = true ∧ a3 = false) ∨ (a0 = true ∧ a1 = true ∧ a2 = true ∧ a3 = true) then 0
  else 1

def repS0123k2 (s : Fin 2) : Bool × Bool × Bool × Bool :=
  if s = 0 then (false, false, false, false)
  else (false, false, false, true)

def decS0123k2 (s : Fin 2) (b4 : Bool) (x : Fin 5) : Bool :=
  powBit 2 (repS0123k2 s).1 (repS0123k2 s).2.1 (repS0123k2 s).2.2.1 (repS0123k2 s).2.2.2 b4 x

theorem row_decS0123k2 (a0 a1 a2 a3 b4 : Bool) (x : Fin 5)
    (hx : x = 4) :
    decS0123k2 (symS0123k2 a0 a1 a2 a3) b4 x =
      powBit 2 a0 a1 a2 a3 b4 x := by
  rcases hx with rfl <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases b4 <;> decide

theorem sym_repS0123k2 (s : Fin 2) :
    symS0123k2 (repS0123k2 s).1 (repS0123k2 s).2.1 (repS0123k2 s).2.2.1 (repS0123k2 s).2.2.2 = s := by
  fin_cases s <;> rfl

theorem witS0123k2 (s t : Fin 2) (h : s ≠ t) :
    ∃ b4 : Bool, ∃ x : Fin 5,
      (x = 4) ∧
      decS0123k2 s b4 x ≠ decS0123k2 t b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem caseS0123k2 : TaskForm (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)) 2 2 := by
  apply task_of_generic
  have h := generic_cut (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)) (fun r => symS0123k2 (r 0) (r 1) (r 2) (r 3))
    (fun s x => if x = 0 then (repS0123k2 s).1 else if x = 1 then (repS0123k2 s).2.1 else if x = 2 then (repS0123k2 s).2.2.1 else if x = 3 then (repS0123k2 s).2.2.2 else false)
    (fun s q x => decS0123k2 s (q 4) x) (fun r x => powBit 2 (r 0) (r 1) (r 2) (r 3) (r 4) x) ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symS0123k2 (r 0) (r 1) (r 2) (r 3) = symS0123k2 (r' 0) (r' 1) (r' 2) (r' 3)
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  · intro s
    show symS0123k2 (repS0123k2 s).1 (repS0123k2 s).2.1 (repS0123k2 s).2.2.1 (repS0123k2 s).2.2.2 = s
    exact sym_repS0123k2 s
  · intro r q x hx
    have hx' : x = 4 := by
      fin_cases x <;> first | rfl | exact absurd hx (by decide)
    show decS0123k2 (symS0123k2 (r 0) (r 1) (r 2) (r 3)) (q 4) x =
      powBit 2 ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)) x' then r x' else q x') 0)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)) x' then r x' else q x') 1)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)) x' then r x' else q x') 2)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)) x' then r x' else q x') 3)
        ((fun x' => if (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)) x' then r x' else q x') 4) x
    rw [row_decS0123k2 (r 0) (r 1) (r 2) (r 3) (q 4) x hx']
    simp
  · intro s t hst
    obtain ⟨b4, x, hx, hd⟩ := witS0123k2 s t hst
    refine ⟨fun x' => if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl <;> decide
    · show decS0123k2 s ((fun x' => if x' = 4 then b4 else false) 4) x ≠
        decS0123k2 t ((fun x' => if x' = 4 then b4 else false) 4) x
      simpa using hd

/-- Exact one-way communication frontiers for every power of the
Keccak chi layer across every column-cut shape, closing the
multi-round inversion limitation recorded in merged keccak-proving
PR #2407 verbatim: "Interactive two-way protocols, other cuts,
theta/rho/pi/iota composition and multi-round inversion are not
claimed."

`Task mask k m` says: Alice holds the columns `x` with bit `x` of
`mask` set (`Nat.testBit mask x.val = true`)
and sends one message from a finite type `M`, the sketch depending
only on her columns; Bob holds the remaining columns and his decoder
must output the `chi^[k]` bit of the columnwise merged state on each
of his columns. The exact message alphabet, measured by
`Fintype.card`, is `m ^ 320`, one symbol per `(y, z)` row position.

The twelve conjuncts price, in order: chi^2 across the singleton cut
`{0}` (2^320); chi and chi^2 across the adjacent pair `{0,1}`
(3^320, then 4^320); chi and chi^2 across the non-adjacent pair
`{0,2}` (4^320, then 3^320 — the adjacency ordering of the pair
cuts reverses at the second iterate); chi, chi^2 and chi^3 across
the adjacent triple `{0,1,2}` (3^320, 3^320, 5^320); chi, chi^2
and chi^3 across the non-adjacent triple `{0,1,3}` (4^320, 3^320,
5^320 — the triple adjacency gap present for chi closes at chi^2,
and chi^3, the inverse layer, is the dearest power on both triple
cuts); and chi^2 across the four-column cut `{0,1,2,3}` (2^320).
Together with `chi^[4] = id`, proved as the penultimate conjunct,
these exhaust every power `k` modulo 4 and every column-cut shape up
to the cyclic symmetry of chi: the second iterate `chi^2`, which is
also the second inverse iterate since `chi^4 = id`, is priced on
every cut shape for the first time. Upper bounds send one class
symbol per row position; lower bounds are fooling families of
representative Alice states against arbitrary nonlinear sketch and
decoder functions. The last conjunct anchors the layer to the pinned
EthLib `chi` by its first-row lane equation. -/
theorem result :
    let Task := fun (mask k m : Nat) =>
      IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
        (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool),
        @Fintype.card M inst = n ∧
        (∀ a a', (∀ x y z, Nat.testBit mask x.val = true → a x y z = a' x y z) →
          sk a = sk a') ∧
        (∀ a b x, Nat.testBit mask x.val = false → ∀ y z, dec (sk a) b x y z =
          (chi^[k] (fun x' y' z' => if Nat.testBit mask x'.val then a x' y' z'
            else b x' y' z')) x y z)}
        (m ^ 320)
    Task 1 2 2 ∧ Task 3 1 3 ∧ Task 3 2 4 ∧ Task 5 1 4 ∧ Task 5 2 3 ∧ Task 7 1 3 ∧ Task 7 2 3 ∧ Task 7 3 5 ∧ Task 11 1 4 ∧ Task 11 2 3 ∧ Task 11 3 5 ∧ Task 15 2 2 ∧
    (∀ s : State, chi^[4] s = s) ∧
    (∀ A : EthLib.Cryptography.Hash.Keccak.State,
      (EthLib.Cryptography.Hash.Keccak.chi A).a0 =
        A.a0 ^^^ (~~~A.a1 &&& A.a2)) := by
  refine ⟨(by show TaskForm (fun x => Nat.testBit 1 x.val) 2 2; rw [show (fun x : Fin 5 => Nat.testBit 1 x.val) = (fun x => decide (x = 0)) from by funext x; fin_cases x <;> rfl]; exact caseS0k2), (by show TaskForm (fun x => Nat.testBit 3 x.val) 1 3; rw [show (fun x : Fin 5 => Nat.testBit 3 x.val) = (fun x => decide (x = 0 ∨ x = 1)) from by funext x; fin_cases x <;> rfl]; exact caseS01k1), (by show TaskForm (fun x => Nat.testBit 3 x.val) 2 4; rw [show (fun x : Fin 5 => Nat.testBit 3 x.val) = (fun x => decide (x = 0 ∨ x = 1)) from by funext x; fin_cases x <;> rfl]; exact caseS01k2), (by show TaskForm (fun x => Nat.testBit 5 x.val) 1 4; rw [show (fun x : Fin 5 => Nat.testBit 5 x.val) = (fun x => decide (x = 0 ∨ x = 2)) from by funext x; fin_cases x <;> rfl]; exact caseS02k1), (by show TaskForm (fun x => Nat.testBit 5 x.val) 2 3; rw [show (fun x : Fin 5 => Nat.testBit 5 x.val) = (fun x => decide (x = 0 ∨ x = 2)) from by funext x; fin_cases x <;> rfl]; exact caseS02k2), (by show TaskForm (fun x => Nat.testBit 7 x.val) 1 3; rw [show (fun x : Fin 5 => Nat.testBit 7 x.val) = (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) from by funext x; fin_cases x <;> rfl]; exact caseS012k1), (by show TaskForm (fun x => Nat.testBit 7 x.val) 2 3; rw [show (fun x : Fin 5 => Nat.testBit 7 x.val) = (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) from by funext x; fin_cases x <;> rfl]; exact caseS012k2), (by show TaskForm (fun x => Nat.testBit 7 x.val) 3 5; rw [show (fun x : Fin 5 => Nat.testBit 7 x.val) = (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2)) from by funext x; fin_cases x <;> rfl]; exact caseS012k3), (by show TaskForm (fun x => Nat.testBit 11 x.val) 1 4; rw [show (fun x : Fin 5 => Nat.testBit 11 x.val) = (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) from by funext x; fin_cases x <;> rfl]; exact caseS013k1), (by show TaskForm (fun x => Nat.testBit 11 x.val) 2 3; rw [show (fun x : Fin 5 => Nat.testBit 11 x.val) = (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) from by funext x; fin_cases x <;> rfl]; exact caseS013k2), (by show TaskForm (fun x => Nat.testBit 11 x.val) 3 5; rw [show (fun x : Fin 5 => Nat.testBit 11 x.val) = (fun x => decide (x = 0 ∨ x = 1 ∨ x = 3)) from by funext x; fin_cases x <;> rfl]; exact caseS013k3), (by show TaskForm (fun x => Nat.testBit 15 x.val) 2 2; rw [show (fun x : Fin 5 => Nat.testBit 15 x.val) = (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3)) from by funext x; fin_cases x <;> rfl]; exact caseS0123k2), chi_pow_four, ?_⟩
  intro A
  cases A
  rfl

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
