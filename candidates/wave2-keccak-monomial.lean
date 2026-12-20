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

/-- One row of the inverse chi layer. -/
def invBit (s0 s1 s2 s3 s4 : Bool) (x : Fin 5) : Bool :=
  if x = 0 then s0 ^^ ((!s1) && s2) ^^ ((!s1) && (!s3) && s4)
  else if x = 1 then s1 ^^ ((!s2) && s3) ^^ ((!s2) && (!s4) && s0)
  else if x = 2 then s2 ^^ ((!s3) && s4) ^^ ((!s3) && (!s0) && s1)
  else if x = 3 then s3 ^^ ((!s4) && s0) ^^ ((!s4) && (!s1) && s2)
  else s4 ^^ ((!s0) && s1) ^^ ((!s0) && (!s2) && s3)

def invState (s : State) : State :=
  fun x y z => invBit (s 0 y z) (s 1 y z) (s 2 y z) (s 3 y z) (s 4 y z) x

theorem chi_invState (s : State) : chi (invState s) = s := by
  funext x y z
  fin_cases x <;>
    simp only [chi, invState, invBit, xy] <;>
    cases h0 : s 0 y z <;> cases h1 : s 1 y z <;> cases h2 : s 2 y z <;>
    cases h3 : s 3 y z <;> cases h4 : s 4 y z <;> simp [h0, h1, h2, h3, h4]

theorem invState_chi (p : State) : invState (chi p) = p := by
  funext x y z
  fin_cases x <;>
    simp only [chi, invState, invBit, xy] <;>
    cases h0 : p 0 y z <;> cases h1 : p 1 y z <;> cases h2 : p 2 y z <;>
    cases h3 : p 3 y z <;> cases h4 : p 4 y z <;> simp [h0, h1, h2, h3, h4]

theorem chi_bit (s : State) (x : Fin 5) (y : Fin 5) (z : Fin 64) :
    chi s x y z =
      chiBit (s 0 y z) (s 1 y z) (s 2 y z) (s 3 y z) (s 4 y z) x := by
  fin_cases x <;> rfl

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

def cols012 (x : Fin 5) : Bool := decide (x = 0 ∨ x = 1 ∨ x = 2)
def cols013 (x : Fin 5) : Bool := decide (x = 0 ∨ x = 1 ∨ x = 3)

def tgtJ (r : Fin 5 → Bool) (x : Fin 5) : Bool × Bool :=
  (chiBit (r 0) (r 1) (r 2) (r 3) (r 4) x,
   invBit (r 0) (r 1) (r 2) (r 3) (r 4) x)

def tgtC (r : Fin 5 → Bool) (x : Fin 5) : Bool :=
  chiBit (r 0) (r 1) (r 2) (r 3) (r 4) x


def symJ012 (a0 a1 a2 : Bool) : Fin 6 :=
  if a0 = false ∧ a1 = false ∧ a2 = false then 0
  else   if a0 = false ∧ a1 = false ∧ a2 = true then 1
  else   if a0 = false ∧ a1 = true ∧ a2 = false then 2
  else   if a0 = false ∧ a1 = true ∧ a2 = true then 3
  else   if (a0 = true ∧ a1 = false ∧ a2 = false) ∨ (a0 = true ∧ a1 = true ∧ a2 = false) ∨ (a0 = true ∧ a1 = true ∧ a2 = true) then 4
  else 5

def repJ012 (s : Fin 6) : Bool × Bool × Bool :=
  if s = 0 then (false, false, false)
  else   if s = 1 then (false, false, true)
  else   if s = 2 then (false, true, false)
  else   if s = 3 then (false, true, true)
  else   if s = 4 then (true, false, false)
  else (true, false, true)

def decJ012 (s : Fin 6) (b3 b4 : Bool) (x : Fin 5) : Bool × Bool :=
  (chiBit (repJ012 s).1 (repJ012 s).2.1 (repJ012 s).2.2 b3 b4 x, invBit (repJ012 s).1 (repJ012 s).2.1 (repJ012 s).2.2 b3 b4 x)

theorem row_decJ012 (a0 a1 a2 b3 b4 : Bool) (x : Fin 5)
    (hx : x = 3 ∨ x = 4) :
    decJ012 (symJ012 a0 a1 a2) b3 b4 x = (chiBit a0 a1 a2 b3 b4 x, invBit a0 a1 a2 b3 b4 x) := by
  rcases hx with rfl | rfl <;> cases a0 <;> cases a1 <;> cases a2 <;> cases b3 <;> cases b4 <;> decide

theorem sym_repJ012 (s : Fin 6) :
    symJ012 (repJ012 s).1 (repJ012 s).2.1 (repJ012 s).2.2 = s := by
  fin_cases s <;> rfl

theorem witJ012 (s t : Fin 6) (h : s ≠ t) :
    ∃ b3 b4 : Bool, ∃ x : Fin 5,
      (x = 3 ∨ x = 4) ∧
      decJ012 s b3 b4 x ≠ decJ012 t b3 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide


def symJ013 (a0 a1 a3 : Bool) : Fin 5 :=
  if (a0 = false ∧ a1 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = true ∧ a3 = false) then 0
  else   if a0 = false ∧ a1 = false ∧ a3 = true then 1
  else   if a0 = false ∧ a1 = true ∧ a3 = false then 2
  else   if a0 = false ∧ a1 = true ∧ a3 = true then 3
  else 4

def repJ013 (s : Fin 5) : Bool × Bool × Bool :=
  if s = 0 then (false, false, false)
  else   if s = 1 then (false, false, true)
  else   if s = 2 then (false, true, false)
  else   if s = 3 then (false, true, true)
  else (true, false, true)

def decJ013 (s : Fin 5) (b2 b4 : Bool) (x : Fin 5) : Bool × Bool :=
  (chiBit (repJ013 s).1 (repJ013 s).2.1 b2 (repJ013 s).2.2 b4 x, invBit (repJ013 s).1 (repJ013 s).2.1 b2 (repJ013 s).2.2 b4 x)

theorem row_decJ013 (a0 a1 a3 b2 b4 : Bool) (x : Fin 5)
    (hx : x = 2 ∨ x = 4) :
    decJ013 (symJ013 a0 a1 a3) b2 b4 x = (chiBit a0 a1 b2 a3 b4 x, invBit a0 a1 b2 a3 b4 x) := by
  rcases hx with rfl | rfl <;> cases a0 <;> cases a1 <;> cases a3 <;> cases b2 <;> cases b4 <;> decide

theorem sym_repJ013 (s : Fin 5) :
    symJ013 (repJ013 s).1 (repJ013 s).2.1 (repJ013 s).2.2 = s := by
  fin_cases s <;> rfl

theorem witJ013 (s t : Fin 5) (h : s ≠ t) :
    ∃ b2 b4 : Bool, ∃ x : Fin 5,
      (x = 2 ∨ x = 4) ∧
      decJ013 s b2 b4 x ≠ decJ013 t b2 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide


def symC012 (a0 a1 a2 : Bool) : Fin 3 :=
  if (a0 = false ∧ a1 = false ∧ a2 = false) ∨ (a0 = false ∧ a1 = false ∧ a2 = true) then 0
  else   if (a0 = false ∧ a1 = true ∧ a2 = false) ∨ (a0 = false ∧ a1 = true ∧ a2 = true) then 1
  else 2

def repC012 (s : Fin 3) : Bool × Bool × Bool :=
  if s = 0 then (false, false, false)
  else   if s = 1 then (false, true, false)
  else (true, false, false)

def decC012 (s : Fin 3) (b3 b4 : Bool) (x : Fin 5) : Bool :=
  chiBit (repC012 s).1 (repC012 s).2.1 (repC012 s).2.2 b3 b4 x

theorem row_decC012 (a0 a1 a2 b3 b4 : Bool) (x : Fin 5)
    (hx : x = 3 ∨ x = 4) :
    decC012 (symC012 a0 a1 a2) b3 b4 x = chiBit a0 a1 a2 b3 b4 x := by
  rcases hx with rfl | rfl <;> cases a0 <;> cases a1 <;> cases a2 <;> cases b3 <;> cases b4 <;> decide

theorem sym_repC012 (s : Fin 3) :
    symC012 (repC012 s).1 (repC012 s).2.1 (repC012 s).2.2 = s := by
  fin_cases s <;> rfl

theorem witC012 (s t : Fin 3) (h : s ≠ t) :
    ∃ b3 b4 : Bool, ∃ x : Fin 5,
      (x = 3 ∨ x = 4) ∧
      decC012 s b3 b4 x ≠ decC012 t b3 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide


def symC013 (a0 a1 a3 : Bool) : Fin 4 :=
  if (a0 = false ∧ a1 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = false ∧ a3 = false) ∨ (a0 = true ∧ a1 = true ∧ a3 = false) then 0
  else   if (a0 = false ∧ a1 = false ∧ a3 = true) ∨ (a0 = true ∧ a1 = false ∧ a3 = true) ∨ (a0 = true ∧ a1 = true ∧ a3 = true) then 1
  else   if a0 = false ∧ a1 = true ∧ a3 = false then 2
  else 3

def repC013 (s : Fin 4) : Bool × Bool × Bool :=
  if s = 0 then (false, false, false)
  else   if s = 1 then (false, false, true)
  else   if s = 2 then (false, true, false)
  else (false, true, true)

def decC013 (s : Fin 4) (b2 b4 : Bool) (x : Fin 5) : Bool :=
  chiBit (repC013 s).1 (repC013 s).2.1 b2 (repC013 s).2.2 b4 x

theorem row_decC013 (a0 a1 a3 b2 b4 : Bool) (x : Fin 5)
    (hx : x = 2 ∨ x = 4) :
    decC013 (symC013 a0 a1 a3) b2 b4 x = chiBit a0 a1 b2 a3 b4 x := by
  rcases hx with rfl | rfl <;> cases a0 <;> cases a1 <;> cases a3 <;> cases b2 <;> cases b4 <;> decide

theorem sym_repC013 (s : Fin 4) :
    symC013 (repC013 s).1 (repC013 s).2.1 (repC013 s).2.2 = s := by
  fin_cases s <;> rfl

theorem witC013 (s t : Fin 4) (h : s ≠ t) :
    ∃ b2 b4 : Bool, ∃ x : Fin 5,
      (x = 2 ∨ x = 4) ∧
      decC013 s b2 b4 x ≠ decC013 t b2 b4 x := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide

theorem genericJ012 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool × Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ x y z, cols012 x = true → a x y z = a' x y z) →
        sk a = sk a') ∧
      (∀ a b x, cols012 x = false → ∀ y z, dec (sk a) b x y z =
        tgtJ (fun x' => if cols012 x' then a x' y z else b x' y z) x)}
      (6 ^ 320) := by
  have h := generic_cut cols012 (fun r => symJ012 (r 0) (r 1) (r 2))
    (fun s x => if x = 0 then (repJ012 s).1 else if x = 1 then (repJ012 s).2.1 else if x = 2 then (repJ012 s).2.2 else false)
    (fun s q x => decJ012 s (q 3) (q 4) x) tgtJ ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symJ012 (r 0) (r 1) (r 2) = symJ012 (r' 0) (r' 1) (r' 2)
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  · intro s
    show symJ012 (repJ012 s).1 (repJ012 s).2.1 (repJ012 s).2.2 = s
    exact sym_repJ012 s
  · intro r q x hx
    have hx' : x = 3 ∨ x = 4 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
    show decJ012 (symJ012 (r 0) (r 1) (r 2)) (q 3) (q 4) x =
      tgtJ (fun x' => if cols012 x' then r x' else q x') x
    rw [row_decJ012 (r 0) (r 1) (r 2) (q 3) (q 4) x hx']
    simp [tgtJ, cols012]
  · intro s t hst
    obtain ⟨b3, b4, x, hx, hd⟩ := witJ012 s t hst
    refine ⟨fun x' => if x' = 3 then b3
      else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · show decJ012 s _ _ x ≠ decJ012 t _ _ x
      simpa using hd

theorem genericJ013 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool × Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ x y z, cols013 x = true → a x y z = a' x y z) →
        sk a = sk a') ∧
      (∀ a b x, cols013 x = false → ∀ y z, dec (sk a) b x y z =
        tgtJ (fun x' => if cols013 x' then a x' y z else b x' y z) x)}
      (5 ^ 320) := by
  have h := generic_cut cols013 (fun r => symJ013 (r 0) (r 1) (r 3))
    (fun s x => if x = 0 then (repJ013 s).1 else if x = 1 then (repJ013 s).2.1 else if x = 3 then (repJ013 s).2.2 else false)
    (fun s q x => decJ013 s (q 2) (q 4) x) tgtJ ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symJ013 (r 0) (r 1) (r 3) = symJ013 (r' 0) (r' 1) (r' 3)
    rw [h 0 (by decide), h 1 (by decide), h 3 (by decide)]
  · intro s
    show symJ013 (repJ013 s).1 (repJ013 s).2.1 (repJ013 s).2.2 = s
    exact sym_repJ013 s
  · intro r q x hx
    have hx' : x = 2 ∨ x = 4 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
    show decJ013 (symJ013 (r 0) (r 1) (r 3)) (q 2) (q 4) x =
      tgtJ (fun x' => if cols013 x' then r x' else q x') x
    rw [row_decJ013 (r 0) (r 1) (r 3) (q 2) (q 4) x hx']
    simp [tgtJ, cols013]
  · intro s t hst
    obtain ⟨b2, b4, x, hx, hd⟩ := witJ013 s t hst
    refine ⟨fun x' => if x' = 2 then b2
      else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · show decJ013 s _ _ x ≠ decJ013 t _ _ x
      simpa using hd

theorem genericC012 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ x y z, cols012 x = true → a x y z = a' x y z) →
        sk a = sk a') ∧
      (∀ a b x, cols012 x = false → ∀ y z, dec (sk a) b x y z =
        tgtC (fun x' => if cols012 x' then a x' y z else b x' y z) x)}
      (3 ^ 320) := by
  have h := generic_cut cols012 (fun r => symC012 (r 0) (r 1) (r 2))
    (fun s x => if x = 0 then (repC012 s).1 else if x = 1 then (repC012 s).2.1 else if x = 2 then (repC012 s).2.2 else false)
    (fun s q x => decC012 s (q 3) (q 4) x) tgtC ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symC012 (r 0) (r 1) (r 2) = symC012 (r' 0) (r' 1) (r' 2)
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  · intro s
    show symC012 (repC012 s).1 (repC012 s).2.1 (repC012 s).2.2 = s
    exact sym_repC012 s
  · intro r q x hx
    have hx' : x = 3 ∨ x = 4 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
    show decC012 (symC012 (r 0) (r 1) (r 2)) (q 3) (q 4) x =
      tgtC (fun x' => if cols012 x' then r x' else q x') x
    rw [row_decC012 (r 0) (r 1) (r 2) (q 3) (q 4) x hx']
    simp [tgtC, cols012]
  · intro s t hst
    obtain ⟨b3, b4, x, hx, hd⟩ := witC012 s t hst
    refine ⟨fun x' => if x' = 3 then b3
      else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · show decC012 s _ _ x ≠ decC012 t _ _ x
      simpa using hd

theorem genericC013 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ x y z, cols013 x = true → a x y z = a' x y z) →
        sk a = sk a') ∧
      (∀ a b x, cols013 x = false → ∀ y z, dec (sk a) b x y z =
        tgtC (fun x' => if cols013 x' then a x' y z else b x' y z) x)}
      (4 ^ 320) := by
  have h := generic_cut cols013 (fun r => symC013 (r 0) (r 1) (r 3))
    (fun s x => if x = 0 then (repC013 s).1 else if x = 1 then (repC013 s).2.1 else if x = 3 then (repC013 s).2.2 else false)
    (fun s q x => decC013 s (q 2) (q 4) x) tgtC ?_ ?_ ?_ ?_
  · simpa using h
  · intro r r' h
    show symC013 (r 0) (r 1) (r 3) = symC013 (r' 0) (r' 1) (r' 3)
    rw [h 0 (by decide), h 1 (by decide), h 3 (by decide)]
  · intro s
    show symC013 (repC013 s).1 (repC013 s).2.1 (repC013 s).2.2 = s
    exact sym_repC013 s
  · intro r q x hx
    have hx' : x = 2 ∨ x = 4 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
    show decC013 (symC013 (r 0) (r 1) (r 3)) (q 2) (q 4) x =
      tgtC (fun x' => if cols013 x' then r x' else q x') x
    rw [row_decC013 (r 0) (r 1) (r 3) (q 2) (q 4) x hx']
    simp [tgtC, cols013]
  · intro s t hst
    obtain ⟨b2, b4, x, hx, hd⟩ := witC013 s t hst
    refine ⟨fun x' => if x' = 2 then b2
      else if x' = 4 then b4 else false, x, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · show decC013 s _ _ x ≠ decC013 t _ _ x
      simpa using hd

theorem explicitJ012 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool × Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ y z, a 0 y z = a' 0 y z ∧ a 1 y z = a' 1 y z ∧ a 2 y z = a' 2 y z) → sk a = sk a') ∧
      (∀ a b x, x = 3 ∨ x = 4 → ∀ y z p,
        chi p = (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 2 then a x' y' z'
          else b x' y' z') →
        dec (sk a) b x y z =
          (chi (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 2 then a x' y' z'
            else b x' y' z') x y z, p x y z))}
      (6 ^ 320) := by
  obtain ⟨hmem, hlower⟩ := genericJ012
  constructor
  · obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hmem
    refine ⟨M, inst, sk, dec, hcard, ?_, ?_⟩
    · intro a a' h
      apply hloc
      intro x y z hx
      fin_cases x
      · exact (h y z).1
      · exact (h y z).2.1
      · exact (h y z).2.2
      · simp [cols012] at hx
      · simp [cols012] at hx
    · intro a b x hx y z p hp
      have hx' : cols012 x = false := by
        rcases hx with rfl | rfl <;> decide
      rw [hcorr a b x hx' y z]
      have hchi : chi (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 2
            then a x' y' z' else b x' y' z') x y z =
          chiBit (a 0 y z) (a 1 y z) (a 2 y z) (b 3 y z) (b 4 y z) x := by
        rw [chi_bit]; simp
      have hp' : p x y z =
          invBit (a 0 y z) (a 1 y z) (a 2 y z) (b 3 y z) (b 4 y z) x := by
        have hpp : p = invState (chi p) := (invState_chi p).symm
        rw [hp] at hpp
        rw [hpp]; simp [invState]
      rw [hchi, hp']
      simp [tgtJ, cols012]
  · intro n hn
    apply hlower
    obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hn
    refine ⟨M, inst, sk, dec, hcard, ?_, ?_⟩
    · intro a a' h
      apply hloc
      intro y z
      exact ⟨h 0 y z (by decide), h 1 y z (by decide), h 2 y z (by decide)⟩
    · intro a b x hx y z
      have hx' : x = 3 ∨ x = 4 := by
        fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
      rw [hcorr a b x hx' y z
        (invState (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 2
          then a x' y' z' else b x' y' z')) (chi_invState _),
        chi_bit]
      simp [invState, tgtJ, cols012]

theorem explicitJ013 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool × Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ y z, a 0 y z = a' 0 y z ∧ a 1 y z = a' 1 y z ∧ a 3 y z = a' 3 y z) → sk a = sk a') ∧
      (∀ a b x, x = 2 ∨ x = 4 → ∀ y z p,
        chi p = (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 3 then a x' y' z'
          else b x' y' z') →
        dec (sk a) b x y z =
          (chi (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 3 then a x' y' z'
            else b x' y' z') x y z, p x y z))}
      (5 ^ 320) := by
  obtain ⟨hmem, hlower⟩ := genericJ013
  constructor
  · obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hmem
    refine ⟨M, inst, sk, dec, hcard, ?_, ?_⟩
    · intro a a' h
      apply hloc
      intro x y z hx
      fin_cases x
      · exact (h y z).1
      · exact (h y z).2.1
      · simp [cols013] at hx
      · exact (h y z).2.2
      · simp [cols013] at hx
    · intro a b x hx y z p hp
      have hx' : cols013 x = false := by
        rcases hx with rfl | rfl <;> decide
      rw [hcorr a b x hx' y z]
      have hchi : chi (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 3
            then a x' y' z' else b x' y' z') x y z =
          chiBit (a 0 y z) (a 1 y z) (b 2 y z) (a 3 y z) (b 4 y z) x := by
        rw [chi_bit]; simp
      have hp' : p x y z =
          invBit (a 0 y z) (a 1 y z) (b 2 y z) (a 3 y z) (b 4 y z) x := by
        have hpp : p = invState (chi p) := (invState_chi p).symm
        rw [hp] at hpp
        rw [hpp]; simp [invState]
      rw [hchi, hp']
      simp [tgtJ, cols013]
  · intro n hn
    apply hlower
    obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hn
    refine ⟨M, inst, sk, dec, hcard, ?_, ?_⟩
    · intro a a' h
      apply hloc
      intro y z
      exact ⟨h 0 y z (by decide), h 1 y z (by decide), h 3 y z (by decide)⟩
    · intro a b x hx y z
      have hx' : x = 2 ∨ x = 4 := by
        fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
      rw [hcorr a b x hx' y z
        (invState (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 3
          then a x' y' z' else b x' y' z')) (chi_invState _),
        chi_bit]
      simp [invState, tgtJ, cols013]

theorem explicitC012 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ y z, a 0 y z = a' 0 y z ∧ a 1 y z = a' 1 y z ∧ a 2 y z = a' 2 y z) → sk a = sk a') ∧
      (∀ a b x, x = 3 ∨ x = 4 → ∀ y z,
        dec (sk a) b x y z =
          chi (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 2 then a x' y' z'
            else b x' y' z') x y z)}
      (3 ^ 320) := by
  obtain ⟨hmem, hlower⟩ := genericC012
  constructor
  · obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hmem
    refine ⟨M, inst, sk, dec, hcard, ?_, ?_⟩
    · intro a a' h
      apply hloc
      intro x y z hx
      fin_cases x
      · exact (h y z).1
      · exact (h y z).2.1
      · exact (h y z).2.2
      · simp [cols012] at hx
      · simp [cols012] at hx
    · intro a b x hx y z
      have hx' : cols012 x = false := by
        rcases hx with rfl | rfl <;> decide
      rw [hcorr a b x hx' y z, chi_bit]
      simp [tgtC, cols012]
  · intro n hn
    apply hlower
    obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hn
    refine ⟨M, inst, sk, dec, hcard, ?_, ?_⟩
    · intro a a' h
      apply hloc
      intro y z
      exact ⟨h 0 y z (by decide), h 1 y z (by decide), h 2 y z (by decide)⟩
    · intro a b x hx y z
      have hx' : x = 3 ∨ x = 4 := by
        fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
      rw [hcorr a b x hx' y z, chi_bit]
      simp [tgtC, cols012]

theorem explicitC013 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ y z, a 0 y z = a' 0 y z ∧ a 1 y z = a' 1 y z ∧ a 3 y z = a' 3 y z) → sk a = sk a') ∧
      (∀ a b x, x = 2 ∨ x = 4 → ∀ y z,
        dec (sk a) b x y z =
          chi (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 3 then a x' y' z'
            else b x' y' z') x y z)}
      (4 ^ 320) := by
  obtain ⟨hmem, hlower⟩ := genericC013
  constructor
  · obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hmem
    refine ⟨M, inst, sk, dec, hcard, ?_, ?_⟩
    · intro a a' h
      apply hloc
      intro x y z hx
      fin_cases x
      · exact (h y z).1
      · exact (h y z).2.1
      · simp [cols013] at hx
      · exact (h y z).2.2
      · simp [cols013] at hx
    · intro a b x hx y z
      have hx' : cols013 x = false := by
        rcases hx with rfl | rfl <;> decide
      rw [hcorr a b x hx' y z, chi_bit]
      simp [tgtC, cols013]
  · intro n hn
    apply hlower
    obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hn
    refine ⟨M, inst, sk, dec, hcard, ?_, ?_⟩
    · intro a a' h
      apply hloc
      intro y z
      exact ⟨h 0 y z (by decide), h 1 y z (by decide), h 3 y z (by decide)⟩
    · intro a b x hx y z
      have hx' : x = 2 ∨ x = 4 := by
        fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx (by decide)
      rw [hcorr a b x hx' y z, chi_bit]
      simp [tgtC, cols013]

theorem taskJ012 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool × Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ y z, a 0 y z = a' 0 y z ∧ a 1 y z = a' 1 y z ∧ a 2 y z = a' 2 y z) → sk a = sk a') ∧
      (∀ a b x, x = 3 ∨ x = 4 → ∀ y z p,
        chi p = (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 2 then a x' y' z'
          else b x' y' z') →
        (dec (sk a) b x y z).1 =
          chi (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 2 then a x' y' z'
            else b x' y' z') x y z ∧
        (true = true → (dec (sk a) b x y z).2 = p x y z))}
      (6 ^ 320) := by
  obtain ⟨hmem, hlower⟩ := explicitJ012
  constructor
  · obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hmem
    refine ⟨M, inst, sk, dec, hcard, hloc, ?_⟩
    intro a b x hx y z p hp
    rw [hcorr a b x hx y z p hp]
    exact ⟨rfl, fun _ => rfl⟩
  · intro n hn
    apply hlower
    obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hn
    refine ⟨M, inst, sk, dec, hcard, hloc, ?_⟩
    intro a b x hx y z p hp
    have h12 := hcorr a b x hx y z p hp
    rw [Prod.ext_iff]
    exact ⟨h12.1, h12.2 rfl⟩

theorem taskJ013 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool × Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ y z, a 0 y z = a' 0 y z ∧ a 1 y z = a' 1 y z ∧ a 3 y z = a' 3 y z) → sk a = sk a') ∧
      (∀ a b x, x = 2 ∨ x = 4 → ∀ y z p,
        chi p = (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 3 then a x' y' z'
          else b x' y' z') →
        (dec (sk a) b x y z).1 =
          chi (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 3 then a x' y' z'
            else b x' y' z') x y z ∧
        (true = true → (dec (sk a) b x y z).2 = p x y z))}
      (5 ^ 320) := by
  obtain ⟨hmem, hlower⟩ := explicitJ013
  constructor
  · obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hmem
    refine ⟨M, inst, sk, dec, hcard, hloc, ?_⟩
    intro a b x hx y z p hp
    rw [hcorr a b x hx y z p hp]
    exact ⟨rfl, fun _ => rfl⟩
  · intro n hn
    apply hlower
    obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hn
    refine ⟨M, inst, sk, dec, hcard, hloc, ?_⟩
    intro a b x hx y z p hp
    have h12 := hcorr a b x hx y z p hp
    rw [Prod.ext_iff]
    exact ⟨h12.1, h12.2 rfl⟩

theorem taskC012 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool × Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ y z, a 0 y z = a' 0 y z ∧ a 1 y z = a' 1 y z ∧ a 2 y z = a' 2 y z) → sk a = sk a') ∧
      (∀ a b x, x = 3 ∨ x = 4 → ∀ y z p,
        chi p = (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 2 then a x' y' z'
          else b x' y' z') →
        (dec (sk a) b x y z).1 =
          chi (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 2 then a x' y' z'
            else b x' y' z') x y z ∧
        (false = true → (dec (sk a) b x y z).2 = p x y z))}
      (3 ^ 320) := by
  obtain ⟨hmem, hlower⟩ := explicitC012
  constructor
  · obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hmem
    refine ⟨M, inst, sk,
      fun m b x y z => (dec m b x y z, false), hcard, hloc, ?_⟩
    intro a b x hx y z p hp
    exact ⟨hcorr a b x hx y z, fun hj => by simp at hj⟩
  · intro n hn
    apply hlower
    obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hn
    refine ⟨M, inst, sk,
      fun m b x y z => (dec m b x y z).1, hcard, hloc, ?_⟩
    intro a b x hx y z
    exact (hcorr a b x hx y z (invState
      (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 2 then a x' y' z'
        else b x' y' z')) (chi_invState _)).1

theorem taskC013 :
    IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
      (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool × Bool),
      @Fintype.card M inst = n ∧
      (∀ a a', (∀ y z, a 0 y z = a' 0 y z ∧ a 1 y z = a' 1 y z ∧ a 3 y z = a' 3 y z) → sk a = sk a') ∧
      (∀ a b x, x = 2 ∨ x = 4 → ∀ y z p,
        chi p = (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 3 then a x' y' z'
          else b x' y' z') →
        (dec (sk a) b x y z).1 =
          chi (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 3 then a x' y' z'
            else b x' y' z') x y z ∧
        (false = true → (dec (sk a) b x y z).2 = p x y z))}
      (4 ^ 320) := by
  obtain ⟨hmem, hlower⟩ := explicitC013
  constructor
  · obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hmem
    refine ⟨M, inst, sk,
      fun m b x y z => (dec m b x y z, false), hcard, hloc, ?_⟩
    intro a b x hx y z p hp
    exact ⟨hcorr a b x hx y z, fun hj => by simp at hj⟩
  · intro n hn
    apply hlower
    obtain ⟨M, inst, sk, dec, hcard, hloc, hcorr⟩ := hn
    refine ⟨M, inst, sk,
      fun m b x y z => (dec m b x y z).1, hcard, hloc, ?_⟩
    intro a b x hx y z
    exact (hcorr a b x hx y z (invState
      (fun x' y' z' => if x' = 0 ∨ x' = 1 ∨ x' = 3 then a x' y' z'
        else b x' y' z')) (chi_invState _)).1

/-- Exact one-way communication frontiers for the joint chi and
inverse-chi task, and for chi alone, across two three-column cuts.

`Task a0 a1 a2 b0 b1 joint k` says: Alice holds columns
`a0, a1, a2` and sends one message from a finite type `M`, the
sketch depending only on her columns; Bob holds columns `b0, b1`
and his decoder outputs a pair of bits per column. The first
component must be the chi output bit of the columnwise merged
state; when `joint = true` the second component must also be the
corresponding bit of the unique chi preimage `p` of the merged
state (when `joint = false` it is unconstrained, which is the
chi-alone task). The exact message alphabet, measured by
`Fintype.card`, is `k ^ 320`, one symbol per `(y, z)` row position.

For the adjacent cut Alice `{0,1,2}` against Bob `{3,4}`, the joint
alphabet is exactly `6 ^ 320`: per row position Alice's eight
triples collapse to six classes, five singletons and
`{(1,0,0),(1,1,0),(1,1,1)}`. For the non-adjacent cut Alice
`{0,1,3}` against Bob `{2,4}`, the joint alphabet is exactly
`5 ^ 320`: five classes, of sizes `3,2,1,1,1`. Adding the inverse
task to chi therefore reverses the adjacency comparison: chi alone
costs `3 ^ 320` on the adjacent cut but `4 ^ 320` on the
non-adjacent cut, while the joint task costs `6 ^ 320` adjacent
against `5 ^ 320` non-adjacent. The last conjunct anchors the layer
to the pinned EthLib `chi` by its first-row lane equation. -/
theorem result :
    let Task := fun (a0 a1 a2 b0 b1 : Fin 5) (joint : Bool) (k : Nat) =>
      IsLeast {n : Nat | ∃ (M : Type) (inst : Fintype M) (sk : State → M)
        (dec : M → State → Fin 5 → Fin 5 → Fin 64 → Bool × Bool),
        @Fintype.card M inst = n ∧
        (∀ a a', (∀ y z, a a0 y z = a' a0 y z ∧ a a1 y z = a' a1 y z ∧
          a a2 y z = a' a2 y z) → sk a = sk a') ∧
        (∀ a b x, x = b0 ∨ x = b1 → ∀ y z p,
          chi p = (fun x' y' z' => if x' = a0 ∨ x' = a1 ∨ x' = a2
            then a x' y' z' else b x' y' z') →
          (dec (sk a) b x y z).1 =
            chi (fun x' y' z' => if x' = a0 ∨ x' = a1 ∨ x' = a2
              then a x' y' z' else b x' y' z') x y z ∧
          (joint = true → (dec (sk a) b x y z).2 = p x y z))}
        (k ^ 320)
    Task 0 1 2 3 4 true 6 ∧ Task 0 1 3 2 4 true 5 ∧
    Task 0 1 2 3 4 false 3 ∧ Task 0 1 3 2 4 false 4 ∧
    (∀ A : EthLib.Cryptography.Hash.Keccak.State,
      (EthLib.Cryptography.Hash.Keccak.chi A).a0 =
        A.a0 ^^^ (~~~A.a1 &&& A.a2)) := by
  refine ⟨taskJ012, taskJ013, taskC012, taskC013, ?_⟩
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
