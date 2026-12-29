import EthLib.Cryptography.Proofs.Models.KeccakBits
import EthLib.Cryptography.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.Linear
import EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.Maximal

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

set_option autoImplicit false

namespace Contribution

open EthLib.Cryptography.Models.KeccakBits (xy zcoord column theta rho pi
  rhoOffset rhoOffset_eq rhoOffset_lt ofLanes theta_ofLanes rho_ofLanes
  pi_ofLanes stateBit_ofLanes stateBit_index)
open EthLib.Cryptography.Hash.Keccak (State bitIndex lambda RHO LANES)

/-! ## The lambda wiring tensor in closed form -/

-- Adapted with attribution from the CC0 source of PR #4528: `lamBit`, its closed form and the contraction identity.

private def rhoOff (x y : Fin 5) : Fin 64 :=
  ⟨(RHO[x.val + 5 * y.val]'(by simp only [LANES]; omega)).toNat, by
    rw [← rhoOffset_eq]; exact rhoOffset_lt x y⟩

private lemma rhoOff_val (x y : Fin 5) : (rhoOff x y).val = rhoOffset x y := by
  simp [rhoOff, rhoOffset_eq]

private lemma xy_3mul (x y : Fin 5) : xy (x.val + 3 * y.val) = x + 3 * y := by
  revert x y; decide
private lemma xy_4 (x : Fin 5) : xy (x.val + 4) = x - 1 := by revert x; decide
private lemma xy_1 (x : Fin 5) : xy (x.val + 1) = x + 1 := by revert x; decide

private lemma zcoord_sub (z r : Fin 64) : zcoord (z.val + 64 - r.val) = z - r := by
  apply Fin.ext
  simp only [zcoord, Fin.val_sub]
  have hr : r.val < 64 := r.isLt
  omega

private lemma zcoord_pred (w : Fin 64) : zcoord (w.val + 63) = w - 1 := by
  apply Fin.ext
  simp only [zcoord, Fin.val_sub]
  change (w.val + 63) % 64 = (64 - 1 + w.val) % 64
  omega

private lemma fin5_triple_ne (u : Fin 5) :
    u ≠ u - 1 ∧ u ≠ u + 1 ∧ u - 1 ≠ u + 1 := by
  revert u; decide

/-- Singleton wiring bit of `lambda = pi ∘ rho ∘ theta`. -/
private def lamBit (x ax y ay : Fin 5) (z az : Fin 64) : Bool :=
  pi (rho (theta (fun x' y' z' ↦
    Nat.beq x'.val ax.val && Nat.beq y'.val ay.val && Nat.beq z'.val az.val))) x y z

/-- Closed form: only the depth offset `d = z - az` matters. -/
private def lamBool (x ax y ay : Fin 5) (d : Fin 64) : Bool :=
  let u : Fin 5 := x + 3 * y
  let r : Fin 64 := rhoOff u x
  (ax == u && ay == x && d == r) ||
  (ax == u - 1 && d == r) ||
  (ax == u + 1 && d == r + 1)

private lemma xor5_single (ay : Fin 5) (p : Bool) :
    (((((p && (0 == ay)) ^^ (p && (1 == ay))) ^^ (p && (2 == ay))) ^^
      (p && (3 == ay))) ^^ (p && (4 == ay))) = p := by
  cases p <;> revert ay <;> decide

private lemma beq_sub_iff (z r az : Fin 64) :
    ((z - r) == az) = ((z - az) == r) := by
  by_cases h : z - r = az
  · have h' : z - az = r := by rw [← h, sub_sub_cancel]
    simp [h, h']
  · have h' : z - az ≠ r := fun heq ↦ h (by rw [← heq, sub_sub_cancel])
    simp [h, h']

private lemma lamBit_eq_lamBool (x ax y ay : Fin 5) (z az : Fin 64) :
    lamBit x ax y ay z az = lamBool x ax y ay (z - az) := by
  have hfin5 : ∀ a b : Fin 5, Nat.beq a.val b.val = (a == b) := fun _ _ ↦ rfl
  have hfin64 : ∀ a b : Fin 64, Nat.beq a.val b.val = (a == b) := fun _ _ ↦ rfl
  unfold lamBit lamBool pi rho theta column
  simp only [hfin5, hfin64, xy_3mul, xy_4, xy_1, ← rhoOff_val, zcoord_sub,
    zcoord_pred]
  set u : Fin 5 := x + 3 * y
  set r : Fin 64 := rhoOff u x
  have hcol : ∀ (c : Fin 5) (w : Fin 64),
      (((((c == ax && (0 == ay) && (w == az)) ^^
        (c == ax && (1 == ay) && (w == az))) ^^
        (c == ax && (2 == ay) && (w == az))) ^^
        (c == ax && (3 == ay) && (w == az))) ^^
        (c == ax && (4 == ay) && (w == az))) = (c == ax && (w == az)) := by
    intro c w
    have hre : ∀ b0 b1 b2 : Bool, (b0 && b1 && b2) = ((b0 && b2) && b1) := by
      decide
    simp only [hre]; exact xor5_single ay (c == ax && (w == az))
  rw [hcol (u - 1) (z - r), hcol (u + 1) (z - r - 1)]
  simp only [sub_sub, beq_sub_iff]
  have hne := fin5_triple_ne u
  have hsym : ∀ a b : Fin 5, (a == b) = (b == a) := fun a b ↦ by
    by_cases h : a = b <;> simp [h, eq_comm]
  rw [hsym u ax, hsym (u - 1) ax, hsym (u + 1) ax, hsym x ay]
  by_cases h0 : ax = u
  · subst h0
    simp [beq_eq_false_iff_ne.mpr hne.1, beq_eq_false_iff_ne.mpr hne.2.1]
  · by_cases h1 : ax = u - 1
    · subst h1
      simp [beq_eq_false_iff_ne.mpr hne.1.symm,
        beq_eq_false_iff_ne.mpr hne.2.2]
    · by_cases h2 : ax = u + 1
      · subst h2
        simp [beq_eq_false_iff_ne.mpr hne.2.1.symm,
          beq_eq_false_iff_ne.mpr hne.2.2.symm]
      · simp [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1,
          beq_eq_false_iff_ne.mpr h2]

private lemma cond_or_disj {R : Type*} [CommRing R] {b1 b2 : Bool}
    (h : ¬ (b1 = true ∧ b2 = true)) :
    cond (b1 || b2) (1 : R) 0 = cond b1 1 0 + cond b2 1 0 := by
  cases b1 <;> cases b2 <;> simp_all

private lemma cond_lamBool {R : Type*} [CommRing R]
    (x ax y ay : Fin 5) (d : Fin 64) :
    cond (lamBool x ax y ay d) (1 : R) 0 =
      cond (ax == x + 3 * y && ay == x && d == rhoOff (x + 3 * y) x) 1 0 +
      cond (ax == (x + 3 * y) - 1 && d == rhoOff (x + 3 * y) x) 1 0 +
      cond (ax == (x + 3 * y) + 1 && d == rhoOff (x + 3 * y) x + 1) 1 0 := by
  unfold lamBool
  set u : Fin 5 := x + 3 * y
  have hne := fin5_triple_ne u
  rw [cond_or_disj, cond_or_disj]
  · intro ⟨h1, h2⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact hne.1 (h1.1.1.symm.trans h2.1)
  · intro ⟨h1, h2⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
    rcases h1 with ⟨⟨ha, _⟩, _⟩ | ⟨ha, _⟩
    · exact hne.2.1 (ha.symm.trans h2.1)
    · exact hne.2.2 (ha.symm.trans h2.1)

private lemma cond_xor_char2 {R : Type*} [CommRing R] [CharP R 2]
    (a b : Bool) :
    cond (a ^^ b) (1 : R) 0 = cond a 1 0 + cond b 1 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  cases a <;> cases b <;> simp [← two_mul, h2]

private lemma ofLanes_eq_bit (A : State) (x y : Fin 5) (z : Fin 64) :
    ofLanes A x y z = A.bit (bitIndex x y z) := by
  have h1 := stateBit_ofLanes A (bitIndex x y z)
  have h2 := stateBit_index (ofLanes A) x y z
  have hidx : (bitIndex x y z).val =
      EthLib.Cryptography.Models.KeccakBits.index x y z := rfl
  rw [← hidx] at h2
  exact h2.symm.trans h1

private lemma lambda_bit_ofLanes (A : State) (x y : Fin 5) (z : Fin 64) :
    (lambda A).bit (bitIndex x y z) = pi (rho (theta (ofLanes A))) x y z := by
  rw [← ofLanes_eq_bit, lambda, pi_ofLanes, rho_ofLanes, theta_ofLanes]

private lemma cond_and_mul {R : Type*} [CommRing R] (a b : Bool) :
    cond (a && b) (1 : R) 0 = cond a 1 0 * cond b 1 0 := by
  cases a <;> cases b <;> simp

private lemma sum_cond_beq_fin {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n) (f : Fin n → R) :
    (∑ a : Fin n, cond (a == c) (1 : R) 0 * f a) = f c := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro a _ ha; simp [ha]
  · intro hc; exact absurd (Finset.mem_univ c) hc

private lemma sum_cond_sub_beq_fin64 {R : Type*} [CommRing R]
    (z r : Fin 64) (f : Fin 64 → R) :
    (∑ az : Fin 64, cond ((z - az) == r) (1 : R) 0 * f az) = f (z - r) := by
  rw [Finset.sum_eq_single (z - r)]
  · simp
  · intro az _ haz
    have hne : z - az ≠ r := fun h ↦ haz (by rw [← h, sub_sub_cancel])
    simp [hne]
  · intro hc; exact absurd (Finset.mem_univ (z - r)) hc

/-- The wiring tensor contracts to the EthLib `lambda` bit in
characteristic two, for every state and position. -/
private lemma lambda_kernel_identity {R : Type*} [CommRing R] [CharP R 2]
    (A : State) (x y : Fin 5) (z : Fin 64) :
    cond ((lambda A).bit (bitIndex x y z)) (1 : R) 0 =
      ∑ ax : Fin 5, ∑ ay : Fin 5, ∑ az : Fin 64,
        cond (lamBit x ax y ay z az) 1 0 *
          cond (A.bit (bitIndex ax ay az)) 1 0 := by
  rw [lambda_bit_ofLanes]
  unfold pi rho theta column
  simp only [xy_3mul, xy_4, xy_1, ← rhoOff_val, zcoord_sub, zcoord_pred,
    ofLanes_eq_bit, cond_xor_char2]
  set u : Fin 5 := x + 3 * y
  set r : Fin 64 := rhoOff u x
  have h1 : ∀ ax ay : Fin 5, ∀ az : Fin 64,
      cond (lamBit x ax y ay z az) (1 : R) 0 *
          cond (A.bit (bitIndex ax ay az)) 1 0 =
        cond (ax == u) 1 0 * (cond (ay == x) 1 0 *
          (cond ((z - az) == r) 1 0 * cond (A.bit (bitIndex ax ay az)) 1 0)) +
        cond (ax == u - 1) 1 0 *
          (cond ((z - az) == r) 1 0 * cond (A.bit (bitIndex ax ay az)) 1 0) +
        cond (ax == u + 1) 1 0 *
          (cond ((z - az) == r + 1) 1 0 *
            cond (A.bit (bitIndex ax ay az)) 1 0) := by
    intro ax ay az
    rw [lamBit_eq_lamBool, cond_lamBool]
    simp only [u, r, cond_and_mul, add_mul, mul_assoc]
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_cond_sub_beq_fin64, sum_cond_beq_fin]
  rw [← sub_sub, Fin.sum_univ_five, Fin.sum_univ_five]
  abel

/-! ## Output-row strips of the lambda wiring tensor

A strip fixes the output rows of the wiring tensor and keeps all five output
columns, all 25 input positions and the whole depth mode.  Adapted with
attribution from the CC0 source of PR #4739 (single output rows): `Sstrip`,
`cpS`, `strip_key`, `upper_strip`, `le_of_unit_factor`, `lower_core`,
`cpS_succ`, `cpS_mono`, `cpS_Kstrip_iff` and `strip_closed`. -/

/-- The wiring tensor restricted to the output row `y0`, in closed form. -/
private def Sstrip (R : Type*) [CommRing R] (y0 : Fin 5)
    (X : Fin 5 × Fin 5) (ay : Fin 5) (Z : Fin 64 × Fin 64) : R :=
  cond (lamBool X.1 X.2 y0 ay (Z.1 - Z.2)) 1 0

/-- Coordinate-separable term count for a strip-shaped tensor. -/
private def cpS {R : Type*} [CommRing R] {Y J : Type*}
    (H : (Fin 5 × Fin 5) → Y → J → R) (r : ℕ) : Prop :=
  ∃ (f : Fin r → (Fin 5 × Fin 5) → R) (g : Fin r → Y → R) (h : Fin r → J → R),
    ∀ X ay z, H X ay z = ∑ t, f t X * g t ay * h t z

/-- Depth-weighted terminal evaluator. -/
private def Kof {R : Type*} [CommRing R] {Y : Type*}
    (H : (Fin 5 × Fin 5) → Y → (Fin 64 × Fin 64) → R) :
    (Fin 5 × Fin 5) → Y → (Fin 64 × (Fin 64 → R)) → R :=
  fun X ay w => ∑ c : Fin 64, H X ay (w.1, c) * w.2 c

private lemma strip_key (R : Type*) [CommRing R] (y0 : Fin 5)
    (X : Fin 5 × Fin 5) (ay : Fin 5) (Z : Fin 64 × Fin 64) :
    Sstrip R y0 X ay Z = ∑ x : Fin 5,
      ((if X = (x, x + 3 * y0) then (1 : R) else 0) * (if ay = x then 1 else 0) *
          (if Z.1 - Z.2 = rhoOff (x + 3 * y0) x then 1 else 0) +
        (if X = (x, x + 3 * y0 - 1) then (1 : R) else 0) * 1 *
          (if Z.1 - Z.2 = rhoOff (x + 3 * y0) x then 1 else 0) +
        (if X = (x, x + 3 * y0 + 1) then (1 : R) else 0) * 1 *
          (if Z.1 - Z.2 = rhoOff (x + 3 * y0) x + 1 then 1 else 0)) := by
  obtain ⟨x, ax⟩ := X
  unfold Sstrip
  rw [cond_lamBool, Finset.sum_eq_single x]
  · simp only [cond_and_mul]
    simp only [Bool.cond_eq_ite, beq_iff_eq, Prod.mk.injEq, true_and, mul_one]
  · intro b _ hb
    have : x ≠ b := fun h => hb h.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma upper_strip (R : Type*) [CommRing R] (y0 : Fin 5) :
    cpS (Sstrip R y0) 15 := by
  unfold cpS
  refine ⟨![fun X => if X = (0, (0 + 3 * y0)) then (1 : R) else 0,
    fun X => if X = (0, (0 + 3 * y0) - 1) then (1 : R) else 0,
    fun X => if X = (0, (0 + 3 * y0) + 1) then (1 : R) else 0,
    fun X => if X = (1, (1 + 3 * y0)) then (1 : R) else 0,
    fun X => if X = (1, (1 + 3 * y0) - 1) then (1 : R) else 0,
    fun X => if X = (1, (1 + 3 * y0) + 1) then (1 : R) else 0,
    fun X => if X = (2, (2 + 3 * y0)) then (1 : R) else 0,
    fun X => if X = (2, (2 + 3 * y0) - 1) then (1 : R) else 0,
    fun X => if X = (2, (2 + 3 * y0) + 1) then (1 : R) else 0,
    fun X => if X = (3, (3 + 3 * y0)) then (1 : R) else 0,
    fun X => if X = (3, (3 + 3 * y0) - 1) then (1 : R) else 0,
    fun X => if X = (3, (3 + 3 * y0) + 1) then (1 : R) else 0,
    fun X => if X = (4, (4 + 3 * y0)) then (1 : R) else 0,
    fun X => if X = (4, (4 + 3 * y0) - 1) then (1 : R) else 0,
    fun X => if X = (4, (4 + 3 * y0) + 1) then (1 : R) else 0],
    ![fun a => if a = 0 then (1 : R) else 0,
    fun _ => (1 : R),
    fun _ => (1 : R),
    fun a => if a = 1 then (1 : R) else 0,
    fun _ => (1 : R),
    fun _ => (1 : R),
    fun a => if a = 2 then (1 : R) else 0,
    fun _ => (1 : R),
    fun _ => (1 : R),
    fun a => if a = 3 then (1 : R) else 0,
    fun _ => (1 : R),
    fun _ => (1 : R),
    fun a => if a = 4 then (1 : R) else 0,
    fun _ => (1 : R),
    fun _ => (1 : R)],
    ![fun Z => if Z.1 - Z.2 = rhoOff (0 + 3 * y0) 0 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (0 + 3 * y0) 0 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (0 + 3 * y0) 0 + 1 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (1 + 3 * y0) 1 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (1 + 3 * y0) 1 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (1 + 3 * y0) 1 + 1 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (2 + 3 * y0) 2 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (2 + 3 * y0) 2 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (2 + 3 * y0) 2 + 1 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (3 + 3 * y0) 3 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (3 + 3 * y0) 3 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (3 + 3 * y0) 3 + 1 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (4 + 3 * y0) 4 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (4 + 3 * y0) 4 then (1 : R) else 0,
    fun Z => if Z.1 - Z.2 = rhoOff (4 + 3 * y0) 4 + 1 then (1 : R) else 0], ?_⟩
  intro X ay Z
  rw [strip_key, Fin.sum_univ_five]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero]
  ring

/-! ## Lower bound machinery -/

/-- If a matrix with unit determinant factors through width `r`, then `n ≤ r`. -/
private lemma le_of_unit_factor {R : Type*} [CommRing R] [Nontrivial R] {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (hM : IsUnit M.det)
    (A : Matrix (Fin n) (Fin r) R) (B : Matrix (Fin r) (Fin n) R) (hAB : A * B = M) :
    n ≤ r := by
  apply le_of_fin_surjective R (Matrix.mulVecLin A)
  intro v
  refine ⟨Matrix.mulVec B (Matrix.mulVec M⁻¹ v), ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hAB, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]

/-- Index data of the certificate: row `X`, input row `ay` and depth `d`. -/
private def lsX (y0 : Fin 5) (i : Fin 15) : Fin 5 × Fin 5 :=
  let x : Fin 5 := ⟨i.val / 3, by omega⟩
  let u : Fin 5 := x + 3 * y0
  (x, if i.val % 3 = 0 then u else if i.val % 3 = 1 then u - 1 else u + 1)

private def lsA (i : Fin 15) : Fin 5 :=
  let x : Fin 5 := ⟨i.val / 3, by omega⟩
  if i.val % 3 = 1 then x + 1 else x

private def lsD (y0 : Fin 5) (i : Fin 15) : Fin 64 :=
  let x : Fin 5 := ⟨i.val / 3, by omega⟩
  if i.val % 3 = 2 then rhoOff (x + 3 * y0) x + 1 else rhoOff (x + 3 * y0) x

private lemma lower_core (R : Type*) [CommRing R] [Nontrivial R] (y0 : Fin 5) {n : ℕ}
    (e : Fin n → Fin 15)
    (hd : ∀ i, lamBool (lsX y0 (e i)).1 (lsX y0 (e i)).2 y0 (lsA (e i)) (lsD y0 (e i)) = true)
    (hl : ∀ i j, i < j →
      lamBool (lsX y0 (e i)).1 (lsX y0 (e i)).2 y0 (lsA (e j)) (lsD y0 (e j)) = false)
    (r : ℕ) (h : cpS (Sstrip R y0) r) : n ≤ r := by
  obtain ⟨f, g, k, hfgk⟩ := h
  let M : Matrix (Fin n) (Fin n) R := fun i j =>
    Sstrip R y0 (lsX y0 (e i)) (lsA (e j)) (lsD y0 (e j), 0)
  refine le_of_unit_factor M ?_ (Matrix.of fun i t => f t (lsX y0 (e i)))
    (Matrix.of fun t j => g t (lsA (e j)) * k t (lsD y0 (e j), 0)) ?_
  · rw [Matrix.det_of_isLowerTriangular M ?_]
    · simp [M, Sstrip, hd]
    · intro i j hij
      simp [M, Sstrip, hl i j (OrderDual.toDual_lt_toDual.mp hij)]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, M, hfgk, mul_assoc]

private lemma cpS_succ {R : Type*} [CommRing R] {Y J : Type*}
    {H : (Fin 5 × Fin 5) → Y → J → R} {r : ℕ} (h : cpS H r) :
    cpS H (r + 1) := by
  obtain ⟨f, g, hh, hsum⟩ := h
  refine ⟨Fin.snoc f 0, Fin.snoc g 0, Fin.snoc hh 0, ?_⟩
  intro X ay z
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, mul_zero,
    add_zero]
  exact hsum X ay z

private lemma cpS_mono {R : Type*} [CommRing R] {Y J : Type*}
    {H : (Fin 5 × Fin 5) → Y → J → R} {r r' : ℕ} (hr : r ≤ r')
    (h : cpS H r) : cpS H r' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := cpS_succ ih
    rwa [Nat.add_assoc] at this

/-- The terminal evaluator has the same coordinate-separable term count. -/
private lemma cpS_Kof_iff {R : Type*} [CommRing R] {Y : Type*}
    (H : (Fin 5 × Fin 5) → Y → (Fin 64 × Fin 64) → R) (r : ℕ) :
    cpS (Kof H) r ↔ cpS H r := by
  constructor
  · rintro ⟨f, g, hh, hsum⟩
    refine ⟨f, g, fun t Z => hh t (Z.1, fun c => if c = Z.2 then 1 else 0), ?_⟩
    intro X ay Z
    have := hsum X ay (Z.1, fun c => if c = Z.2 then 1 else 0)
    rw [Kof] at this
    simp only [Finset.sum_ite_eq' Finset.univ Z.2
      (fun c => H X ay (Z.1, c)), Finset.mem_univ, ite_true,
      mul_ite, mul_one, mul_zero] at this
    rw [← this]
  · rintro ⟨f, g, hh, hsum⟩
    refine ⟨f, g, fun t w => ∑ c : Fin 64, hh t (w.1, c) * w.2 c, ?_⟩
    intro X ay w
    rw [Kof]
    have : ∀ c : Fin 64, H X ay (w.1, c) * w.2 c =
        ∑ t : Fin r, f t X * g t ay * (hh t (w.1, c) * w.2 c) := by
      intro c
      rw [hsum X ay (w.1, c), Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]

private lemma strip_closed (R : Type*) [CommRing R] (y0 : Fin 5)
    (X : Fin 5 × Fin 5) (ay : Fin 5) (Z : Fin 64 × Fin 64) :
    cond (lamBit X.1 X.2 y0 ay Z.1 Z.2) (1 : R) 0 = Sstrip R y0 X ay Z := by
  rw [Sstrip, lamBit_eq_lamBool]

private lemma strip_exact (R : Type*) [CommRing R] [Nontrivial R] (y0 : Fin 5)
    (hy : y0 = 1 ∨ y0 = 2) (r : ℕ) : cpS (Sstrip R y0) r ↔ 15 ≤ r := by
  constructor
  · intro h
    rcases hy with rfl | rfl
    · exact lower_core R 1 (n := 15) id (by decide) (by decide) r h
    · exact lower_core R 2 (n := 15) id (by decide) (by decide) r h
  · intro hle
    exact cpS_mono hle (upper_strip R y0)

/-! ## The two-output-row strip on rows 1 and 2

`Y` becomes `Bool × Fin 5`: the Bool selects the output row (`false` is row 1,
`true` is row 2) and the `Fin 5` is the input row.  Twenty of the twenty-five
X-slices carry a single rank-one atom (the *private* slices); the five slices
at `X = (x, x + 3 * 1 - 1) = (x, x + 3 * 2 + 1)` carry one atom of each row
(the *shared* slices).  Unlike rows {3,4} (#4867, exact 29), this pair admits
no saving: the exact value is 30 = 15 + 15. -/

private def row2 (s : Bool) : Fin 5 := cond s 2 1

/-- The wiring tensor restricted to the output rows 1 and 2. -/
private def S2 (R : Type*) [CommRing R] (X : Fin 5 × Fin 5) (ay : Bool × Fin 5)
    (Z : Fin 64 × Fin 64) : R :=
  cond (lamBool X.1 X.2 (row2 ay.1) ay.2 (Z.1 - Z.2)) 1 0

private lemma S2_at (R : Type*) [CommRing R] (X : Fin 5 × Fin 5)
    (ay : Bool × Fin 5) (d : Fin 64) :
    S2 R X ay (d, 0) = cond (lamBool X.1 X.2 (row2 ay.1) ay.2 d) 1 0 := by
  show cond (lamBool X.1 X.2 (row2 ay.1) ay.2 (d - 0)) (1 : R) 0 = _
  rw [sub_zero]

/-! ### Upper bound: 30 terms, the thirty atoms -/

private lemma upper30 (R : Type*) [CommRing R] : cpS (S2 R) 30 := by
  unfold cpS
  refine ⟨
    ![(fun X => if X = (0, 0 + 3 * 1) then (1 : R) else 0),
      (fun X => if X = (0, 0 + 3 * 1 + 1) then (1 : R) else 0),
      (fun X => if X = (0, 0 + 3 * 2) then (1 : R) else 0),
      (fun X => if X = (0, 0 + 3 * 2 - 1) then (1 : R) else 0),
      (fun X => if X = (0, 0 + 3 * 1 - 1) then (1 : R) else 0),
      (fun X => if X = (0, 0 + 3 * 2 + 1) then (1 : R) else 0),
      (fun X => if X = (1, 1 + 3 * 1) then (1 : R) else 0),
      (fun X => if X = (1, 1 + 3 * 1 + 1) then (1 : R) else 0),
      (fun X => if X = (1, 1 + 3 * 2) then (1 : R) else 0),
      (fun X => if X = (1, 1 + 3 * 2 - 1) then (1 : R) else 0),
      (fun X => if X = (1, 1 + 3 * 1 - 1) then (1 : R) else 0),
      (fun X => if X = (1, 1 + 3 * 2 + 1) then (1 : R) else 0),
      (fun X => if X = (2, 2 + 3 * 1) then (1 : R) else 0),
      (fun X => if X = (2, 2 + 3 * 1 + 1) then (1 : R) else 0),
      (fun X => if X = (2, 2 + 3 * 2) then (1 : R) else 0),
      (fun X => if X = (2, 2 + 3 * 2 - 1) then (1 : R) else 0),
      (fun X => if X = (2, 2 + 3 * 1 - 1) then (1 : R) else 0),
      (fun X => if X = (2, 2 + 3 * 2 + 1) then (1 : R) else 0),
      (fun X => if X = (3, 3 + 3 * 1) then (1 : R) else 0),
      (fun X => if X = (3, 3 + 3 * 1 + 1) then (1 : R) else 0),
      (fun X => if X = (3, 3 + 3 * 2) then (1 : R) else 0),
      (fun X => if X = (3, 3 + 3 * 2 - 1) then (1 : R) else 0),
      (fun X => if X = (3, 3 + 3 * 1 - 1) then (1 : R) else 0),
      (fun X => if X = (3, 3 + 3 * 2 + 1) then (1 : R) else 0),
      (fun X => if X = (4, 4 + 3 * 1) then (1 : R) else 0),
      (fun X => if X = (4, 4 + 3 * 1 + 1) then (1 : R) else 0),
      (fun X => if X = (4, 4 + 3 * 2) then (1 : R) else 0),
      (fun X => if X = (4, 4 + 3 * 2 - 1) then (1 : R) else 0),
      (fun X => if X = (4, 4 + 3 * 1 - 1) then (1 : R) else 0),
      (fun X => if X = (4, 4 + 3 * 2 + 1) then (1 : R) else 0)],
    ![(fun ay => cond ay.1 0 (if ay.2 = 0 then (1 : R) else 0)),
      (fun ay => cond ay.1 0 (1 : R)),
      (fun ay => cond ay.1 (if ay.2 = 0 then (1 : R) else 0) 0),
      (fun ay => cond ay.1 (1 : R) 0),
      (fun ay => cond ay.1 0 (1 : R)),
      (fun ay => cond ay.1 (1 : R) 0),
      (fun ay => cond ay.1 0 (if ay.2 = 1 then (1 : R) else 0)),
      (fun ay => cond ay.1 0 (1 : R)),
      (fun ay => cond ay.1 (if ay.2 = 1 then (1 : R) else 0) 0),
      (fun ay => cond ay.1 (1 : R) 0),
      (fun ay => cond ay.1 0 (1 : R)),
      (fun ay => cond ay.1 (1 : R) 0),
      (fun ay => cond ay.1 0 (if ay.2 = 2 then (1 : R) else 0)),
      (fun ay => cond ay.1 0 (1 : R)),
      (fun ay => cond ay.1 (if ay.2 = 2 then (1 : R) else 0) 0),
      (fun ay => cond ay.1 (1 : R) 0),
      (fun ay => cond ay.1 0 (1 : R)),
      (fun ay => cond ay.1 (1 : R) 0),
      (fun ay => cond ay.1 0 (if ay.2 = 3 then (1 : R) else 0)),
      (fun ay => cond ay.1 0 (1 : R)),
      (fun ay => cond ay.1 (if ay.2 = 3 then (1 : R) else 0) 0),
      (fun ay => cond ay.1 (1 : R) 0),
      (fun ay => cond ay.1 0 (1 : R)),
      (fun ay => cond ay.1 (1 : R) 0),
      (fun ay => cond ay.1 0 (if ay.2 = 4 then (1 : R) else 0)),
      (fun ay => cond ay.1 0 (1 : R)),
      (fun ay => cond ay.1 (if ay.2 = 4 then (1 : R) else 0) 0),
      (fun ay => cond ay.1 (1 : R) 0),
      (fun ay => cond ay.1 0 (1 : R)),
      (fun ay => cond ay.1 (1 : R) 0)],
    ![(fun Z => if Z.1 - Z.2 = rhoOff (0 + 3 * 1) 0 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (0 + 3 * 1) 0 + 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (0 + 3 * 2) 0 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (0 + 3 * 2) 0 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (0 + 3 * 1) 0 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (0 + 3 * 2) 0 + 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (1 + 3 * 1) 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (1 + 3 * 1) 1 + 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (1 + 3 * 2) 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (1 + 3 * 2) 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (1 + 3 * 1) 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (1 + 3 * 2) 1 + 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (2 + 3 * 1) 2 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (2 + 3 * 1) 2 + 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (2 + 3 * 2) 2 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (2 + 3 * 2) 2 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (2 + 3 * 1) 2 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (2 + 3 * 2) 2 + 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (3 + 3 * 1) 3 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (3 + 3 * 1) 3 + 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (3 + 3 * 2) 3 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (3 + 3 * 2) 3 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (3 + 3 * 1) 3 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (3 + 3 * 2) 3 + 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (4 + 3 * 1) 4 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (4 + 3 * 1) 4 + 1 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (4 + 3 * 2) 4 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (4 + 3 * 2) 4 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (4 + 3 * 1) 4 then (1 : R) else 0),
      (fun Z => if Z.1 - Z.2 = rhoOff (4 + 3 * 2) 4 + 1 then (1 : R) else 0)], ?_⟩
  intro X ay Z
  obtain ⟨s, a⟩ := ay
  cases s
  · show Sstrip R 1 X a Z = _
    rw [strip_key, Fin.sum_univ_five]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero, Bool.cond_false]
    ring
  · show Sstrip R 2 X a Z = _
    rw [strip_key, Fin.sum_univ_five]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero, Bool.cond_true]
    ring

/-! ### Private and shared X-slices of the {1,2} strip -/

private def pAx (p : Fin 5 × Fin 4) : Fin 5 :=
  if p.2 = 0 then p.1 + 3 * 1 else if p.2 = 1 then p.1 + 3 * 1 + 1
    else if p.2 = 2 then p.1 + 3 * 2 else p.1 + 3 * 2 - 1

private def pXc (p : Fin 5 × Fin 4) : Fin 5 × Fin 5 := (p.1, pAx p)

private def shXc (k : Fin 5) : Fin 5 × Fin 5 := (k, k + 3 * 1 - 1)

private def encX : (Fin 5 × Fin 4) ⊕ Fin 5 → Fin 5 × Fin 5 := Sum.elim pXc shXc

private def decX (X : Fin 5 × Fin 5) : (Fin 5 × Fin 4) ⊕ Fin 5 :=
  if X.2 = X.1 + 3 * 1 then Sum.inl (X.1, 0)
  else if X.2 = X.1 + 3 * 1 + 1 then Sum.inl (X.1, 1)
  else if X.2 = X.1 + 3 * 2 then Sum.inl (X.1, 2)
  else if X.2 = X.1 + 3 * 2 - 1 then Sum.inl (X.1, 3)
  else Sum.inr X.1

private lemma decX_encX : ∀ q, decX (encX q) = q := by decide

private lemma encX_decX : ∀ X, encX (decX X) = X := by decide

private def eqX : ((Fin 5 × Fin 4) ⊕ Fin 5) ≃ (Fin 5 × Fin 5) :=
  ⟨encX, decX, decX_encX, encX_decX⟩

private lemma pXc_ne_shXc : ∀ (p : Fin 5 × Fin 4) (k : Fin 5), pXc p ≠ shXc k := by decide

private lemma shXc_inj : ∀ k k' : Fin 5, shXc k = shXc k' → k = k' := by decide

private def privB (p : Fin 5 × Fin 4) (ay : Bool × Fin 5) (d : Fin 64) : Bool :=
  lamBool (pXc p).1 (pXc p).2 (row2 ay.1) ay.2 d

/-- A position at which exactly the private slice `p₀`, and possibly the
private slice singled out by `negTab`, is nonzero. -/
private def posTab (p : Fin 5 × Fin 4) : (Bool × Fin 5) × Fin 64 :=
  if p.2 = 0 then ((false, p.1), rhoOff (p.1 + 3 * 1) p.1)
  else if p.2 = 1 then ((false, 0), rhoOff (p.1 + 3 * 1) p.1 + 1)
  else if p.2 = 2 then ((true, p.1), rhoOff (p.1 + 3 * 2) p.1)
  else ((true, p.1 + 1), rhoOff (p.1 + 3 * 2) p.1)

private def negTab (p : Fin 5 × Fin 4) : (Bool × Fin 5) × Fin 64 :=
  if p.2 = 2 then ((true, p.1 + 1), rhoOff (p.1 + 3 * 2) p.1) else ((false, 0), 0)

private lemma tab_key : ∀ p₀ p : Fin 5 × Fin 4,
    privB p (posTab p₀).1 (posTab p₀).2
      = (decide (p = p₀) || privB p (negTab p₀).1 (negTab p₀).2) := by decide

private lemma tab_neg : ∀ p₀ p : Fin 5 × Fin 4,
    privB p (negTab p₀).1 (negTab p₀).2 = true → p ≠ p₀ := by decide

private lemma S2_priv (R : Type*) [CommRing R] (p : Fin 5 × Fin 4)
    (ay : Bool × Fin 5) (d : Fin 64) :
    S2 R (pXc p) ay (d, 0) = cond (privB p ay d) 1 0 := S2_at R _ _ _

private lemma single_eq_diff {K : Type*} [Field K] (p₀ : Fin 5 × Fin 4) :
    (fun p : Fin 5 × Fin 4 => S2 K (pXc p) (posTab p₀).1 ((posTab p₀).2, 0))
      - (fun p : Fin 5 × Fin 4 => S2 K (pXc p) (negTab p₀).1 ((negTab p₀).2, 0))
      = Pi.single p₀ (1 : K) := by
  funext p
  simp only [Pi.sub_apply, S2_priv, Pi.single_apply]
  rw [tab_key p₀ p]
  cases hb : privB p (negTab p₀).1 (negTab p₀).2
  · by_cases hp : p = p₀ <;> simp [hp]
  · have hne : p ≠ p₀ := tab_neg p₀ p hb
    simp [hne]

/-! ### The lossless peel of the twenty private slices -/

private def Qr (K : Type*) [Field K] :
    ((Fin 5 × Fin 5) → K) →ₗ[K] ((Fin 5 × Fin 4) → K) where
  toFun v := fun p => v (pXc p)
  map_add' u v := by funext p; simp
  map_smul' c v := by funext p; simp

private lemma Qr_apply {K : Type*} [Field K] (v : (Fin 5 × Fin 5) → K)
    (p : Fin 5 × Fin 4) : Qr K v p = v (pXc p) := rfl

private lemma peel30 {K : Type*} [Field K] (n : ℕ)
    (f : Fin n → (Fin 5 × Fin 5) → K) (g : Fin n → (Bool × Fin 5) → K)
    (h : Fin n → (Fin 64 × Fin 64) → K)
    (hcp : ∀ X ay Z, S2 K X ay Z = ∑ t : Fin n, f t X * g t ay * h t Z) :
    ∃ (S : Finset (Fin n)) (F : Fin n → Fin 5 → K)
      (w : (Fin 5 × Fin 4) → Fin 5 → K),
      S.card = 20 ∧ (∀ t ∈ S, F t = 0) ∧
      ∀ (k : Fin 5) (ay : Bool × Fin 5) (d : Fin 64),
        S2 K (shXc k) ay (d, 0)
            + ∑ p : Fin 5 × Fin 4, w p k * S2 K (pXc p) ay (d, 0)
          = ∑ t : Fin n, F t k * g t ay * h t (d, 0) := by
  classical
  have hmem : ∀ (ay : Bool × Fin 5) (d : Fin 64),
      (fun p : Fin 5 × Fin 4 => S2 K (pXc p) ay (d, 0))
        ∈ Submodule.span K (Set.range (fun t : Fin n => Qr K (f t))) := by
    intro ay d
    have hrow : (fun p : Fin 5 × Fin 4 => S2 K (pXc p) ay (d, 0))
        = ∑ t : Fin n, (g t ay * h t (d, 0)) • Qr K (f t) := by
      funext p
      rw [hcp (pXc p) ay (d, 0)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Qr_apply]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hrow]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hsingle : ∀ p₀ : Fin 5 × Fin 4,
      (Pi.single p₀ (1 : K) : (Fin 5 × Fin 4) → K)
        ∈ Submodule.span K (Set.range (fun t : Fin n => Qr K (f t))) := by
    intro p₀
    have hd := Submodule.sub_mem _ (hmem (posTab p₀).1 (posTab p₀).2)
      (hmem (negTab p₀).1 (negTab p₀).2)
    rwa [single_eq_diff p₀] at hd
  have hQ_span : (⊤ : Submodule K ((Fin 5 × Fin 4) → K)) ≤
      Submodule.span K (Set.range (fun t : Fin n => Qr K (f t))) := by
    intro v _
    have hv : v = ∑ p : Fin 5 × Fin 4, v p • Pi.single p (1 : K) := by
      funext q; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hsingle p)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range (fun t : Fin n => Qr K (f t)))
  have hs_top : Submodule.span K s = ⊤ :=
    top_unique (hQ_span.trans (le_of_eq hs_span.symm))
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let sFin : Finset ((Fin 5 × Fin 4) → K) := hs_fin.toFinset
  have hsFin_mem : ∀ v, v ∈ sFin ↔ v ∈ s := fun v => Set.Finite.mem_toFinset hs_fin
  have hsFin_li : LinearIndependent K (fun v : sFin => v.1) := by
    let e : sFin ≃ s := Equiv.subtypeEquivRight hsFin_mem
    exact (linearIndependent_equiv e).mpr hs_li
  have hsFin_top : Submodule.span K (Set.range (fun v : sFin => v.1)) = ⊤ := by
    have hr : Set.range (fun v : sFin => v.1) = s := by ext v; simp [hsFin_mem]
    rw [hr, hs_top]
  let bQ : Module.Basis sFin K ((Fin 5 × Fin 4) → K) :=
    Module.Basis.mk hsFin_li (le_of_eq hsFin_top.symm)
  have hs_card : sFin.card = 20 := by
    have hfr := Module.finrank_eq_card_basis bQ
    rw [Module.finrank_pi_fintype, Fintype.card_coe] at hfr
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one] at hfr
    omega
  let pick : sFin → Fin n := fun v => Classical.choose (hs_sub ((hsFin_mem v.1).mp v.2))
  have hpick : ∀ v : sFin, Qr K (f (pick v)) = v.1 :=
    fun v => Classical.choose_spec (hs_sub ((hsFin_mem v.1).mp v.2))
  have hpick_inj : Function.Injective pick := by
    intro v1 v2 h12
    apply Subtype.ext
    rw [← hpick v1, ← hpick v2, h12]
  let S : Finset (Fin n) := Finset.univ.image pick
  have hS_card : S.card = 20 := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ,
      Fintype.card_coe, hs_card]
  have hS_li : LinearIndependent K (fun t : S => Qr K (f t.1)) := by
    let eS : sFin ≃ S := Equiv.ofBijective
      (fun v => ⟨pick v, Finset.mem_image_of_mem pick (Finset.mem_univ v)⟩)
      ⟨fun v1 v2 h => hpick_inj (congrArg Subtype.val h),
       fun ⟨t, ht⟩ => by
         rcases Finset.mem_image.mp ht with ⟨v, _, rfl⟩
         exact ⟨v, rfl⟩⟩
    have hcomp : (fun t : S => Qr K (f t.1)) ∘ eS = (fun v : sFin => v.1) :=
      funext fun v => hpick v
    exact (linearIndependent_equiv eS).mp (by rw [hcomp]; exact hsFin_li)
  let fam : Fin 5 ⊕ S → ((Fin 5 × Fin 5) → K) :=
    Sum.elim (fun k => Pi.single (shXc k) (1 : K)) (fun t => f t.1)
  have hQ_sh : ∀ k : Fin 5, Qr K (Pi.single (shXc k) (1 : K)) = 0 := by
    intro k; funext p
    simp [Qr_apply, pXc_ne_shXc p k]
  have hfam_li : LinearIndependent K fam := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hQsum : ∑ t : S, coeff (Sum.inr t) • Qr K (f t.1) = 0 := by
      have h0 := congrArg (Qr K) hsum
      rw [map_zero, Fintype.sum_sum_type, map_add, map_sum, map_sum] at h0
      have hleft : ∑ k : Fin 5, Qr K (coeff (Sum.inl k) • fam (Sum.inl k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [fam, map_smul, hQ_sh]
      rw [hleft, zero_add] at h0
      simpa [fam, map_smul] using h0
    have hright_zero : ∀ t : S, coeff (Sum.inr t) = 0 :=
      (Fintype.linearIndependent_iff.mp hS_li) _ hQsum
    have hleft_sum : ∑ k : Fin 5, coeff (Sum.inl k) • (Pi.single (shXc k) (1 : K)) = 0 := by
      rw [Fintype.sum_sum_type] at hsum
      have hr : ∑ t : S, coeff (Sum.inr t) • fam (Sum.inr t) = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [hright_zero t, zero_smul]
      rw [hr, add_zero] at hsum
      exact hsum
    intro idx
    cases idx with
    | inl k =>
      have heval := congrFun hleft_sum (shXc k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Pi.single_apply] at heval
      rw [Finset.sum_eq_single k] at heval
      · simpa using heval
      · intro k' _ hk'
        have hne : ¬ (shXc k = shXc k') := fun hq => hk' (shXc_inj k' k hq.symm)
        simp [hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    | inr t => exact hright_zero t
  have hcard_fam : Fintype.card (Fin 5 ⊕ S) = Module.finrank K ((Fin 5 × Fin 5) → K) := by
    simp [Fintype.card_sum, Fintype.card_coe, hS_card]
  let Bs : Module.Basis (Fin 5 ⊕ S) K ((Fin 5 × Fin 5) → K) :=
    basisOfLinearIndependentOfCardEqFinrank hfam_li hcard_fam
  let PS : ((Fin 5 × Fin 5) → K) →ₗ[K] (Fin 5 → K) :=
    Bs.constr K (Sum.elim (fun k => Pi.single k (1 : K)) (fun _ => 0))
  have hPS_sh : ∀ k : Fin 5, PS (Pi.single (shXc k) (1 : K)) = Pi.single k (1 : K) := by
    intro k
    have hB : Bs (Sum.inl k) = Pi.single (shXc k) (1 : K) := by simp [Bs, fam]
    rw [← hB, Module.Basis.constr_basis]; rfl
  have hPS_S : ∀ t : Fin n, t ∈ S → PS (f t) = 0 := by
    intro t ht
    have hB : Bs (Sum.inr ⟨t, ht⟩) = f t := by simp [Bs, fam]
    rw [← hB, Module.Basis.constr_basis]; rfl
  refine ⟨S, fun t => PS (f t), fun p => PS (Pi.single (pXc p) (1 : K)), hS_card,
    fun t ht => hPS_S t ht, ?_⟩
  intro k ay d
  have hvsum : (fun X : Fin 5 × Fin 5 => S2 K X ay (d, 0))
      = ∑ t : Fin n, (g t ay * h t (d, 0)) • f t := by
    funext X
    rw [hcp X ay (d, 0)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hPS1 : PS (fun X : Fin 5 × Fin 5 => S2 K X ay (d, 0)) k
      = ∑ t : Fin n, PS (f t) k * g t ay * h t (d, 0) := by
    rw [hvsum, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hvdec : (fun X : Fin 5 × Fin 5 => S2 K X ay (d, 0))
      = ∑ q : (Fin 5 × Fin 4) ⊕ Fin 5,
          S2 K (encX q) ay (d, 0) • Pi.single (encX q) (1 : K) := by
    funext Y
    rw [Finset.sum_apply]
    have h1 : ∑ q : (Fin 5 × Fin 4) ⊕ Fin 5,
          (S2 K (encX q) ay (d, 0) • Pi.single (encX q) (1 : K) : (Fin 5 × Fin 5) → K) Y
        = ∑ X : Fin 5 × Fin 5,
          (S2 K X ay (d, 0) • Pi.single X (1 : K) : (Fin 5 × Fin 5) → K) Y :=
      Equiv.sum_comp eqX
        (fun X => (S2 K X ay (d, 0) • Pi.single X (1 : K) : (Fin 5 × Fin 5) → K) Y)
    rw [h1]
    simp [Pi.single_apply]
  have hPS2 : PS (fun X : Fin 5 × Fin 5 => S2 K X ay (d, 0)) k
      = ∑ q : (Fin 5 × Fin 4) ⊕ Fin 5,
          S2 K (encX q) ay (d, 0) * PS (Pi.single (encX q) (1 : K)) k := by
    conv_lhs => rw [hvdec]
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hPS1, hPS2, Fintype.sum_sum_type]
  have hinl : ∀ p : Fin 5 × Fin 4, encX (Sum.inl p) = pXc p := fun _ => rfl
  have hinr : ∀ k' : Fin 5, encX (Sum.inr k') = shXc k' := fun _ => rfl
  simp only [hinl, hinr]
  have hsh : ∑ k' : Fin 5, S2 K (shXc k') ay (d, 0) * PS (Pi.single (shXc k') (1 : K)) k
      = S2 K (shXc k) ay (d, 0) := by
    have hterm : ∀ k' : Fin 5,
        S2 K (shXc k') ay (d, 0) * PS (Pi.single (shXc k') (1 : K)) k
          = S2 K (shXc k') ay (d, 0) * (if k = k' then (1 : K) else 0) := by
      intro k'; rw [hPS_sh k']; simp [Pi.single_apply]
    rw [Finset.sum_congr rfl fun k' _ => hterm k']
    simp
  rw [hsh, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-! ### The residual and its equality case

After the peel, the residual slices are supported on one output-row block at
a time: the depth sets of rows 1 and 2 are disjoint.  The row-1 (H) block of
the slice space is spanned by the `Hm`/`Im` matrices, the row-2 (G) block by
`Gm`/`Jm`.  Flattening gives dimension at least `4 + 5 = 9`; the equality case
forces the H block to be exactly `span (Hm)`, which contains no nonzero
rank-one matrix, contradicting a 9-term residual decomposition.  Hence the
residual needs 10 terms and the strip needs `20 + 10 = 30`. -/

private def r1 (x : Fin 5) : Fin 64 := rhoOff (x + 3 * 1) x

private def r2 (x : Fin 5) : Fin 64 := rhoOff (x + 3 * 2) x

private lemma tab_shared_false :
    ∀ k j d, lamBool (shXc k).1 (shXc k).2 1 j d = decide (d = r1 k) := by decide

private lemma tab_shared_true :
    ∀ k j d, lamBool (shXc k).1 (shXc k).2 2 j d = decide (d = r2 k + 1) := by decide

private lemma tab_priv_false :
    ∀ p j d, privB p (false, j) d
      = decide ((p.2 = 0 ∧ d = r1 p.1 ∧ j = p.1) ∨ (p.2 = 1 ∧ d = r1 p.1 + 1)) := by
  decide

private lemma tab_priv_true :
    ∀ p j d, privB p (true, j) d
      = decide ((p.2 = 2 ∧ d = r2 p.1 ∧ j = p.1) ∨ (p.2 = 3 ∧ d = r2 p.1)) := by
  decide

private lemma r1_inj : ∀ x x', r1 x = r1 x' → x = x' := by decide
private lemma r1_ne_r1_succ : ∀ x x', r1 x ≠ r1 x' + 1 := by decide
private lemma r1_succ_ne_r1 : ∀ x x', r1 x + 1 ≠ r1 x' := by decide
private lemma r1_succ_inj : ∀ x x', r1 x + 1 = r1 x' + 1 → x = x' := by decide
private lemma r2_inj : ∀ x x', r2 x = r2 x' → x = x' := by decide
private lemma r2_ne_r2_succ : ∀ x x', r2 x ≠ r2 x' + 1 := by decide
private lemma r2_succ_ne_r2 : ∀ x x', r2 x + 1 ≠ r2 x' := by decide
private lemma r2_succ_inj : ∀ x x', r2 x + 1 = r2 x' + 1 → x = x' := by decide
private lemma r1_ne_r2 : ∀ x x', r1 x ≠ r2 x' := by decide
private lemma r1_ne_r2_succ : ∀ x x', r1 x ≠ r2 x' + 1 := by decide
private lemma r1_succ_ne_r2 : ∀ x x', r1 x + 1 ≠ r2 x' := by decide
private lemma r1_succ_ne_r2_succ : ∀ x x', r1 x + 1 ≠ r2 x' + 1 := by decide

/-- H-block slice at depth `r1 x`: `e_x 1ᵀ + wA_x e_xᵀ`. -/
private def Hm {K : Type*} [Field K] (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    Fin 5 → Fin 5 → K :=
  fun k j => (if k = x then 1 else 0) + w (x, 0) k * (if j = x then 1 else 0)

/-- H-block slice at depth `r1 x + 1`: `wC_x 1ᵀ`. -/
private def Im {K : Type*} [Field K] (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    Fin 5 → Fin 5 → K :=
  fun k _ => w (x, 1) k

/-- G-block slice at depth `r2 x + 1`: `e_x 1ᵀ`, unperturbed. -/
private def Gm {K : Type*} [Field K] (x : Fin 5) : Fin 5 → Fin 5 → K :=
  fun k _ => if k = x then 1 else 0

/-- G-block slice at depth `r2 x`: `wA'_x e_xᵀ + wB'_x 1ᵀ`. -/
private def Jm {K : Type*} [Field K] (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    Fin 5 → Fin 5 → K :=
  fun k j => w (x, 2) k * (if j = x then 1 else 0) + w (x, 3) k

/-- The residual slice at depth `d` after the peel. -/
private def residSlice {K : Type*} [Field K] (w : (Fin 5 × Fin 4) → Fin 5 → K)
    (d : Fin 64) : Fin 5 → (Bool × Fin 5) → K :=
  fun k ay => S2 K (shXc k) ay (d, 0)
    + ∑ p : Fin 5 × Fin 4, w p k * S2 K (pXc p) ay (d, 0)

private def LH {K : Type*} [Field K] (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    Submodule K (Fin 5 → Fin 5 → K) :=
  Submodule.span K (Set.range (Hm w) ∪ Set.range (Im w))

private def LG {K : Type*} [Field K] (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    Submodule K (Fin 5 → Fin 5 → K) :=
  Submodule.span K (Set.range Gm ∪ Set.range (Jm w))

private def Lspan {K : Type*} [Field K] (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    Submodule K (Fin 5 → (Bool × Fin 5) → K) :=
  Submodule.span K (Set.range (residSlice w))

private def projH {K : Type*} [Field K] :
    (Fin 5 → (Bool × Fin 5) → K) →ₗ[K] (Fin 5 → Fin 5 → K) where
  toFun M k j := M k (false, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projG {K : Type*} [Field K] :
    (Fin 5 → (Bool × Fin 5) → K) →ₗ[K] (Fin 5 → Fin 5 → K) where
  toFun M k j := M k (true, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def embH {K : Type*} [Field K] :
    (Fin 5 → Fin 5 → K) →ₗ[K] (Fin 5 → (Bool × Fin 5) → K) where
  toFun M k ay := cond ay.1 0 (M k ay.2)
  map_add' _ _ := by
    funext k ⟨s, j⟩; cases s <;> simp
  map_smul' _ _ := by
    funext k ⟨s, j⟩; cases s <;> simp

private def embG {K : Type*} [Field K] :
    (Fin 5 → Fin 5 → K) →ₗ[K] (Fin 5 → (Bool × Fin 5) → K) where
  toFun M k ay := cond ay.1 (M k ay.2) 0
  map_add' _ _ := by
    funext k ⟨s, j⟩; cases s <;> simp
  map_smul' _ _ := by
    funext k ⟨s, j⟩; cases s <;> simp

private lemma projH_embH {K : Type*} [Field K] (M : Fin 5 → Fin 5 → K) :
    projH (embH M) = M := rfl

private lemma projG_embG {K : Type*} [Field K] (M : Fin 5 → Fin 5 → K) :
    projG (embG M) = M := rfl

private lemma projH_embG {K : Type*} [Field K] (M : Fin 5 → Fin 5 → K) :
    projH (embG M) = 0 := rfl

private lemma projG_embH {K : Type*} [Field K] (M : Fin 5 → Fin 5 → K) :
    projG (embH M) = 0 := rfl

private lemma projH_residSlice {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (d : Fin 64) :
    projH (residSlice w d)
      = ∑ x : Fin 5, ((if d = r1 x then Hm w x else 0)
          + (if d = r1 x + 1 then Im w x else 0)) := by
  classical
  funext k j
  show residSlice w d k (false, j) = _
  rw [Finset.sum_apply, Finset.sum_apply]
  have hshared : S2 K (shXc k) (false, j) (d, 0)
      = if d = r1 k then (1 : K) else 0 := by
    rw [S2_at]
    show cond (lamBool (shXc k).1 (shXc k).2 (row2 false) j d) (1 : K) 0 = _
    rw [show row2 false = 1 from rfl, tab_shared_false]
    simp
  have hpriv : ∀ p : Fin 5 × Fin 4,
      w p k * S2 K (pXc p) (false, j) (d, 0)
        = w p k * (if (p.2 = 0 ∧ d = r1 p.1 ∧ j = p.1)
            ∨ (p.2 = 1 ∧ d = r1 p.1 + 1) then (1 : K) else 0) := by
    intro p
    rw [S2_priv, tab_priv_false]
    simp
  show S2 K (shXc k) (false, j) (d, 0)
      + ∑ p : Fin 5 × Fin 4, w p k * S2 K (pXc p) (false, j) (d, 0) = _
  rw [hshared, Finset.sum_congr rfl (fun p _ => hpriv p), Fintype.sum_prod_type]
  have hcol : ∀ x : Fin 5,
      (∑ t : Fin 4, w (x, t) k * (if ((x, t).2 = 0 ∧ d = r1 (x, t).1 ∧ j = (x, t).1)
            ∨ ((x, t).2 = 1 ∧ d = r1 (x, t).1 + 1) then (1 : K) else 0))
        = (if d = r1 x then w (x, 0) k * (if j = x then (1 : K) else 0) else 0)
          + (if d = r1 x + 1 then w (x, 1) k else 0) := by
    intro x
    rw [Fin.sum_univ_four]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun x _ => hcol x)]
  have hterm : ∀ x : Fin 5,
      ((if d = r1 x then Hm w x else 0) + (if d = r1 x + 1 then Im w x else 0)) k j
        = (if d = r1 x then (if k = x then (1 : K) else 0) else 0)
          + ((if d = r1 x then w (x, 0) k * (if j = x then (1 : K) else 0) else 0)
            + (if d = r1 x + 1 then w (x, 1) k else 0)) := by
    intro x
    split_ifs <;> simp_all [Hm, Im]
  have hshared_sum : (if d = r1 k then (1 : K) else 0)
      = ∑ x : Fin 5, (if d = r1 x then (if k = x then (1 : K) else 0) else 0) := by
    by_cases hd : d = r1 k
    · rw [ite_eq_left hd, Finset.sum_eq_single k]
      · rw [ite_eq_left hd, ite_eq_left rfl]
      · intro x _ hx
        split_ifs with h1 h2
        · exact absurd h2.symm hx
        · rfl
        · rfl
      · intro hc; exact absurd (Finset.mem_univ k) hc
    · rw [ite_eq_right hd]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with h1 h2
      · exact absurd (h1.trans (by rw [h2])) hd
      · rfl
      · rfl
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  conv_rhs => rw [Finset.sum_add_distrib, ← hshared_sum]

private lemma projG_residSlice {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (d : Fin 64) :
    projG (residSlice w d)
      = ∑ x : Fin 5, ((if d = r2 x + 1 then Gm x else 0)
          + (if d = r2 x then Jm w x else 0)) := by
  classical
  funext k j
  show residSlice w d k (true, j) = _
  rw [Finset.sum_apply, Finset.sum_apply]
  have hshared : S2 K (shXc k) (true, j) (d, 0)
      = if d = r2 k + 1 then (1 : K) else 0 := by
    rw [S2_at]
    show cond (lamBool (shXc k).1 (shXc k).2 (row2 true) j d) (1 : K) 0 = _
    rw [show row2 true = 2 from rfl, tab_shared_true]
    simp
  have hpriv : ∀ p : Fin 5 × Fin 4,
      w p k * S2 K (pXc p) (true, j) (d, 0)
        = w p k * (if (p.2 = 2 ∧ d = r2 p.1 ∧ j = p.1)
            ∨ (p.2 = 3 ∧ d = r2 p.1) then (1 : K) else 0) := by
    intro p
    rw [S2_priv, tab_priv_true]
    simp
  show S2 K (shXc k) (true, j) (d, 0)
      + ∑ p : Fin 5 × Fin 4, w p k * S2 K (pXc p) (true, j) (d, 0) = _
  rw [hshared, Finset.sum_congr rfl (fun p _ => hpriv p), Fintype.sum_prod_type]
  have hcol : ∀ x : Fin 5,
      (∑ t : Fin 4, w (x, t) k * (if ((x, t).2 = 2 ∧ d = r2 (x, t).1 ∧ j = (x, t).1)
            ∨ ((x, t).2 = 3 ∧ d = r2 (x, t).1) then (1 : K) else 0))
        = (if d = r2 x then w (x, 2) k * (if j = x then (1 : K) else 0)
            + w (x, 3) k else 0) := by
    intro x
    rw [Fin.sum_univ_four]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun x _ => hcol x)]
  have hterm : ∀ x : Fin 5,
      ((if d = r2 x + 1 then Gm (K := K) x else 0) + (if d = r2 x then Jm w x else 0)) k j
        = (if d = r2 x + 1 then (if k = x then (1 : K) else 0) else 0)
          + (if d = r2 x then w (x, 2) k * (if j = x then (1 : K) else 0)
            + w (x, 3) k else 0) := by
    intro x
    split_ifs <;> simp_all [Gm, Jm]
  have hshared_sum : (if d = r2 k + 1 then (1 : K) else 0)
      = ∑ x : Fin 5,
          (if d = r2 x + 1 then (if k = x then (1 : K) else 0) else 0) := by
    by_cases hd : d = r2 k + 1
    · rw [ite_eq_left hd, Finset.sum_eq_single k]
      · rw [ite_eq_left hd, ite_eq_left rfl]
      · intro x _ hx
        split_ifs with h1 h2
        · exact absurd h2.symm hx
        · rfl
        · rfl
      · intro hc; exact absurd (Finset.mem_univ k) hc
    · rw [ite_eq_right hd]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with h1 h2
      · exact absurd (h1.trans (by rw [h2])) hd
      · rfl
      · rfl
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib,
    ← hshared_sum]

private lemma projH_residSlice_r1 {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    projH (residSlice w (r1 x)) = Hm w x := by
  classical
  rw [projH_residSlice, Finset.sum_eq_single x]
  · rw [ite_eq_left rfl, ite_eq_right (r1_ne_r1_succ x x), add_zero]
  · intro y _ hy
    rw [ite_eq_right (fun h => hy (r1_inj x y h).symm),
      ite_eq_right (fun h => absurd h (r1_ne_r1_succ x y)), add_zero]
  · intro hc; exact absurd (Finset.mem_univ x) hc

private lemma projH_residSlice_r1_succ {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    projH (residSlice w (r1 x + 1)) = Im w x := by
  classical
  rw [projH_residSlice, Finset.sum_eq_single x]
  · rw [ite_eq_right (r1_succ_ne_r1 x x), ite_eq_left rfl, zero_add]
  · intro y _ hy
    rw [ite_eq_right (fun h => absurd h (r1_succ_ne_r1 x y)),
      ite_eq_right (fun h => hy (r1_succ_inj x y h).symm), add_zero]
  · intro hc; exact absurd (Finset.mem_univ x) hc

private lemma projG_residSlice_r2_succ {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    projG (residSlice w (r2 x + 1)) = Gm x := by
  classical
  rw [projG_residSlice, Finset.sum_eq_single x]
  · rw [ite_eq_left rfl, ite_eq_right (r2_succ_ne_r2 x x), add_zero]
  · intro y _ hy
    rw [ite_eq_right (fun h => hy (r2_succ_inj x y h).symm),
      ite_eq_right (fun h => absurd h (r2_succ_ne_r2 x y)), add_zero]
  · intro hc; exact absurd (Finset.mem_univ x) hc

private lemma projG_residSlice_r2 {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    projG (residSlice w (r2 x)) = Jm w x := by
  classical
  rw [projG_residSlice, Finset.sum_eq_single x]
  · rw [ite_eq_right (r2_ne_r2_succ x x), ite_eq_left rfl, zero_add]
  · intro y _ hy
    rw [ite_eq_right (fun h => absurd h (r2_ne_r2_succ x y)),
      ite_eq_right (fun h => hy (r2_inj x y h).symm), add_zero]
  · intro hc; exact absurd (Finset.mem_univ x) hc

private lemma projG_residSlice_r1 {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    projG (residSlice w (r1 x)) = 0 := by
  classical
  rw [projG_residSlice]
  apply Finset.sum_eq_zero
  intro y _
  rw [ite_eq_right (r1_ne_r2_succ x y), ite_eq_right (r1_ne_r2 x y), add_zero]

private lemma projG_residSlice_r1_succ {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    projG (residSlice w (r1 x + 1)) = 0 := by
  classical
  rw [projG_residSlice]
  apply Finset.sum_eq_zero
  intro y _
  rw [ite_eq_right (r1_succ_ne_r2_succ x y), ite_eq_right (r1_succ_ne_r2 x y), add_zero]

private lemma projH_residSlice_r2 {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    projH (residSlice w (r2 x)) = 0 := by
  classical
  rw [projH_residSlice]
  apply Finset.sum_eq_zero
  intro y _
  rw [ite_eq_right (fun h => r1_ne_r2 y x h.symm),
    ite_eq_right (fun h => r1_succ_ne_r2 y x h.symm), add_zero]

private lemma projH_residSlice_r2_succ {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    projH (residSlice w (r2 x + 1)) = 0 := by
  classical
  rw [projH_residSlice]
  apply Finset.sum_eq_zero
  intro y _
  rw [ite_eq_right (fun h => r1_ne_r2_succ y x h.symm),
    ite_eq_right (fun h => r1_succ_ne_r2_succ y x h.symm), add_zero]

private lemma residSlice_eq_emb {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (d : Fin 64) :
    residSlice w d
      = embH (projH (residSlice w d)) + embG (projG (residSlice w d)) := by
  funext k ⟨s, j⟩
  cases s <;> simp [embH, embG, projH, projG]

private lemma embH_Hm_mem {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    embH (Hm w x) ∈ Lspan w := by
  have h : residSlice w (r1 x) = embH (Hm w x) := by
    rw [residSlice_eq_emb, projH_residSlice_r1, projG_residSlice_r1,
      map_zero, add_zero]
  rw [← h]
  exact Submodule.subset_span ⟨r1 x, rfl⟩

private lemma embH_Im_mem {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    embH (Im w x) ∈ Lspan w := by
  have h : residSlice w (r1 x + 1) = embH (Im w x) := by
    rw [residSlice_eq_emb, projH_residSlice_r1_succ, projG_residSlice_r1_succ,
      map_zero, add_zero]
  rw [← h]
  exact Submodule.subset_span ⟨r1 x + 1, rfl⟩

private lemma embG_Gm_mem {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    embG (Gm x) ∈ Lspan w := by
  have h : residSlice w (r2 x + 1) = embG (Gm x) := by
    rw [residSlice_eq_emb, projH_residSlice_r2_succ, projG_residSlice_r2_succ,
      map_zero, zero_add]
  rw [← h]
  exact Submodule.subset_span ⟨r2 x + 1, rfl⟩

private lemma embG_Jm_mem {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (x : Fin 5) :
    embG (Jm w x) ∈ Lspan w := by
  have h : residSlice w (r2 x) = embG (Jm w x) := by
    rw [residSlice_eq_emb, projH_residSlice_r2, projG_residSlice_r2,
      map_zero, zero_add]
  rw [← h]
  exact Submodule.subset_span ⟨r2 x, rfl⟩

private lemma embH_LH_le {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    Submodule.map embH (LH w) ≤ Lspan w := by
  rw [LH, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨M, hM, rfl⟩
  rcases hM with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact embH_Hm_mem w x
  · exact embH_Im_mem w x

private lemma embG_LG_le {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    Submodule.map embG (LG w) ≤ Lspan w := by
  rw [LG, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨M, hM, rfl⟩
  rcases hM with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact embG_Gm_mem w x
  · exact embG_Jm_mem w x

private lemma projH_residSlice_mem {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (d : Fin 64) :
    projH (residSlice w d) ∈ LH w := by
  classical
  rw [projH_residSlice]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.add_mem
  · split_ifs
    · exact Submodule.subset_span (Or.inl ⟨x, rfl⟩)
    · exact Submodule.zero_mem _
  · split_ifs
    · exact Submodule.subset_span (Or.inr ⟨x, rfl⟩)
    · exact Submodule.zero_mem _

private lemma projH_Lspan_le {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    Submodule.map projH (Lspan w) ≤ LH w := by
  rw [Lspan, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨M, ⟨d, rfl⟩, rfl⟩
  exact projH_residSlice_mem w d

/-! ### Dimension counts -/

/-- Finite linear combinations of a family, as a linear map. -/
private def comb {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] (v : ι → V) : (ι → K) →ₗ[K] V where
  toFun α := ∑ i, α i • v i
  map_add' α β := by
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' c α := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.smul_apply, smul_smul]

private lemma range_comb {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (v : ι → V) :
    LinearMap.range (comb v) = Submodule.span K (Set.range v) := by
  apply le_antisymm
  · rintro _ ⟨α, rfl⟩
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨(Pi.single i (1 : K) : ι → K), ?_⟩
    show (∑ j, (Pi.single i (1 : K) : ι → K) j • v j) = v i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hc; exact absurd (Finset.mem_univ i) hc

private lemma finrank_span_le_card {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] [DecidableEq ι] (v : ι → V) :
    Module.finrank K (Submodule.span K (Set.range v)) ≤ Fintype.card ι := by
  rw [← range_comb]
  calc Module.finrank K (LinearMap.range (comb v))
      ≤ Module.finrank K (ι → K) := LinearMap.finrank_range_le _
    _ = Fintype.card ι := Module.finrank_pi K

private lemma finrank_mono_sub {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {p q : Submodule K V} (h : p ≤ q) :
    Module.finrank K p ≤ Module.finrank K q :=
  LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (fun _a _b hab => Subtype.ext (congrArg (fun y : q => (y : V)) hab))

private lemma comb_Hm_apply {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) (α : Fin 5 → K) (k j : Fin 5) :
    comb (K := K) (Hm w) α k j = α k + α j * w (j, 0) k := by
  classical
  show (∑ x : Fin 5, (α x : K) • Hm (K := K) w x) k j = _
  rw [Finset.sum_apply, Finset.sum_apply]
  have hterm : ∀ x : Fin 5, ((α x : K) • Hm (K := K) w x) k j
      = (if k = x then α k else 0)
        + (if j = x then α j * w (j, 0) k else 0) := by
    intro x
    show α x * ((if k = x then (1 : K) else 0)
      + w (x, 0) k * (if j = x then (1 : K) else 0)) = _
    split_ifs with h1 h2 h2
    · subst h1; subst h2; ring
    · subst h1; ring
    · subst h2; ring
    · ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
    · intro x _ hx; rw [ite_eq_right (fun h => hx h.symm)]
    · intro hc; exact absurd (Finset.mem_univ k) hc
  · rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro x _ hx; rw [ite_eq_right (fun h => hx h.symm)]
    · intro hc; exact absurd (Finset.mem_univ j) hc

private lemma finrank_span_Hm_ge {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    4 ≤ Module.finrank K (Submodule.span K (Set.range (Hm w))) := by
  classical
  have hker_le : Module.finrank K (LinearMap.ker (comb (K := K) (Hm w))) ≤ 1 := by
    by_cases hbot : LinearMap.ker (comb (K := K) (Hm w)) = ⊥
    · rw [hbot]; simp
    · obtain ⟨α, hαmem, hαne⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hentry : ∀ k j : Fin 5, α k + α j * w (j, 0) k = 0 := by
        intro k j
        have h0 : comb (K := K) (Hm w) α = 0 := hαmem
        have := congrFun (congrFun h0 k) j
        rw [comb_Hm_apply] at this
        simpa using this
      have hα0 : α 0 ≠ 0 := by
        intro h0
        apply hαne
        funext k
        have := hentry k 0
        rw [h0] at this
        simpa using this
      have hle : LinearMap.ker (comb (K := K) (Hm w))
          ≤ Submodule.span K {α} := by
        intro β hβmem
        have hβentry : ∀ k j : Fin 5, β k + β j * w (j, 0) k = 0 := by
          intro k j
          have h0 : comb (K := K) (Hm w) β = 0 := hβmem
          have := congrFun (congrFun h0 k) j
          rw [comb_Hm_apply] at this
          simpa using this
        have hγ : β - (β 0 / α 0) • α = 0 := by
          have hγmem : β - (β 0 / α 0) • α ∈ LinearMap.ker (comb (K := K) (Hm w)) :=
            Submodule.sub_mem _ hβmem (Submodule.smul_mem _ _ hαmem)
          have hγentry : ∀ k j : Fin 5,
              (β - (β 0 / α 0) • α) k
                + (β - (β 0 / α 0) • α) j * w (j, 0) k = 0 := by
            intro k j
            have h0 : comb (K := K) (Hm w) (β - (β 0 / α 0) • α) = 0 := hγmem
            have := congrFun (congrFun h0 k) j
            rw [comb_Hm_apply] at this
            simpa using this
          funext k
          have hγ0 : (β - (β 0 / α 0) • α) 0 = 0 := by
            show β 0 - (β 0 / α 0) * α 0 = 0
            rw [div_mul_cancel₀ _ hα0, sub_self]
          have := hγentry k 0
          rw [hγ0] at this
          simpa using this
        have hβeq : β = (β 0 / α 0) • α := sub_eq_zero.mp hγ
        rw [hβeq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      calc Module.finrank K (LinearMap.ker (comb (K := K) (Hm w)))
          ≤ Module.finrank K (Submodule.span K {α}) :=
            finrank_mono_sub hle
        _ = 1 := finrank_span_singleton hαne
  have hnull := LinearMap.finrank_range_add_finrank_ker (comb (K := K) (Hm w))
  rw [range_comb (K := K) (v := Hm w)] at hnull
  have hdom : Module.finrank K (Fin 5 → K) = 5 := by simp
  omega

private lemma finrank_span_Gm {K : Type*} [Field K] :
    Module.finrank K (Submodule.span K (Set.range (Gm (K := K)))) = 5 := by
  classical
  have hli : LinearIndependent K (Gm (K := K)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα k
    have h0 := congrFun (congrFun hα k) 0
    rw [Finset.sum_apply, Finset.sum_apply] at h0
    have hterm : ∀ x : Fin 5, (α x • Gm x) k 0
        = if k = x then α k else 0 := by
      intro x
      show α x * (if k = x then (1 : K) else 0) = _
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_eq_single k] at h0
    · rwa [ite_eq_left rfl] at h0
    · intro x _ hx; rw [ite_eq_right (fun h => hx h.symm)]
    · intro hc; exact absurd (Finset.mem_univ k) hc
  rw [finrank_span_eq_card hli]
  simp

private lemma finrank_LH_ge {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    4 ≤ Module.finrank K (LH w) := by
  refine le_trans (finrank_span_Hm_ge w) ?_
  apply finrank_mono_sub
  apply Submodule.span_mono
  exact Set.subset_union_left

private lemma finrank_LG_ge {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    5 ≤ Module.finrank K (LG w) := by
  calc (5 : ℕ) = Module.finrank K (Submodule.span K (Set.range (Gm (K := K)))) :=
        (finrank_span_Gm (K := K)).symm
    _ ≤ Module.finrank K (LG w) := by
        apply finrank_mono_sub
        apply Submodule.span_mono
        exact Set.subset_union_left

private def embPair {K : Type*} [Field K] (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    (LH w × LG w) →ₗ[K] (Fin 5 → (Bool × Fin 5) → K) where
  toFun p := embH p.1.1 + embG p.2.1
  map_add' p q := by
    show embH ((p.1 + q.1 : LH w) : Fin 5 → Fin 5 → K)
        + embG ((p.2 + q.2 : LG w) : Fin 5 → Fin 5 → K)
      = (embH p.1.1 + embG p.2.1) + (embH q.1.1 + embG q.2.1)
    simp only [Submodule.coe_add, map_add]
    abel
  map_smul' c p := by
    show embH ((c • p.1 : LH w) : Fin 5 → Fin 5 → K)
        + embG ((c • p.2 : LG w) : Fin 5 → Fin 5 → K)
      = c • (embH p.1.1 + embG p.2.1)
    simp only [Submodule.coe_smul, map_smul, smul_add]

private lemma embPair_injective {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    Function.Injective (embPair w) := by
  intro p q h
  have hH := congrArg projH h
  have hG := congrArg projG h
  simp only [embPair, LinearMap.coe_mk, AddHom.coe_mk, map_add,
    projH_embH, projH_embG, projG_embH, projG_embG, add_zero, zero_add] at hH hG
  apply Prod.ext
  · exact Subtype.ext hH
  · exact Subtype.ext hG

private lemma finrank_Lspan_ge {K : Type*} [Field K]
    (w : (Fin 5 × Fin 4) → Fin 5 → K) :
    9 ≤ Module.finrank K (Lspan w) := by
  have hrange_le : LinearMap.range (embPair w) ≤ Lspan w := by
    rintro _ ⟨p, rfl⟩
    show embH p.1.1 + embG p.2.1 ∈ Lspan w
    apply Submodule.add_mem
    · exact embH_LH_le w (Submodule.mem_map_of_mem p.1.2)
    · exact embG_LG_le w (Submodule.mem_map_of_mem p.2.2)
  have h1 : Module.finrank K (LH w) + Module.finrank K (LG w)
      ≤ Module.finrank K (Lspan w) := by
    calc Module.finrank K (LH w) + Module.finrank K (LG w)
        = Module.finrank K (LH w × LG w) := (Module.finrank_prod).symm
      _ = Module.finrank K (LinearMap.range (embPair w)) :=
          (LinearMap.finrank_range_of_inj (embPair_injective w)).symm
      _ ≤ Module.finrank K (Lspan w) :=
          finrank_mono_sub hrange_le
  have h2 := finrank_LH_ge w
  have h3 := finrank_LG_ge w
  omega

/-! ### Lower bound over a field: the equality case -/

private lemma lower30_field {K : Type*} [Field K] (n : ℕ)
    (f : Fin n → (Fin 5 × Fin 5) → K) (g : Fin n → (Bool × Fin 5) → K)
    (h : Fin n → (Fin 64 × Fin 64) → K)
    (hcp : ∀ X ay Z, S2 K X ay Z = ∑ t : Fin n, f t X * g t ay * h t Z) :
    30 ≤ n := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨S, F, w, hScard, hF0, hres⟩ := peel30 n f g h hcp
  have hn20 : 20 ≤ n := by
    calc 20 = S.card := hScard.symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hScard' : Sᶜ.card = n - 20 := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  -- The residual slices lie in the span of the surviving rank-one terms.
  have hslice_eq : ∀ d : Fin 64,
      residSlice w d
        = ∑ t : {x // x ∈ Sᶜ}, h t.1 (d, 0)
            • (fun k ay => F t.1 k * g t.1 ay) := by
    intro d
    funext k ay
    show S2 K (shXc k) ay (d, 0)
        + ∑ p : Fin 5 × Fin 4, w p k * S2 K (pXc p) ay (d, 0) = _
    rw [hres k ay d, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_coe_sort Sᶜ (fun t => h t (d, 0) * (F t k * g t ay))]
    trans ∑ t : Fin n, h t (d, 0) * (F t k * g t ay)
    · apply Finset.sum_congr rfl
      intro t _
      ring
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    have htS : t ∈ S := by simpa using ht
    rw [hF0 t htS]
    simp
  set Tspan : Submodule K (Fin 5 → (Bool × Fin 5) → K) :=
    Submodule.span K (Set.range (fun t : {x // x ∈ Sᶜ} => fun k ay => F t.1 k * g t.1 ay))
    with hTspan
  have hL_le_T : Lspan w ≤ Tspan := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d, rfl⟩
    rw [hslice_eq d]
    apply Submodule.sum_mem
    intro t _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hfinL : 9 ≤ Module.finrank K (Lspan w) := finrank_Lspan_ge w
  have hfinT : Module.finrank K Tspan ≤ Sᶜ.card := by
    rw [hTspan]
    calc Module.finrank K (Submodule.span K
          (Set.range (fun t : {x // x ∈ Sᶜ} => fun k ay => F t.1 k * g t.1 ay)))
        ≤ Fintype.card {x // x ∈ Sᶜ} := finrank_span_le_card _
      _ = Sᶜ.card := Fintype.card_coe Sᶜ
  have hfinL_le : Module.finrank K (Lspan w) ≤ Module.finrank K Tspan :=
    finrank_mono_sub hL_le_T
  have hs9 : Sᶜ.card ≤ 9 := by omega
  have hfinL9 : Module.finrank K (Lspan w) = 9 := by omega
  have hfinT9 : Module.finrank K Tspan = 9 := by omega
  have hL_eq_T : Lspan w = Tspan :=
    Submodule.eq_of_le_of_finrank_eq hL_le_T (by rw [hfinL9, hfinT9])
  -- Equality in the flattening count forces the H block to be `span (Hm)`.
  have hLH4 : Module.finrank K (LH w) = 4 := by
    have h1 : Module.finrank K (LH w) + Module.finrank K (LG w)
        ≤ Module.finrank K (Lspan w) := by
      calc Module.finrank K (LH w) + Module.finrank K (LG w)
          = Module.finrank K (LH w × LG w) := (Module.finrank_prod).symm
        _ = Module.finrank K (LinearMap.range (embPair w)) :=
            (LinearMap.finrank_range_of_inj (embPair_injective w)).symm
        _ ≤ Module.finrank K (Lspan w) := by
          apply finrank_mono_sub
          rintro _ ⟨p, rfl⟩
          show embH p.1.1 + embG p.2.1 ∈ Lspan w
          apply Submodule.add_mem
          · exact embH_LH_le w (Submodule.mem_map_of_mem p.1.2)
          · exact embG_LG_le w (Submodule.mem_map_of_mem p.2.2)
    have h2 := finrank_LH_ge w
    have h3 := finrank_LG_ge w
    omega
  have hspanH_le : Submodule.span K (Set.range (Hm w)) ≤ LH w := by
    apply Submodule.span_mono
    exact Set.subset_union_left
  have hspanH_eq : Submodule.span K (Set.range (Hm w)) = LH w := by
    apply Submodule.eq_of_le_of_finrank_eq hspanH_le
    have h1 := finrank_span_Hm_ge w
    have h2 : Module.finrank K (Submodule.span K (Set.range (Hm w)))
        ≤ Module.finrank K (LH w) :=
      finrank_mono_sub hspanH_le
    omega
  -- A nonzero dependency `u` of the Hm family, all of whose coordinates
  -- are nonzero, with `w (j,0) k = -u k / u j`.
  have hker_ne : LinearMap.ker (comb (K := K) (Hm w)) ≠ ⊥ := by
    intro hbot
    have hnull := LinearMap.finrank_range_add_finrank_ker (comb (K := K) (Hm w))
    rw [range_comb (K := K) (v := Hm w), hspanH_eq, hLH4, hbot] at hnull
    simp at hnull
  obtain ⟨u, humem, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have huentry : ∀ k j : Fin 5, u k + u j * w (j, 0) k = 0 := by
    intro k j
    have h0 : comb (K := K) (Hm w) u = 0 := humem
    have := congrFun (congrFun h0 k) j
    rw [comb_Hm_apply] at this
    simpa using this
  have hu_ne : ∀ j : Fin 5, u j ≠ 0 := by
    intro j hj
    apply hune
    funext k
    have := huentry k j
    rw [hj] at this
    simpa using this
  have hw_eq : ∀ k j : Fin 5, w (j, 0) k = -u k / u j := by
    intro k j
    rw [eq_div_iff (hu_ne j)]
    have := huentry k j
    linear_combination this
  -- Every surviving term has zero H block: it lies in `span (Hm)`, whose
  -- elements are `u k * (γ k - γ j)`, and a rank-one such matrix is zero.
  have hterm_zero : ∀ t : {x // x ∈ Sᶜ}, ∀ k j : Fin 5,
      F t.1 k * g t.1 (false, j) = 0 := by
    intro t
    have htT : (fun k ay => F t.1 k * g t.1 ay) ∈ Tspan :=
      Submodule.subset_span ⟨t, rfl⟩
    have htL : (fun k ay => F t.1 k * g t.1 ay) ∈ Lspan w := by
      rw [hL_eq_T]; exact htT
    have hproj : projH (fun k ay => F t.1 k * g t.1 ay) ∈ LH w :=
      projH_Lspan_le w (Submodule.mem_map_of_mem htL)
    rw [← hspanH_eq] at hproj
    rw [← range_comb (K := K) (v := Hm w)] at hproj
    obtain ⟨α, hα⟩ := hproj
    have hentry : ∀ k j : Fin 5,
        F t.1 k * g t.1 (false, j)
          = u k * (α k / u k - α j / u j) := by
      intro k j
      have h0 := congrFun (congrFun hα k) j
      rw [comb_Hm_apply] at h0
      have h0' : α k + α j * w (j, 0) k
          = F t.1 k * g t.1 (false, j) := h0
      show F t.1 k * g t.1 (false, j) = _
      rw [← h0', hw_eq k j, mul_sub, mul_div_cancel₀ _ (hu_ne k)]
      ring
    intro k j
    by_cases hγ : ∀ a b : Fin 5, α a / u a = α b / u b
    · rw [hentry k j, hγ k j, sub_self, mul_zero]
    · push Not at hγ
      obtain ⟨a, b, hab⟩ := hγ
      have hkey : u a * u b * (α a / u a - α b / u b) ^ 2 = 0 := by
        have heq : u a * u b * (α a / u a - α b / u b) ^ 2
            = (F t.1 a * g t.1 (false, a)) * (F t.1 b * g t.1 (false, b))
              - (F t.1 a * g t.1 (false, b)) * (F t.1 b * g t.1 (false, a)) := by
          rw [hentry a a, hentry b b, hentry a b, hentry b a]
          ring
        rw [heq]
        ring
      exfalso
      exact (mul_ne_zero (mul_ne_zero (hu_ne a) (hu_ne b))
        (pow_ne_zero 2 (sub_ne_zero.mpr hab))) hkey
  -- But the H slice at depth `r1 0` has entry 1 at `(0, 1)`.
  have hone : residSlice w (r1 0) 0 (false, 1) = 1 := by
    have h0 := congrFun (congrFun (projH_residSlice_r1 w 0) 0) 1
    simpa [projH, Hm] using h0
  have hzero : residSlice w (r1 0) 0 (false, 1) = 0 := by
    rw [hslice_eq (r1 0), Finset.sum_apply, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro t _
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hterm_zero t 0 1, mul_zero]
  rw [hone] at hzero
  exact one_ne_zero hzero

private lemma lower30_ring {R : Type} [CommRing R] [Nontrivial R] (n : ℕ)
    (f : Fin n → (Fin 5 × Fin 5) → R) (g : Fin n → (Bool × Fin 5) → R)
    (h : Fin n → (Fin 64 × Fin 64) → R)
    (hcp : ∀ X ay Z, S2 R X ay Z = ∑ t : Fin n, f t X * g t ay * h t Z) :
    30 ≤ n := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let φ : R →+* R ⧸ m := Ideal.Quotient.mk m
  apply lower30_field (K := R ⧸ m) n (fun t X => φ (f t X))
    (fun t ay => φ (g t ay)) (fun t Z => φ (h t Z))
  intro X ay Z
  have hcond : S2 (R ⧸ m) X ay Z = φ (S2 R X ay Z) := by
    show cond (lamBool X.1 X.2 (row2 ay.1) ay.2 (Z.1 - Z.2)) (1 : R ⧸ m) 0
      = φ (cond (lamBool X.1 X.2 (row2 ay.1) ay.2 (Z.1 - Z.2)) 1 0)
    cases lamBool X.1 X.2 (row2 ay.1) ay.2 (Z.1 - Z.2) <;> simp
  rw [hcond, hcp X ay Z, map_sum]
  exact Finset.sum_congr rfl fun t _ => by simp [map_mul]

private lemma exact30 (R : Type) [CommRing R] [Nontrivial R] (r : ℕ) :
    cpS (S2 R) r ↔ 30 ≤ r := by
  constructor
  · rintro ⟨f, g, h, hcp⟩
    exact lower30_ring r f g h hcp
  · intro hle
    exact cpS_mono hle (upper30 R)

/-- The two-output-row strip of the exact EthLib Keccak-f[1600] lambda wiring
tensor on output rows 1 and 2, and its depth-weighted GKR terminal evaluator,
have coordinate-separable rank exactly 30 over every nontrivial commutative
ring, while each of the two rows separately needs exactly 15 (#4739, reproved
here): coupling these two rows does not save, 30 = 15 + 15, in dichotomy
with rows {3,4} where coupling saves one (#4867, exact 29).
The wiring tensor contracts to the EthLib `lambda` bit in characteristic two
(#4528, #4739), so the object measured is the pinned linear layer itself.
The lower bound 30 holds for every admissible decomposition: the twenty
private X-slices are peeled losslessly, and the residual slice space then
splits over the two row blocks with flattening dimension at least 4 + 5;
in the equality case the row-1 block is spanned by matrices of rank 0 or 2
only, so it contains no nonzero rank-one term block, forcing a tenth
residual term. -/
theorem result (R : Type) [CommRing R] :
    (∀ [CharP R 2] (s : State) (x y : Fin 5) (z : Fin 64),
      cond ((lambda s).bit (bitIndex x y z)) (1 : R) 0 =
        ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 64,
          cond (pi (rho (theta (fun j k l =>
            Nat.beq j.val a.val && Nat.beq k.val b.val &&
              Nat.beq l.val c.val))) x y z) 1 0 *
            cond (s.bit (bitIndex a b c)) 1 0) ∧
    (∀ [Nontrivial R],
      let X := Fin 5 × Fin 5
      let Z := Fin 64 × Fin 64
      let S : Fin 5 → X → Fin 5 → Z → R := fun y0 x ay z =>
        cond (pi (rho (theta (fun a b c =>
          Nat.beq a.val x.2.val && Nat.beq b.val ay.val &&
            Nat.beq c.val z.2.val))) x.1 y0 z.1) 1 0
      let T : X → (Bool × Fin 5) → Z → R := fun x ay z =>
        cond (pi (rho (theta (fun a b c =>
          Nat.beq a.val x.2.val && Nat.beq b.val ay.2.val &&
            Nat.beq c.val z.2.val))) x.1 (cond ay.1 2 1) z.1) 1 0
      let L : X → (Bool × Fin 5) → (Fin 64 × (Fin 64 → R)) → R := fun x ay w =>
        ∑ c : Fin 64, T x ay (w.1, c) * w.2 c
      let cp : ∀ {Y J : Type}, (X → Y → J → R) → ℕ → Prop :=
        fun {Y J} H r => ∃ (f : Fin r → X → R) (g : Fin r → Y → R)
          (h : Fin r → J → R), ∀ x ay z, H x ay z = ∑ t, f t x * g t ay * h t z
      ∀ r : ℕ,
        (cp T r ↔ 30 ≤ r) ∧ (cp L r ↔ 30 ≤ r) ∧
        (cp (S 1) r ↔ 15 ≤ r) ∧ (cp (S 2) r ↔ 15 ≤ r)) := by
  refine ⟨fun s x y z => lambda_kernel_identity s x y z, ?_⟩
  intro _ X Z S T L cp r
  have hS : ∀ y0 : Fin 5, S y0 = Sstrip R y0 := by
    intro y0
    funext x ay z
    exact strip_closed R y0 x ay z
  have hT : T = S2 R := by
    funext x ay z
    exact strip_closed R (row2 ay.1) x ay.2 z
  have hL : L = Kof (S2 R) := by
    funext x ay w
    show (∑ c : Fin 64, T x ay (w.1, c) * w.2 c) = Kof (S2 R) x ay w
    simp only [Kof, hT]
  have h1 : cp T r ↔ cpS (S2 R) r := by rw [hT]; exact Iff.rfl
  have h2 : cp L r ↔ cpS (Kof (S2 R)) r := by rw [hL]; exact Iff.rfl
  have h3 : cp (S 1) r ↔ cpS (Sstrip R 1) r := by rw [hS 1]; exact Iff.rfl
  have h4 : cp (S 2) r ↔ cpS (Sstrip R 2) r := by rw [hS 2]; exact Iff.rfl
  rw [h1, h2, h3, h4, cpS_Kof_iff, exact30, strip_exact R 1 (Or.inl rfl),
    strip_exact R 2 (Or.inr rfl)]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

end Contribution


namespace MeasureAux
open Lean
def renderLevel : Level → String
  | .zero => "0"
  | .succ l => "(succ " ++ renderLevel l ++ ")"
  | .max a b => "(max " ++ renderLevel a ++ " " ++ renderLevel b ++ ")"
  | .imax a b => "(imax " ++ renderLevel a ++ " " ++ renderLevel b ++ ")"
  | .param _ => "u0"
  | .mvar _ => "u0"
def biStr : BinderInfo → String
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"
def render : Expr → String
  | .bvar i => "#" ++ toString i
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort l => "(Sort " ++ renderLevel l ++ ")"
  | .const n ls => n.toString ++ (if ls.isEmpty then "" else ".{" ++ String.intercalate "," (ls.map renderLevel) ++ "}")
  | .app f a => "(app " ++ render f ++ " " ++ render a ++ ")"
  | .lam _ t b bi => "(lambda " ++ render t ++ " " ++ render b ++ " " ++ biStr bi ++ ")"
  | .forallE _ t b bi => "(forall " ++ render t ++ " " ++ render b ++ " " ++ biStr bi ++ ")"
  | .letE _ t v b _ => "(let " ++ render t ++ " " ++ render v ++ " " ++ render b ++ " default)"
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => toString (repr s)
  | .mdata _ e => render e
  | .proj n i e => "(proj " ++ n.toString ++ " " ++ toString i ++ " " ++ render e ++ ")"
def consts : Expr → List Name
  | .const n _ => [n]
  | .app f a => consts f ++ consts a
  | .lam _ t b _ => consts t ++ consts b
  | .forallE _ t b _ => consts t ++ consts b
  | .letE _ t v b _ => consts t ++ consts v ++ consts b
  | .mdata _ e => consts e
  | .proj n _ e => n :: consts e
  | _ => []
end MeasureAux

open Lean Elab Command MeasureAux in
elab "#measure" : command => do
  let env ← getEnv
  let isLocal (n : Name) : Bool := (n.toString.splitOn "Contribution").length > 1
  let some info := env.find? `Contribution.result | throwError "no result"
  let thmStr := "theorem : " ++ render info.type
  let mut total := thmStr.length
  let mut seen : List Name := []
  let mut queue : List Name := (consts info.type).filter isLocal
  let mut report := "MEASURE theorem=" ++ toString thmStr.length ++ "\n"
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if !seen.contains n then
      seen := n :: seen
      match env.find? n with
      | none => report := report ++ "MEASURE missing " ++ n.toString ++ "\n"
      | some ci =>
        let mut s := "\n" ++ n.toString ++ " : " ++ render ci.type
        let mut refs := consts ci.type
        match ci with
        | .defnInfo d => s := s ++ " := " ++ render d.value; refs := refs ++ consts d.value
        | .inductInfo d =>
          for c in d.ctors do queue := c :: queue
          queue := (n ++ `rec) :: queue
        | .recInfo d =>
          for r in d.rules do
            s := s ++ "\nrule " ++ r.ctor.toString ++ " := " ++ render r.rhs
            refs := refs ++ consts r.rhs
        | _ => pure ()
        total := total + s.length
        report := report ++ "MEASURE def " ++ n.toString ++ "=" ++ toString s.length ++ "\n"
        for r in refs do
          if isLocal r && !seen.contains r then queue := r :: queue
  report := report ++ "MEASURE total=" ++ toString total ++ " limit=32768"
  logInfo report

#measure

#print axioms Contribution.result
