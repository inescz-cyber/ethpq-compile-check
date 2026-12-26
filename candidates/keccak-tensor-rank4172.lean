-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import EthLib.Cryptography.Proofs.Models.KeccakBits
import EthLib.Cryptography.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.Linear
import EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Nilpotent.Basic

set_option autoImplicit false

namespace Contribution

open EthLib.Cryptography.Models.KeccakBits (xy zcoord column theta rho pi
  rhoOffset rhoOffset_eq rhoOffset_lt ofLanes theta_ofLanes rho_ofLanes
  pi_ofLanes stateBit_ofLanes stateBit_index)
open EthLib.Cryptography.Hash.Keccak (State bitIndex lambda RHO LANES)

/-! ## The lambda wiring tensor in closed form -/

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
      EthLib.Cryptography.Models.KeccakBits.index x y z := by
    simp [bitIndex, EthLib.Cryptography.Hash.Keccak.laneIndex,
      EthLib.Cryptography.Models.KeccakBits.index]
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

/-- Coordinate grouping `X = (x, ax)`, `Y = (y, ay)`, `Z = (z, az)`. -/
private def Tlam (R : Type*) [CommRing R]
    (X Y : Fin 5 × Fin 5) (Z : Fin 64 × Fin 64) : R :=
  cond (lamBit X.1 X.2 Y.1 Y.2 Z.1 Z.2) 1 0

private lemma Tlam_eq_lamBool {R : Type*} [CommRing R]
    (X Y : Fin 5 × Fin 5) (Z : Fin 64 × Fin 64) :
    Tlam R X Y Z = cond (lamBool X.1 X.2 Y.1 Y.2 (Z.1 - Z.2)) 1 0 := by
  rw [Tlam, lamBit_eq_lamBool]

/-! ## Explicit signed 72-term decomposition (upper bound)

Supports are signed index lists over the encodings `a = x*5+ax`,
`b = y*5+ay`, `d = z-az`.  Two terms are shared between depth slices
(`d ∈ {3,56}` and `d ∈ {36,56}`); the other seventy are slice-local.
No box partition beats 73, so the saving comes exactly from this
shared pair, whose sum drops a third slice. -/

private def fac (s : List (Nat × ℤ)) (i : Nat) : ℤ :=
  (s.map fun p => if p.1 = i then p.2 else 0).sum

private def terms72 :
    List (List (Nat × ℤ) × List (Nat × ℤ) × List (Nat × ℤ)) :=
  [
    ([(22, 1)], [(20, 1), (21, 1), (22, 1), (23, 1), (24, 1)], [(3, 1), (56, -1)]),
    ([(9, -1)], [(15, -1), (16, -1), (17, -1), (18, -1), (19, -1)], [(36, 1), (56, -1)]),
    ([(0, -1), (4, -1)], [(0, -1)], [(0, 1)]),
    ([(4, -1)], [(1, 1), (2, 1), (3, 1), (4, 1)], [(0, -1)]),
    ([(0, -1), (1, -1)], [(10, -1), (11, -1), (12, -1), (13, -1), (14, -1)], [(1, 1)]),
    ([(1, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (11, -1), (12, -1), (13, -1), (14, -1)], [(1, 1)]),
    ([(2, 1)], [(10, 1), (11, 1), (12, 1), (13, 1), (14, 1)], [(2, 1)]),
    ([(20, 1)], [(20, 1), (21, 1), (22, 1), (23, 1), (24, 1)], [(2, 1)]),
    ([(21, -1)], [(24, -1)], [(2, 1)]),
    ([(10, -1), (14, -1)], [(7, 1)], [(3, -1)]),
    ([(14, 1)], [(5, 1), (6, 1), (8, 1), (9, 1)], [(3, 1)]),
    ([(11, 1)], [(5, -1), (6, -1), (7, -1), (8, -1), (9, -1)], [(4, -1)]),
    ([(6, 1)], [(10, -1), (11, -1), (12, -1), (13, -1), (14, -1)], [(6, -1)]),
    ([(7, 1)], [(11, -1)], [(6, -1)]),
    ([(8, 1)], [(10, -1), (11, -1), (12, -1), (13, -1), (14, -1)], [(7, -1)]),
    ([(18, 1)], [(10, 1), (11, 1), (12, 1), (13, 1), (14, 1)], [(8, 1)]),
    ([(19, -1)], [(13, 1)], [(8, -1)]),
    ([(15, 1)], [(10, 1), (11, 1), (12, 1), (13, 1), (14, 1)], [(9, 1)]),
    ([(10, -1)], [(15, -1), (16, -1), (17, -1), (18, -1), (19, -1)], [(10, 1)]),
    ([(11, -1)], [(17, -1)], [(10, 1)]),
    ([(12, 1)], [(15, -1), (16, -1), (17, -1), (18, -1), (19, -1)], [(11, -1)]),
    ([(23, 1)], [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1)], [(14, -1)]),
    ([(24, 1)], [(4, 1)], [(14, 1)]),
    ([(16, 1)], [(15, 1), (16, 1), (17, 1), (18, 1), (19, 1)], [(15, 1)]),
    ([(17, 1)], [(18, 1)], [(15, 1)]),
    ([(20, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], [(15, 1)]),
    ([(18, 1)], [(15, -1), (16, -1), (17, -1), (18, -1), (19, -1)], [(16, -1)]),
    ([(20, -1), (24, -1)], [(14, -1)], [(18, 1)]),
    ([(24, -1)], [(10, 1), (11, 1), (12, 1), (13, 1)], [(18, -1)]),
    ([(21, 1)], [(10, 1), (11, 1), (12, 1), (13, 1), (14, 1)], [(19, 1)]),
    ([(8, 1)], [(5, -1), (6, -1), (7, -1), (8, -1), (9, -1)], [(20, -1)]),
    ([(9, -1)], [(6, -1)], [(20, 1)]),
    ([(5, 1)], [(5, -1), (6, -1), (7, -1), (8, -1), (9, -1)], [(21, -1)]),
    ([(17, -1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], [(21, -1)]),
    ([(18, 1)], [(3, -1)], [(21, -1)]),
    ([(19, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], [(22, 1)]),
    ([(12, 1)], [(10, 1), (11, 1), (12, 1), (13, 1), (14, 1)], [(25, 1)]),
    ([(13, 1)], [(12, -1)], [(25, -1)]),
    ([(14, 1)], [(10, 1), (11, 1), (12, 1), (13, 1), (14, 1)], [(26, 1)]),
    ([(3, 1), (4, 1)], [(15, 1), (16, 1), (17, 1), (18, 1), (19, 1)], [(27, 1)]),
    ([(4, -1)], [(16, -1), (17, -1), (18, -1), (19, -1)], [(27, -1)]),
    ([(0, 1)], [(15, 1), (16, 1), (17, 1), (18, 1), (19, 1)], [(28, 1)]),
    ([(2, 1), (3, 1)], [(5, 1), (6, 1), (7, 1), (8, 1), (9, 1)], [(28, 1)]),
    ([(3, -1)], [(6, 1), (7, 1), (8, 1), (9, 1)], [(28, 1)]),
    ([(4, -1)], [(5, 1), (6, 1), (7, 1), (8, 1), (9, 1)], [(29, -1)]),
    ([(5, -1)], [(16, -1)], [(36, 1)]),
    ([(6, -1)], [(15, -1), (16, -1), (17, -1), (18, -1), (19, -1)], [(37, 1)]),
    ([(13, 1)], [(20, 1), (21, 1), (22, 1), (23, 1), (24, 1)], [(39, 1)]),
    ([(14, -1)], [(22, 1)], [(39, -1)]),
    ([(10, 1)], [(20, 1), (21, 1), (22, 1), (23, 1), (24, 1)], [(40, 1)]),
    ([(15, 1), (19, 1)], [(23, 1)], [(41, 1)]),
    ([(19, -1)], [(20, 1), (21, 1), (22, 1), (24, 1)], [(41, -1)]),
    ([(16, -1)], [(20, -1), (21, -1), (22, -1), (23, -1), (24, -1)], [(42, 1)]),
    ([(11, -1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], [(43, -1)]),
    ([(12, 1)], [(2, 1)], [(43, 1)]),
    ([(5, 1), (13, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], [(44, 1)]),
    ([(6, -1)], [(1, -1)], [(44, 1)]),
    ([(7, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], [(45, 1)]),
    ([(15, 1)], [(5, 1), (6, 1), (7, 1), (8, 1), (9, 1)], [(45, 1)]),
    ([(16, -1)], [(8, -1)], [(45, 1)]),
    ([(17, 1)], [(5, 1), (6, 1), (7, 1), (8, 1), (9, 1)], [(46, 1)]),
    ([(7, 1)], [(20, 1), (21, 1), (22, 1), (23, 1), (24, 1)], [(55, 1)]),
    ([(8, -1)], [(21, -1)], [(55, 1)]),
    ([(9, 1), (22, 1)], [(15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (23, 1), (24, 1)], [(56, 1)]),
    ([(23, 1)], [(19, -1)], [(56, -1)]),
    ([(24, 1)], [(15, 1), (16, 1), (17, 1), (18, 1), (19, 1)], [(57, 1)]),
    ([(21, -1)], [(5, -1), (6, -1), (7, -1), (8, -1), (9, -1)], [(61, 1)]),
    ([(22, -1)], [(9, -1)], [(61, 1)]),
    ([(1, 1), (2, 1)], [(20, 1), (21, 1), (22, 1), (23, 1), (24, 1)], [(62, 1)]),
    ([(2, -1)], [(21, -1), (22, -1), (23, -1), (24, -1)], [(62, -1)]),
    ([(23, -1)], [(5, -1), (6, -1), (7, -1), (8, -1), (9, -1)], [(62, 1)]),
    ([(3, 1)], [(20, -1), (21, -1), (22, -1), (23, -1), (24, -1)], [(63, -1)])]

private def tcodes : List Nat := [
    0, 641, 705, 769, 833, 897, 988, 1052, 1116, 1180, 1244, 1601, 1665, 1729, 1793, 1857,
    2241, 2942, 3006, 3070, 3134, 3198, 3548, 3612, 3676, 3740, 3804, 3842, 3906, 3970, 4034, 4098,
    4542, 5148, 5787, 5851, 5915, 5979, 6043, 6143, 6207, 6271, 6335, 6399, 6400, 6464, 6528, 6592,
    6656, 6749, 6813, 6877, 6941, 7005, 7387, 8044, 8108, 8172, 8236, 8300, 8341, 8405, 8469, 8533,
    8597, 9060, 9708, 10246, 10310, 10374, 10438, 10502, 10597, 10661, 10725, 10789, 10853, 11245, 11309, 11373,
    11437, 11501, 11910, 12535, 12599, 12663, 12727, 12791, 13140, 13204, 13268, 13332, 13396, 13447, 13511, 13575,
    13639, 13703, 14199, 14804, 15396, 15460, 15524, 15588, 15652, 15736, 15800, 15864, 15928, 15992, 16451, 16970,
    17034, 17098, 17162, 17226, 17320, 17384, 17448, 17512, 17576, 17643, 17707, 17771, 17835, 17899, 17924, 17988,
    18052, 18116, 18180, 18698, 19371, 19865, 19929, 19993, 20057, 20121, 20171, 20235, 20299, 20363, 20427, 20844,
    20908, 20972, 21036, 21100, 21593, 22119, 22183, 22247, 22311, 22375, 22723, 22787, 22851, 22915, 22979, 23066,
    23130, 23194, 23258, 23322, 23847, 24365, 24429, 24493, 24557, 24621, 24649, 24713, 24777, 24841, 24905, 25513,
    26157, 26575, 26639, 26703, 26767, 26831, 26922, 26986, 27050, 27114, 27178, 27221, 27285, 27349, 27413, 27477,
    27566, 27630, 27694, 27758, 27822, 28367, 29013, 29448, 29512, 29576, 29640, 29704, 29776, 29840, 29904, 29968,
    30032, 30422, 30486, 30550, 30614, 30678, 31240, 31721, 31785, 31849, 31913, 31977, 32015, 32079, 32143, 32207,
    32271, 32914, 33282, 33346, 33410, 33474, 33538, 33981, 34045, 34109, 34173, 34237, 34259, 34323, 34387, 34451,
    34515, 35138, 35837, 36216, 36280, 36344, 36408, 36472, 36483, 36547, 36611, 36675, 36739, 36814, 36878, 36942,
    37006, 37070, 37182, 37246, 37310, 37374, 37438, 38072, 38670, 39058, 39122, 39186, 39250, 39314, 39417, 39481,
    39545, 39609, 39673]

private def expanded : List (Nat × ℤ) :=
  terms72.flatMap fun t => t.1.flatMap fun p => t.2.1.flatMap fun q =>
    t.2.2.map fun r => ((p.1 * 25 + q.1) * 64 + r.1, p.2 * q.2 * r.2)

private def posCodes : List Nat :=
  (expanded.filter (·.2 = 1)).map Prod.fst

private def negCodes : List Nat :=
  (expanded.filter (·.2 = -1)).map Prod.fst

private lemma sum_flatMap_map {α β : Type*} (l : List α) (f : α → List β)
    (g : β → ℤ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma expand2 (A B : List (Nat × ℤ)) (a b : Nat) :
    fac A a * fac B b =
      ((A.flatMap fun p => B.map fun q => ((p.1, q.1), p.2 * q.2)).map
        fun e => if e.1 = (a, b) then e.2 else 0).sum := by
  induction A with
  | nil => simp [fac]
  | cons p A ih =>
    have head : (if p.1 = a then p.2 else 0) * fac B b =
        ((B.map fun q => ((p.1, q.1), p.2 * q.2)).map
          fun e => if e.1 = (a, b) then e.2 else 0).sum := by
      rw [List.map_map]
      by_cases hp : p.1 = a
      · have : (B.map ((fun e : (Nat × Nat) × ℤ =>
              if e.1 = (a, b) then e.2 else 0) ∘
              fun q => ((p.1, q.1), p.2 * q.2))) =
            B.map fun q => p.2 * (if q.1 = b then q.2 else 0) := by
          apply List.map_congr_left
          intro q _
          by_cases hq : q.1 = b <;> simp [hp, hq, Prod.ext_iff]
        rw [this, List.sum_map_mul_left]
        simp [hp, fac]
      · simp only [hp, if_false, zero_mul]
        symm
        apply List.sum_eq_zero
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨q, _, rfl⟩ := hx
        simp [Prod.ext_iff, hp]
    have hfac : fac (p :: A) a = (if p.1 = a then p.2 else 0) + fac A a := by
      simp [fac]
    rw [hfac, add_mul, head, ih]
    simp [List.flatMap_cons, List.map_append, List.sum_append]

private lemma flatMap_flatMap' {α β γ : Type*} (l : List α)
    (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap fun a => (f a).flatMap g := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

private lemma flatMap_map' {α β γ : Type*} (l : List α)
    (f : α → β) (g : β → List γ) :
    (l.map f).flatMap g = l.flatMap fun a => g (f a) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

private lemma expand3 (A B C : List (Nat × ℤ)) (a b d : Nat)
    (ha : a < 25) (hb : b < 25) (hd : d < 64)
    (hA : ∀ p ∈ A, p.1 < 25) (hB : ∀ p ∈ B, p.1 < 25)
    (hC : ∀ p ∈ C, p.1 < 64) :
    fac A a * fac B b * fac C d =
      ((A.flatMap fun p => B.flatMap fun q => C.map fun r =>
        ((p.1 * 25 + q.1) * 64 + r.1, p.2 * q.2 * r.2)).map
        fun e => if e.1 = (a * 25 + b) * 64 + d then e.2 else 0).sum := by
  have key : ∀ l : List ((Nat × Nat) × ℤ),
      (∀ e ∈ l, e.1.1 < 25 ∧ e.1.2 < 25) →
      ((l.map fun e => if e.1 = (a, b) then e.2 else 0).sum) * fac C d =
        ((l.flatMap fun e => C.map fun r =>
          ((e.1.1 * 25 + e.1.2) * 64 + r.1, e.2 * r.2)).map
          fun e => if e.1 = (a * 25 + b) * 64 + d then e.2 else 0).sum := by
    intro l
    induction l with
    | nil => intro _; simp [fac]
    | cons e l ih =>
      intro hl
      have he := hl e (by simp)
      have hl' : ∀ x ∈ l, x.1.1 < 25 ∧ x.1.2 < 25 :=
        fun x hx => hl x (List.mem_cons_of_mem e hx)
      have head : (if e.1 = (a, b) then e.2 else 0) * fac C d =
          ((C.map fun r => ((e.1.1 * 25 + e.1.2) * 64 + r.1, e.2 * r.2)).map
            fun x => if x.1 = (a * 25 + b) * 64 + d then x.2 else 0).sum := by
        rw [List.map_map]
        by_cases heq : e.1 = (a, b)
        · have h1 : e.1.1 = a := by rw [heq]
          have h2 : e.1.2 = b := by rw [heq]
          have hmap : (C.map ((fun x : Nat × ℤ =>
              if x.1 = (a * 25 + b) * 64 + d then x.2 else 0) ∘
              fun r => ((e.1.1 * 25 + e.1.2) * 64 + r.1, e.2 * r.2))) =
              C.map fun r => e.2 * (if r.1 = d then r.2 else 0) := by
            apply List.map_congr_left
            intro r hr
            have hr64 := hC r hr
            by_cases hr1 : r.1 = d
            · simp [h1, h2, hr1]
            · have hne : ¬ ((e.1.1 * 25 + e.1.2) * 64 + r.1 =
                  (a * 25 + b) * 64 + d) :=
                fun hcode => hr1 (by omega)
              simp [h1, h2, hr1, hne]
          rw [hmap, List.sum_map_mul_left]
          simp [heq, fac]
        · simp only [heq, if_false, zero_mul]
          symm
          apply List.sum_eq_zero
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨r, hr, rfl⟩ := hx
          have hr64 := hC r hr
          have hne : ¬ ((e.1.1 * 25 + e.1.2) * 64 + r.1 =
              (a * 25 + b) * 64 + d) := by
            intro hcode
            apply heq
            have e1 : e.1.1 = a := by omega
            have e2 : e.1.2 = b := by omega
            exact Prod.ext e1 e2
          simp [hne]
      simp only [List.map_cons, List.sum_cons, add_mul, head, ih hl',
        List.flatMap_cons, List.map_append, List.sum_append]
  rw [expand2 A B a b]
  have hl : ∀ e ∈ A.flatMap (fun p => B.map fun q => ((p.1, q.1), p.2 * q.2)),
      e.1.1 < 25 ∧ e.1.2 < 25 := by
    intro e he
    simp only [List.mem_flatMap, List.mem_map] at he
    obtain ⟨p, hp, q, hq, rfl⟩ := he
    exact ⟨hA p hp, hB q hq⟩
  rw [key _ hl]
  apply congrArg List.sum
  apply congrArg (List.map _)
  rw [flatMap_flatMap']
  apply List.flatMap_congr
  intro p _
  rw [flatMap_map']
  apply List.flatMap_congr
  intro q _
  apply List.map_congr_left
  intro r _
  simp [mul_assoc]

private lemma terms_bounds :
    ∀ t ∈ terms72, (∀ p ∈ t.1, p.1 < 25) ∧ (∀ p ∈ t.2.1, p.1 < 25) ∧
      (∀ p ∈ t.2.2, p.1 < 64) := by decide

private lemma terms_sum (a b d : Nat) (ha : a < 25) (hb : b < 25)
    (hd : d < 64) :
    (terms72.map fun t => fac t.1 a * fac t.2.1 b * fac t.2.2 d).sum =
      (expanded.map fun e =>
        if e.1 = (a * 25 + b) * 64 + d then e.2 else 0).sum := by
  rw [expanded, sum_flatMap_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨h1, h2, h3⟩ := terms_bounds t ht
  exact expand3 t.1 t.2.1 t.2.2 a b d ha hb hd h1 h2 h3

private lemma sum_indicator_count (l : List (Nat × ℤ))
    (hl : ∀ e ∈ l, e.2 = 1 ∨ e.2 = -1) (code : Nat) :
    (l.map fun e => if e.1 = code then e.2 else 0).sum =
      (((l.filter (·.2 = 1)).map Prod.fst).count code : ℤ) -
        (((l.filter (·.2 = -1)).map Prod.fst).count code : ℤ) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := hl e (by simp)
    have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem e hx))
    simp only [List.map_cons, List.sum_cons, ih']
    rcases he with h | h <;> simp [h, List.filter_cons, List.count_cons]
    · by_cases hc : e.1 = code <;> simp [hc] <;> omega
    · by_cases hc : e.1 = code <;> simp [hc] <;> omega

set_option maxRecDepth 10000 in
private lemma expanded_signs : ∀ e ∈ expanded, e.2 = 1 ∨ e.2 = -1 := by
  decide

set_option maxRecDepth 10000 in
private lemma pos_perm : List.Perm posCodes (tcodes ++ negCodes) := by
  decide

private lemma expanded_sum_eq_tcodes (code : Nat) :
    (expanded.map fun e => if e.1 = code then e.2 else 0).sum =
      (tcodes.count code : ℤ) := by
  rw [sum_indicator_count expanded expanded_signs code]
  have hcount : posCodes.count code =
      tcodes.count code + negCodes.count code := by
    have hcoe : (posCodes : Multiset Nat) =
        ((tcodes ++ negCodes) : Multiset Nat) := Quotient.sound pos_perm
    have h := congrArg (Multiset.count code) hcoe
    simpa [List.count_append] using h
  have hcast : (posCodes.count code : ℤ) =
      (tcodes.count code : ℤ) + (negCodes.count code : ℤ) := by
    exact_mod_cast hcount
  show ((posCodes.count code : ℤ) - (negCodes.count code : ℤ)) =
    (tcodes.count code : ℤ)
  omega

set_option maxRecDepth 10000 in
private lemma tcodes_nodup : tcodes.Nodup := by decide

private lemma hcodes_filter : ∀ X Y : Fin 5 × Fin 5,
    ((List.finRange 64).filter
      fun d => lamBool X.1 X.2 Y.1 Y.2 d).map Fin.val =
    (tcodes.filter fun code =>
      code / 64 = (X.1.val * 5 + X.2.val) * 25 +
        (Y.1.val * 5 + Y.2.val)).map (· % 64) := by
  decide

private lemma mem_tcodes_iff (X Y : Fin 5 × Fin 5) (d : Fin 64) :
    ((X.1.val * 5 + X.2.val) * 25 + (Y.1.val * 5 + Y.2.val)) * 64 + d.val ∈
        tcodes ↔
      lamBool X.1 X.2 Y.1 Y.2 d = true := by
  have h := hcodes_filter X Y
  constructor
  · intro hmem
    have hdiv : (((X.1.val * 5 + X.2.val) * 25 +
        (Y.1.val * 5 + Y.2.val)) * 64 + d.val) / 64 =
        (X.1.val * 5 + X.2.val) * 25 + (Y.1.val * 5 + Y.2.val) := by
      have hd : d.val < 64 := d.isLt
      omega
    have hmod : (((X.1.val * 5 + X.2.val) * 25 +
        (Y.1.val * 5 + Y.2.val)) * 64 + d.val) % 64 = d.val := by
      have hd : d.val < 64 := d.isLt
      omega
    have hmem2 : d.val ∈ (tcodes.filter fun code =>
        code / 64 = (X.1.val * 5 + X.2.val) * 25 +
          (Y.1.val * 5 + Y.2.val)).map (· % 64) := by
      rw [List.mem_map]
      exact ⟨_, List.mem_filter.mpr ⟨hmem, by simp [hdiv]⟩, hmod⟩
    rw [← h] at hmem2
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hmem2
    obtain ⟨d', hd', hval⟩ := hmem2
    have : d' = d := Fin.ext hval
    rwa [this] at hd'
  · intro hlam
    have hmem2 : d.val ∈ ((List.finRange 64).filter
        fun d => lamBool X.1 X.2 Y.1 Y.2 d).map Fin.val := by
      rw [List.mem_map]
      exact ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, hlam⟩, rfl⟩
    rw [h] at hmem2
    simp only [List.mem_map, List.mem_filter] at hmem2
    obtain ⟨code, ⟨hcode, hdiv⟩, hmod⟩ := hmem2
    have hdiv' : code / 64 = (X.1.val * 5 + X.2.val) * 25 +
        (Y.1.val * 5 + Y.2.val) := by simpa using hdiv
    have heq : code = ((X.1.val * 5 + X.2.val) * 25 +
        (Y.1.val * 5 + Y.2.val)) * 64 + d.val := by
      have hd : d.val < 64 := d.isLt
      omega
    rwa [heq] at hcode

private lemma count_eq_one_of_nodup_mem {l : List Nat} {a : Nat}
    (hl : l.Nodup) (ha : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.mem_cons] at ha
    rw [List.count_cons]
    rcases ha with rfl | ha
    · simp [List.count_eq_zero.mpr hl.1]
    · have hx : x ≠ a := fun h => hl.1 (h ▸ ha)
      simp [hx, ih hl.2 ha]

private lemma tcodes_count (X Y : Fin 5 × Fin 5) (d : Fin 64) :
    (tcodes.count (((X.1.val * 5 + X.2.val) * 25 +
      (Y.1.val * 5 + Y.2.val)) * 64 + d.val) : ℤ) =
      if lamBool X.1 X.2 Y.1 Y.2 d then 1 else 0 := by
  by_cases h : lamBool X.1 X.2 Y.1 Y.2 d = true
  · rw [if_pos h]
    have hmem := (mem_tcodes_iff X Y d).mpr h
    rw [count_eq_one_of_nodup_mem tcodes_nodup hmem]
    norm_num
  · have hfalse : lamBool X.1 X.2 Y.1 Y.2 d = false := by
      cases hb : lamBool X.1 X.2 Y.1 Y.2 d with
      | false => rfl
      | true => exact absurd hb h
    rw [if_neg (by simp [hfalse])]
    have hmem : ¬ (((X.1.val * 5 + X.2.val) * 25 +
        (Y.1.val * 5 + Y.2.val)) * 64 + d.val ∈ tcodes) := by
      rw [mem_tcodes_iff]
      exact h
    rw [List.count_eq_zero.mpr hmem]
    norm_num

private lemma sum_fin_get {α : Type*} (l : List α) (F : α → ℤ) :
    (∑ t : Fin l.length, F (l.get t)) = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show (∑ t : Fin (l.length + 1), F ((a :: l).get t)) =
      ((a :: l).map F).sum
    rw [Fin.sum_univ_succ]
    simp [ih]

private lemma terms72_length : terms72.length = 72 := by decide

private def termAt (t : Fin 72) :
    List (Nat × ℤ) × List (Nat × ℤ) × List (Nat × ℤ) :=
  terms72.get (finCongr terms72_length.symm t)

private lemma upper72 {R : Type*} [CommRing R] :
    ∃ (f g : Fin 72 → (Fin 5 × Fin 5) → R)
      (h : Fin 72 → (Fin 64 × Fin 64) → R),
      ∀ X Y Z, Tlam R X Y Z = ∑ t, f t X * g t Y * h t Z := by
  refine ⟨fun t X => ((fac (termAt t).1 (X.1.val * 5 + X.2.val) : ℤ) : R),
    fun t Y => ((fac (termAt t).2.1 (Y.1.val * 5 + Y.2.val) : ℤ) : R),
    fun t Z => ((fac (termAt t).2.2 (Z.1 - Z.2).val : ℤ) : R), ?_⟩
  intro X Y Z
  have ha : X.1.val * 5 + X.2.val < 25 := by
    have h1 := X.1.isLt; have h2 := X.2.isLt; omega
  have hb : Y.1.val * 5 + Y.2.val < 25 := by
    have h1 := Y.1.isLt; have h2 := Y.2.isLt; omega
  have hd : (Z.1 - Z.2).val < 64 := (Z.1 - Z.2).isLt
  have hsum : (∑ t : Fin 72,
        fac (termAt t).1 (X.1.val * 5 + X.2.val) *
          fac (termAt t).2.1 (Y.1.val * 5 + Y.2.val) *
          fac (termAt t).2.2 (Z.1 - Z.2).val) =
      if lamBool X.1 X.2 Y.1 Y.2 (Z.1 - Z.2) then 1 else 0 := by
    have step1 : (∑ t : Fin 72,
          fac (termAt t).1 (X.1.val * 5 + X.2.val) *
            fac (termAt t).2.1 (Y.1.val * 5 + Y.2.val) *
            fac (termAt t).2.2 (Z.1 - Z.2).val) =
        (terms72.map fun t => fac t.1 (X.1.val * 5 + X.2.val) *
          fac t.2.1 (Y.1.val * 5 + Y.2.val) *
          fac t.2.2 (Z.1 - Z.2).val).sum := by
      have h := sum_fin_get terms72 (fun t =>
        fac t.1 (X.1.val * 5 + X.2.val) *
          fac t.2.1 (Y.1.val * 5 + Y.2.val) *
          fac t.2.2 (Z.1 - Z.2).val)
      rw [← h]
      exact Equiv.sum_comp (finCongr terms72_length.symm)
        (fun s => fac (terms72.get s).1 (X.1.val * 5 + X.2.val) *
          fac (terms72.get s).2.1 (Y.1.val * 5 + Y.2.val) *
          fac (terms72.get s).2.2 (Z.1 - Z.2).val)
    rw [step1, terms_sum _ _ _ ha hb hd, expanded_sum_eq_tcodes,
      tcodes_count]
  rw [Tlam_eq_lamBool]
  have hcast : ((if lamBool X.1 X.2 Y.1 Y.2 (Z.1 - Z.2) then (1 : ℤ)
      else 0 : ℤ) : R) =
      cond (lamBool X.1 X.2 Y.1 Y.2 (Z.1 - Z.2)) 1 0 := by
    cases lamBool X.1 X.2 Y.1 Y.2 (Z.1 - Z.2) <;> simp
  rw [← hcast, ← hsum]
  push_cast
  rfl

/-! ## Lower bound 41: tight flattening plus a nilpotent minor

With exactly 40 terms, the 40 used depth offsets force the factor
matrices to be inverse to each other, so every coordinate product
`u_i[a] * v_i[b]` is determined by the label of `(a, b)`.  At the
witness `(0,0), (4,0), (4,1)` labelled by offset `0` and the hole
`(0,1)`, the rank-one minor gives `G[i][0]^2 = 0` over any commutative
ring (only the square vanishes; `G[i][0]` may be a nonzero nilpotent).
Then `1 = ∑ i, c_i[0] * G[i][0]` is a sum of nilpotents, impossible in
a nontrivial ring. -/

private lemma no_forty_terms {S : Type*} [CommRing S] [Nontrivial S]
    (u v : Fin 40 → Fin 25 → S) (c : Fin 40 → Fin 40 → S)
    (rep : Fin 40 → Fin 25 × Fin 25) (d0 : Fin 40)
    (hrep : ∀ e d, ∑ i, c i e * (u i (rep d).1 * v i (rep d).2)
      = if e = d then 1 else 0)
    (hw01 : ∀ e, ∑ i, c i e * (u i 0 * v i 1) = 0)
    (hw40 : ∀ e, ∑ i, c i e * (u i 4 * v i 0) = if e = d0 then 1 else 0)
    (hw41 : ∀ e, ∑ i, c i e * (u i 4 * v i 1) = if e = d0 then 1 else 0)
    (hrep0 : rep d0 = (0, 0)) : False := by
  set C : Matrix (Fin 40) (Fin 40) S := fun e i => c i e with hC
  set G : Matrix (Fin 40) (Fin 40) S :=
    fun i d => u i (rep d).1 * v i (rep d).2 with hG
  have hCG : C * G = 1 := by
    ext e d
    show (C * G) e d = (1 : Matrix (Fin 40) (Fin 40) S) e d
    rw [Matrix.mul_apply]
    simp only [hC, hG]
    rw [hrep e d]
    by_cases hed : e = d
    · subst hed; simp
    · simp [hed]
  have hGC : G * C = 1 := mul_eq_one_comm.mp hCG
  have key : ∀ (a b : Fin 25) (w : Fin 40 → S),
      (∀ e, ∑ i, c i e * (u i a * v i b) = w e) →
      ∀ i, u i a * v i b = ∑ e, G i e * w e := by
    intro a b w hw i
    have h1 : (fun i => u i a * v i b)
        = Matrix.mulVec G (Matrix.mulVec C fun i => u i a * v i b) := by
      rw [Matrix.mulVec_mulVec, hGC, Matrix.one_mulVec]
    have h2 : Matrix.mulVec C (fun i => u i a * v i b) = w := by
      ext e
      simp [Matrix.mulVec, dotProduct, hC, hw e]
    have h3 := congrFun h1 i
    rw [h2] at h3
    simpa [Matrix.mulVec, dotProduct] using h3
  have hsingle : ∀ (a b : Fin 25),
      (∀ e, ∑ i, c i e * (u i a * v i b) = if e = d0 then 1 else 0) →
      ∀ i, u i a * v i b = G i d0 := by
    intro a b hw i
    rw [key a b _ hw i]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have h00 : ∀ i, u i 0 * v i 0 = G i d0 := by
    apply hsingle
    intro e
    have h := hrep e d0
    rwa [hrep0] at h
  have h40 : ∀ i, u i 4 * v i 0 = G i d0 := hsingle 4 0 hw40
  have h41 : ∀ i, u i 4 * v i 1 = G i d0 := hsingle 4 1 hw41
  have h01 : ∀ i, u i 0 * v i 1 = 0 := by
    intro i
    rw [key 0 1 _ hw01 i]
    simp
  have hsq : ∀ i, (G i d0) ^ 2 = 0 := by
    intro i
    have hdet : (u i 0 * v i 0) * (u i 4 * v i 1)
        = (u i 0 * v i 1) * (u i 4 * v i 0) := by ring
    rw [h00 i, h41 i, h01 i, h40 i] at hdet
    simpa [pow_two] using hdet
  have hone : (1 : S) = ∑ i, c i d0 * G i d0 := by
    have h := congrFun (congrFun hCG d0) d0
    simp only [Matrix.mul_apply, hC, Matrix.one_apply_eq] at h
    exact h.symm
  have hnil : IsNilpotent (∑ i, c i d0 * G i d0) := by
    apply isNilpotent_sum
    intro i _
    exact ⟨2, by rw [mul_pow, hsq i, mul_zero]⟩
  rw [← hone] at hnil
  obtain ⟨n, hn⟩ := hnil
  simp at hn

private def usedList : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 55, 56, 57, 61, 62, 63]

private def repList : List (Nat × Nat) := [(0, 0), (0, 10), (2, 10), (10, 7), (11, 5), (6, 10), (8, 10), (18, 10), (15, 10), (10, 15), (12, 15), (23, 0), (16, 15), (18, 15), (20, 14), (21, 10), (8, 5), (5, 5), (19, 0), (12, 10), (14, 10), (3, 15), (0, 15), (4, 5), (5, 16), (6, 15), (13, 20), (10, 20), (15, 23), (16, 20), (11, 0), (5, 0), (7, 0), (17, 5), (7, 20), (9, 20), (24, 15), (21, 5), (1, 20), (3, 20)]

private def offsetFin (e : Nat) : Fin 64 :=
  ⟨usedList.getD e 0 % 64, Nat.mod_lt _ (by norm_num)⟩

private def repFin (d : Nat) : Fin 25 × Fin 25 :=
  (⟨(repList.getD d (0, 0)).1 % 25, Nat.mod_lt _ (by norm_num)⟩,
   ⟨(repList.getD d (0, 0)).2 % 25, Nat.mod_lt _ (by norm_num)⟩)

private def dec25 (i : Fin 25) : Fin 5 × Fin 5 :=
  (⟨i.val / 5, by have h := i.isLt; omega⟩,
   ⟨i.val % 5, by have h := i.isLt; omega⟩)

private lemma hrep_decide : ∀ e < 40, ∀ d < 40,
    lamBool (dec25 (repFin d).1).1 (dec25 (repFin d).1).2
      (dec25 (repFin d).2).1 (dec25 (repFin d).2).2 (offsetFin e) =
      (e == d) := by
  decide

private lemma hw_decide :
    (∀ e < 40, lamBool (dec25 0).1 (dec25 0).2 (dec25 1).1 (dec25 1).2
      (offsetFin e) = false) ∧
    (∀ e < 40, lamBool (dec25 4).1 (dec25 4).2 (dec25 0).1 (dec25 0).2
      (offsetFin e) = (e == 0)) ∧
    (∀ e < 40, lamBool (dec25 4).1 (dec25 4).2 (dec25 1).1 (dec25 1).2
      (offsetFin e) = (e == 0)) := by
  decide

private lemma sum_fin_pad {R : Type*} [AddCommMonoid R] {k r : ℕ}
    (hkr : k ≤ r) (f : Fin k → R) :
    (∑ t : Fin r, if h : t.val < k then f ⟨t.val, h⟩ else 0) =
      ∑ s : Fin k, f s := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : Fin r ↦ t.val < k)]
  have hzero :
      (∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ ¬ t.val < k),
        if h : t.val < k then f ⟨t.val, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun t ht ↦ (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
    (fun s _ ↦ ⟨⟨s.val, lt_of_lt_of_le s.isLt hkr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, Fin.ext rfl⟩)
    (fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2])

private lemma lower41 {R : Type*} [CommRing R] [Nontrivial R] (r : ℕ)
    (f g : Fin r → (Fin 5 × Fin 5) → R)
    (h : Fin r → (Fin 64 × Fin 64) → R)
    (hcp : ∀ X Y Z, Tlam R X Y Z = ∑ t, f t X * g t Y * h t Z) :
    41 ≤ r := by
  by_contra hlt
  push_neg at hlt
  have hr : r ≤ 40 := by omega
  -- Pad with zero terms to exactly 40 terms.
  set f' : Fin 40 → (Fin 5 × Fin 5) → R :=
    fun t X => if ht : t.val < r then f ⟨t.val, ht⟩ X else 0 with hf'
  set g' : Fin 40 → (Fin 5 × Fin 5) → R :=
    fun t Y => if ht : t.val < r then g ⟨t.val, ht⟩ Y else 0 with hg'
  set h' : Fin 40 → (Fin 64 × Fin 64) → R :=
    fun t Z => if ht : t.val < r then h ⟨t.val, ht⟩ Z else 0 with hh'
  have hpad : ∀ X Y Z, Tlam R X Y Z = ∑ t, f' t X * g' t Y * h' t Z := by
    intro X Y Z
    rw [hcp X Y Z, ← sum_fin_pad hr (fun t => f t X * g t Y * h t Z)]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t.val < r <;> simp [hf', hg', hh', ht]
  -- Restrict to representative positions and used offsets.
  set u : Fin 40 → Fin 25 → R := fun i a => f' i (dec25 a) with hu
  set v : Fin 40 → Fin 25 → R := fun i b => g' i (dec25 b) with hv
  set c : Fin 40 → Fin 40 → R :=
    fun i e => h' i (offsetFin e.val, 0) with hc
  have hval : ∀ (a b : Fin 25) (e : Fin 40),
      (∑ i, c i e * (u i a * v i b)) =
        cond (lamBool (dec25 a).1 (dec25 a).2 (dec25 b).1 (dec25 b).2
          (offsetFin e.val)) 1 0 := by
    intro a b e
    have hT := hpad (dec25 a) (dec25 b) (offsetFin e.val, 0)
    rw [Tlam_eq_lamBool] at hT
    simp only [sub_zero] at hT
    rw [hT]
    apply Finset.sum_congr rfl
    intro i _
    simp [hu, hv, hc]
    ring
  apply no_forty_terms u v c (fun d => repFin d.val) 0
  · intro e d
    rw [hval (repFin d.val).1 (repFin d.val).2 e,
      hrep_decide e.val e.isLt d.val d.isLt]
    by_cases hed : e = d
    · simp [hed]
    · have hv : (e.val == d.val) = false := by
        rw [beq_eq_false_iff_ne]
        intro hvv
        exact hed (Fin.ext hvv)
      simp [hed, hv]
  · intro e
    rw [hval 0 1 e, hw_decide.1 e.val e.isLt]
    simp
  · intro e
    rw [hval 4 0 e, hw_decide.2.1 e.val e.isLt]
    by_cases he : e = 0
    · simp [he]
    · have hv : (e.val == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro hvv
        exact he (Fin.ext hvv)
      simp [he, hv]
  · intro e
    rw [hval 4 1 e, hw_decide.2.2 e.val e.isLt]
    by_cases he : e = 0
    · simp [he]
    · have hv : (e.val == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro hvv
        exact he (Fin.ext hvv)
      simp [he, hv]
  · decide

/-! ## Terminal extension and the common minimum -/

private lemma cp_ext_iff {R : Type*} [CommRing R] (r : ℕ) :
    (∃ (f g : Fin r → (Fin 5 × Fin 5) → R)
      (h : Fin r → (Fin 64 × (Fin 64 → R)) → R),
      ∀ X Y w, (∑ c : Fin 64, Tlam R X Y (w.1, c) * w.2 c) =
        ∑ t, f t X * g t Y * h t w) ↔
    (∃ (f g : Fin r → (Fin 5 × Fin 5) → R)
      (h : Fin r → (Fin 64 × Fin 64) → R),
      ∀ X Y Z, Tlam R X Y Z = ∑ t, f t X * g t Y * h t Z) := by
  constructor
  · rintro ⟨f, g, h, hcp⟩
    refine ⟨f, g, fun t Z => h t (Z.1, fun c => if c = Z.2 then 1 else 0),
      fun X Y Z => ?_⟩
    have hL := hcp X Y (Z.1, fun c => if c = Z.2 then (1 : R) else 0)
    rw [Finset.sum_eq_single Z.2] at hL
    · simpa using hL
    · intro c _ hc
      simp [hc]
    · intro hmem
      exact absurd (Finset.mem_univ Z.2) hmem
  · rintro ⟨f, g, h, hcp⟩
    refine ⟨f, g, fun t w => ∑ c : Fin 64, h t (w.1, c) * w.2 c,
      fun X Y w => ?_⟩
    rw [Finset.sum_congr rfl (g := fun c =>
      (∑ t, f t X * g t Y * h t (w.1, c)) * w.2 c)
      (fun c _ => by rw [hcp X Y (w.1, c)])]
    change (∑ c : Fin 64, (∑ t, f t X * g t Y * h t (w.1, c)) * w.2 c) =
      ∑ t, f t X * g t Y * (∑ c : Fin 64, h t (w.1, c) * w.2 c)
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring

private lemma sandwich {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ n, 41 ≤ n ∧ n ≤ 72 ∧ ∀ r,
      ((∃ (f g : Fin r → (Fin 5 × Fin 5) → R)
        (h : Fin r → (Fin 64 × Fin 64) → R),
        ∀ X Y Z, Tlam R X Y Z = ∑ t, f t X * g t Y * h t Z) ↔ n ≤ r) ∧
      ((∃ (f g : Fin r → (Fin 5 × Fin 5) → R)
        (h : Fin r → (Fin 64 × (Fin 64 → R)) → R),
        ∀ X Y w, (∑ c : Fin 64, Tlam R X Y (w.1, c) * w.2 c) =
          ∑ t, f t X * g t Y * h t w) ↔ n ≤ r) := by
  classical
  let P : ℕ → Prop := fun r =>
    ∃ (f g : Fin r → (Fin 5 × Fin 5) → R)
      (h : Fin r → (Fin 64 × Fin 64) → R),
      ∀ X Y Z, Tlam R X Y Z = ∑ t, f t X * g t Y * h t Z
  have hex : ∃ r, P r := ⟨72, upper72⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex upper72, fun r => ⟨?_, ?_⟩⟩
  · obtain ⟨f, g, h, hcp⟩ := Nat.find_spec hex
    exact lower41 _ f g h hcp
  · constructor
    · intro hPr
      exact Nat.find_min' hex hPr
    · intro hle
      obtain ⟨f, g, h, hcp⟩ := Nat.find_spec hex
      -- Pad the minimum decomposition up to `r` terms.
      refine ⟨fun t X => if ht : t.val < Nat.find hex then
          f ⟨t.val, ht⟩ X else 0,
        fun t Y => if ht : t.val < Nat.find hex then
          g ⟨t.val, ht⟩ Y else 0,
        fun t Z => if ht : t.val < Nat.find hex then
          h ⟨t.val, ht⟩ Z else 0, fun X Y Z => ?_⟩
      rw [hcp X Y Z,
        ← sum_fin_pad hle (fun t => f t X * g t Y * h t Z)]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.val < Nat.find hex <;> simp [ht]
  · rw [cp_ext_iff]
    constructor
    · intro hPr
      exact Nat.find_min' hex hPr
    · intro hle
      obtain ⟨f, g, h, hcp⟩ := Nat.find_spec hex
      refine ⟨fun t X => if ht : t.val < Nat.find hex then
          f ⟨t.val, ht⟩ X else 0,
        fun t Y => if ht : t.val < Nat.find hex then
          g ⟨t.val, ht⟩ Y else 0,
        fun t Z => if ht : t.val < Nat.find hex then
          h ⟨t.val, ht⟩ Z else 0, fun X Y Z => ?_⟩
      rw [hcp X Y Z,
        ← sum_fin_pad hle (fun t => f t X * g t Y * h t Z)]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.val < Nat.find hex <;> simp [ht]

/-- The lambda wiring tensor of a full Keccak round, grouped as
`X = (x, ax)`, `Y = (y, ay)`, `Z = (z, az)`, contracts to the EthLib
`lambda` bit in characteristic two.  Over every nontrivial commutative
ring its coordinate-separable term count has a minimum `n` with
`41 ≤ n ≤ 72`, and the same minimum governs the terminal extension
`L` that sums the input depth against an arbitrary weight vector, the
evaluator form used by Keccak GKR layer reductions.  This sharpens
both ends of the previously merged interval `[40, 73]`: the upper end
by an explicit signed 72-term decomposition whose only saving over
the optimal 73-term box partition is a unique shared pair, and the
lower end by a nilpotent-minor argument past the tight flattening
bound 40.  The exact minimum inside `[41, 72]` remains open. -/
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
      let T : X → X → Z → R := fun x y z =>
        cond (pi (rho (theta (fun a b c =>
          Nat.beq a.val x.2.val && Nat.beq b.val y.2.val &&
            Nat.beq c.val z.2.val))) x.1 y.1 z.1) 1 0
      let L : X → X → (Fin 64 × (Fin 64 → R)) → R := fun x y w =>
        ∑ c : Fin 64, T x y (w.1, c) * w.2 c
      let cp : ∀ {J : Type}, (X → X → J → R) → ℕ → Prop :=
        fun {J} H r => ∃ (f g : Fin r → X → R) (h : Fin r → J → R),
          ∀ x y z, H x y z = ∑ t, f t x * g t y * h t z
      ∃ n, 41 ≤ n ∧ n ≤ 72 ∧ ∀ r, (cp T r ↔ n ≤ r) ∧ (cp L r ↔ n ≤ r)) := by
  refine ⟨fun s x y z => lambda_kernel_identity s x y z, ?_⟩
  intro _
  exact sandwich

end Contribution

#print axioms Contribution.result
