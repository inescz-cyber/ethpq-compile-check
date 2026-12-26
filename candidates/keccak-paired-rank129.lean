-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import EthLib.Cryptography.Proofs.Models.KeccakBits
import EthLib.Cryptography.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.Linear
import EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false

namespace Contribution

open EthLib.Cryptography.Models.KeccakBits (xy zcoord column theta rho pi chi
  rhoOffset rhoOffset_eq rhoOffset_lt ofLanes theta_ofLanes rho_ofLanes
  pi_ofLanes chi_ofLanes stateBit_ofLanes stateBit_index)
open EthLib.Cryptography.Hash.Keccak (State bitIndex lambda RHO LANES bit_chi)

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


private lemma xy_2 (x : Fin 5) : xy (x.val + 2) = x + 2 := by
  revert x; decide

/-! ## The paired chi-lambda wiring tensor -/

/-- Paired wiring bit: product of the lambda singleton bits at output
lanes `x + 1` and `x + 2`, grouped as `X = (x, ax, bx)`,
`Y = (y, ay, by)`, `Z = (z, az, bz)`. -/
private def Wpair (R : Type*) [CommRing R]
    (X Y : Fin 5 × Fin 5 × Fin 5) (Z : Fin 64 × Fin 64 × Fin 64) : R :=
  cond (lamBit (X.1 + 1) X.2.1 Y.1 Y.2.1 Z.1 Z.2.1) 1 0 *
  cond (lamBit (X.1 + 2) X.2.2 Y.1 Y.2.2 Z.1 Z.2.2) 1 0

private def wBool (x ax bx y ay by_ : Fin 5) (d1 d2 : Fin 64) : Bool :=
  lamBool (x + 1) ax y ay d1 && lamBool (x + 2) bx y by_ d2

private lemma Wpair_eq {R : Type*} [CommRing R]
    (X Y : Fin 5 × Fin 5 × Fin 5) (Z : Fin 64 × Fin 64 × Fin 64) :
    Wpair R X Y Z =
      cond (wBool X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2
        (Z.1 - Z.2.1) (Z.1 - Z.2.2)) 1 0 := by
  unfold Wpair wBool
  rw [← cond_and_mul, lamBit_eq_lamBool, lamBit_eq_lamBool]

private lemma cond_chi_char2 {R : Type*} [CommRing R] [CharP R 2]
    (a b c : Bool) :
    cond (a ^^ ((!b) && c)) (1 : R) 0 =
      cond a 1 0 + cond c 1 0 + cond b 1 0 * cond c 1 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  cases a <;> cases b <;> cases c <;> simp [← two_mul, h2]

/-- In characteristic two the EthLib `chi ∘ lambda` bit is the two
linear lambda bits plus the paired tensor contracted against ordered
input bit products. -/
private lemma chi_lambda_identity {R : Type*} [CommRing R] [CharP R 2]
    (A : State) (x y : Fin 5) (z : Fin 64) :
    cond ((EthLib.Cryptography.Hash.Keccak.chi (lambda A)).bit
        (bitIndex x y z)) (1 : R) 0 =
      cond ((lambda A).bit (bitIndex x y z)) 1 0 +
      cond ((lambda A).bit (bitIndex (x + 2) y z)) 1 0 +
      ∑ ax : Fin 5, ∑ bx : Fin 5, ∑ ay : Fin 5,
      ∑ by_ : Fin 5, ∑ az : Fin 64, ∑ bz : Fin 64,
        Wpair R (x, ax, bx) (y, ay, by_) (z, az, bz) *
          cond (A.bit (bitIndex ax ay az)) 1 0 *
          cond (A.bit (bitIndex bx by_ bz)) 1 0 := by
  rw [bit_chi, cond_chi_char2,
    lambda_kernel_identity A (x + 1) y z,
    lambda_kernel_identity A (x + 2) y z, Finset.sum_mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun ax _ ↦ ?_)
  refine Finset.sum_congr rfl fun bx _ ↦ ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ay _ ↦ ?_
  refine Finset.sum_congr rfl fun by_ _ ↦ ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun az _ ↦ ?_
  refine Finset.sum_congr rfl fun bz _ ↦ ?_
  unfold Wpair
  ring

/-! ## Upper bound 225: three taps per lane, paired -/

private def tapAx (x y : Fin 5) (k : Fin 3) : Fin 5 :=
  if k = 0 then (x + 3 * y) - 1
  else if k = 1 then x + 3 * y
  else (x + 3 * y) + 1

private def tapD (x y : Fin 5) (k : Fin 3) : Fin 64 :=
  if k = 2 then rhoOff (x + 3 * y) x + 1 else rhoOff (x + 3 * y) x

private def tapAy {R : Type*} [CommRing R] (x : Fin 5) (k : Fin 3)
    (ay : Fin 5) : R :=
  if k = 1 then (if ay = x then 1 else 0) else 1

private lemma lamBool_taps {R : Type*} [CommRing R]
    (x ax y ay : Fin 5) (d : Fin 64) :
    cond (lamBool x ax y ay d) (1 : R) 0 =
      ∑ k : Fin 3, (if ax = tapAx x y k then (1 : R) else 0) *
        tapAy x k ay * (if d = tapD x y k then 1 else 0) := by
  have hne := fin5_triple_ne (x + 3 * y)
  unfold lamBool tapAx tapD tapAy
  rw [Fin.sum_univ_three]
  by_cases h1 : ax = x + 3 * y - 1 <;>
  by_cases h2 : ax = x + 3 * y <;>
  by_cases h3 : ax = x + 3 * y + 1 <;>
  by_cases h4 : ay = x <;>
  by_cases h5 : d = rhoOff (x + 3 * y) x <;>
  by_cases h6 : d = rhoOff (x + 3 * y) x + 1 <;>
    simp_all
  all_goals
    first
      | exact absurd (h1.symm.trans h2) hne.1
      | exact absurd (h2.symm.trans h3) hne.2.1
      | exact absurd (h1.symm.trans h3) hne.2.2

private def e225 : Fin 225 ≃ (Fin 5 × Fin 5) × (Fin 3 × Fin 3) :=
  ((finProdFinEquiv (m := 25) (n := 9)).symm).trans
    (Equiv.prodCongr (finProdFinEquiv (m := 5) (n := 5)).symm
      (finProdFinEquiv (m := 3) (n := 3)).symm)

private lemma upper225 {R : Type*} [CommRing R] :
    ∃ (f g : Fin 225 → (Fin 5 × Fin 5 × Fin 5) → R)
      (h : Fin 225 → (Fin 64 × Fin 64 × Fin 64) → R),
      ∀ X Y Z, Wpair R X Y Z = ∑ t, f t X * g t Y * h t Z := by
  classical
  let f' : (Fin 5 × Fin 5) × (Fin 3 × Fin 3) →
      (Fin 5 × Fin 5 × Fin 5) → R := fun p X ↦
    (if X.1 = p.1.1 then 1 else 0) *
    (if X.2.1 = tapAx (p.1.1 + 1) p.1.2 p.2.1 then 1 else 0) *
    (if X.2.2 = tapAx (p.1.1 + 2) p.1.2 p.2.2 then 1 else 0)
  let g' : (Fin 5 × Fin 5) × (Fin 3 × Fin 3) →
      (Fin 5 × Fin 5 × Fin 5) → R := fun p Y ↦
    (if Y.1 = p.1.2 then 1 else 0) *
    tapAy (p.1.1 + 1) p.2.1 Y.2.1 * tapAy (p.1.1 + 2) p.2.2 Y.2.2
  let h' : (Fin 5 × Fin 5) × (Fin 3 × Fin 3) →
      (Fin 64 × Fin 64 × Fin 64) → R := fun p Z ↦
    (if Z.1 - Z.2.1 = tapD (p.1.1 + 1) p.1.2 p.2.1 then 1 else 0) *
    (if Z.1 - Z.2.2 = tapD (p.1.1 + 2) p.1.2 p.2.2 then 1 else 0)
  refine ⟨fun t ↦ f' (e225 t), fun t ↦ g' (e225 t),
    fun t ↦ h' (e225 t), fun X Y Z ↦ ?_⟩
  rw [Equiv.sum_comp e225 (fun p ↦ f' p X * g' p Y * h' p Z),
    Fintype.sum_prod_type,
    Finset.sum_eq_single (X.1, Y.1)]
  · rw [Fintype.sum_prod_type]
    have hterm : ∀ k1 k2 : Fin 3,
        f' ((X.1, Y.1), (k1, k2)) X * g' ((X.1, Y.1), (k1, k2)) Y *
          h' ((X.1, Y.1), (k1, k2)) Z =
        ((if X.2.1 = tapAx (X.1 + 1) Y.1 k1 then (1 : R) else 0) *
          tapAy (X.1 + 1) k1 Y.2.1 *
          (if Z.1 - Z.2.1 = tapD (X.1 + 1) Y.1 k1 then 1 else 0)) *
        ((if X.2.2 = tapAx (X.1 + 2) Y.1 k2 then (1 : R) else 0) *
          tapAy (X.1 + 2) k2 Y.2.2 *
          (if Z.1 - Z.2.2 = tapD (X.1 + 2) Y.1 k2 then 1 else 0)) :=
      fun k1 k2 ↦ by simp only [f', g', h', if_true]; ring
    simp only [hterm, ← Finset.sum_mul_sum, ← lamBool_taps]
    rw [Wpair_eq]
    unfold wBool
    rw [cond_and_mul]
  · intro p _ hp
    by_cases hx : X.1 = p.1 <;> by_cases hy : Y.1 = p.2
    · exact absurd (Prod.ext hx.symm hy.symm) hp
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [g', hy]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [f', hx]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [f', hx]
  · intro hmem
    exact absurd (Finset.mem_univ (X.1, Y.1)) hmem
/-! ## Lower bound 129: Koszul flattening on the diagonal Y-slice -/

private def d12Of (x y : Fin 5) (b1 b2 : Bool) : Fin 64 × Fin 64 :=
  (if b1 then rhoOff ((x + 1) + 3 * y) (x + 1) + 1
   else rhoOff ((x + 1) + 3 * y) (x + 1),
   if b2 then rhoOff ((x + 2) + 3 * y) (x + 2) + 1
   else rhoOff ((x + 2) + 3 * y) (x + 2))

private lemma d12Of_inj :
    ∀ (x y x' y' : Fin 5) (b1 b2 b1' b2' : Bool),
      d12Of x y b1 b2 = d12Of x' y' b1' b2' →
      x = x' ∧ y = y' ∧ b1 = b1' ∧ b2 = b2' := by decide

private lemma lamBool_forces {x ax y ay : Fin 5} {d : Fin 64}
    (h : lamBool x ax y ay d = true) :
    ∃ b : Bool,
      d = (if b then rhoOff (x + 3 * y) x + 1 else rhoOff (x + 3 * y) x) ∧
      ((b = false ∧ (ax = (x + 3 * y) - 1 ∨
          (ax = x + 3 * y ∧ ay = x))) ∨
       (b = true ∧ ax = (x + 3 * y) + 1)) := by
  unfold lamBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨⟨ha, hay⟩, hd⟩ | ⟨ha, hd⟩) | ⟨ha, hd⟩
  · exact ⟨false, by simpa using hd, Or.inl ⟨rfl, Or.inr ⟨ha, hay⟩⟩⟩
  · exact ⟨false, by simpa using hd, Or.inl ⟨rfl, Or.inl ha⟩⟩
  · exact ⟨true, by simpa using hd, Or.inr ⟨rfl, ha⟩⟩

/-- Restricted tensor on the diagonal slice `ay = by = t` of the
Y-group, with depth offsets `(d1, d2)` in place of `(z, az, bz)`. -/
private def Tbool (bp : Fin 5 × Fin 5 × Fin 5) (a : Fin 5 × Fin 5)
    (c : Fin 64 × Fin 64) : Bool :=
  wBool bp.1 bp.2.1 bp.2.2 a.1 a.2 a.2 c.1 c.2

private def Tval (F : Type*) [CommRing F] (bp : Fin 5 × Fin 5 × Fin 5)
    (a : Fin 5 × Fin 5) (c : Fin 64 × Fin 64) : F :=
  cond (Tbool bp a c) 1 0

private lemma Tbool_forces {bp : Fin 5 × Fin 5 × Fin 5}
    {a : Fin 5 × Fin 5} {x0 y0 : Fin 5} {b1 b2 : Bool}
    (h : Tbool bp a (d12Of x0 y0 b1 b2) = true) :
    bp.1 = x0 ∧ a.1 = y0 ∧
    ((b1 = false ∧ (bp.2.1 = ((x0 + 1) + 3 * y0) - 1 ∨
        (bp.2.1 = (x0 + 1) + 3 * y0 ∧ a.2 = x0 + 1))) ∨
     (b1 = true ∧ bp.2.1 = ((x0 + 1) + 3 * y0) + 1)) ∧
    ((b2 = false ∧ (bp.2.2 = ((x0 + 2) + 3 * y0) - 1 ∨
        (bp.2.2 = (x0 + 2) + 3 * y0 ∧ a.2 = x0 + 2))) ∨
     (b2 = true ∧ bp.2.2 = ((x0 + 2) + 3 * y0) + 1)) := by
  unfold Tbool wBool at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨b1', hd1, hax⟩ := lamBool_forces h.1
  obtain ⟨b2', hd2, hbx⟩ := lamBool_forces h.2
  obtain ⟨hx, hy, hb1, hb2⟩ :=
    d12Of_inj bp.1 a.1 x0 y0 b1' b2' b1 b2 (Prod.ext hd1.symm hd2.symm)
  subst hb1 hb2
  rw [hx, hy] at hax hbx
  exact ⟨hx, hy, hax, hbx⟩


private lemma pivot_zero {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5) → F}
    (hlam : ∀ a1 a2 c,
      (∑ bp, lam (a1, bp) * Tval F bp a2 c) =
        ∑ bp, lam (a2, bp) * Tval F bp a1 c)
    {a1 a2 : Fin 5 × Fin 5} {c : Fin 64 × Fin 64}
    {bp : Fin 5 × Fin 5 × Fin 5}
    (hentry : Tbool bp a2 c = true)
    (hlhs : ∀ bp', bp' ≠ bp → Tbool bp' a2 c = true → lam (a1, bp') = 0)
    (hrhs : ∀ bp', Tbool bp' a1 c = true → lam (a2, bp') = 0) :
    lam (a1, bp) = 0 := by
  have h := hlam a1 a2 c
  rw [Finset.sum_eq_single bp] at h
  · rw [Finset.sum_eq_zero] at h
    · simpa [Tval, hentry] using h
    · intro bp' _
      by_cases hb : Tbool bp' a1 c = true
      · rw [hrhs bp' hb, zero_mul]
      · simp [Tval, Bool.not_eq_true] at hb ⊢
        rw [hb]; simp
  · intro bp' _ hne
    by_cases hb : Tbool bp' a2 c = true
    · rw [hlhs bp' hne hb, zero_mul]
    · simp [Tval, Bool.not_eq_true] at hb ⊢
      rw [hb]; simp
  · intro hmem
    exact absurd (Finset.mem_univ bp) hmem

private lemma pivot_eq {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5) → F}
    (hlam : ∀ a1 a2 c,
      (∑ bp, lam (a1, bp) * Tval F bp a2 c) =
        ∑ bp, lam (a2, bp) * Tval F bp a1 c)
    {a1 a2 : Fin 5 × Fin 5} {c : Fin 64 × Fin 64}
    {bp : Fin 5 × Fin 5 × Fin 5}
    (hentry1 : Tbool bp a1 c = true)
    (hentry2 : Tbool bp a2 c = true)
    (hlhs : ∀ bp', bp' ≠ bp → Tbool bp' a2 c = true → lam (a1, bp') = 0)
    (hrhs : ∀ bp', bp' ≠ bp → Tbool bp' a1 c = true → lam (a2, bp') = 0) :
    lam (a1, bp) = lam (a2, bp) := by
  have h := hlam a1 a2 c
  rw [Finset.sum_eq_single bp, Finset.sum_eq_single bp] at h
  · simpa [Tval, hentry1, hentry2] using h
  · intro bp' _ hne
    by_cases hb : Tbool bp' a1 c = true
    · rw [hrhs bp' hne hb, zero_mul]
    · simp [Tval, Bool.not_eq_true] at hb ⊢
      rw [hb]; simp
  · intro hmem
    exact absurd (Finset.mem_univ bp) hmem
  · intro bp' _ hne
    by_cases hb : Tbool bp' a2 c = true
    · rw [hlhs bp' hne hb, zero_mul]
    · simp [Tval, Bool.not_eq_true] at hb ⊢
      rw [hb]; simp
  · intro hmem
    exact absurd (Finset.mem_univ bp) hmem

/-- Core columns: the two all/all blocks whose Y-row equals the
diagonal slice row.  Exactly 50 kernel parameters survive. -/
private def coreCol (a : Fin 5 × Fin 5) (bp : Fin 5 × Fin 5 × Fin 5) :
    Prop :=
  (bp.2.2 - bp.2.1 = 3 ∧ a.1 = 2 * (bp.2.1 - bp.1)) ∨
  (bp.2.2 - bp.2.1 = 4 ∧ a.1 = 2 * (bp.2.1 - bp.1) + 1)

private lemma supp_d1_plus : ∀ x ax x' ax' bx' : Fin 5,
    Tbool (x', ax', bx') (2 * (ax - x) + 1, 0)
      (d12Of x (2 * (ax - x) + 1) true true) = true →
    (x', ax', bx') = (x, ax, ax + 1) := by decide

private lemma entry_d1_plus : ∀ x ax : Fin 5,
    Tbool (x, ax, ax + 1) (2 * (ax - x) + 1, 0)
      (d12Of x (2 * (ax - x) + 1) true true) = true := by decide

private lemma supp_d1_minus : ∀ x ax x' ax' bx' : Fin 5,
    Tbool (x', ax', bx') (2 * (ax - x), x + 3)
      (d12Of x (2 * (ax - x)) false false) = true →
    (x', ax', bx') = (x, ax, ax + 1) := by decide

private lemma entry_d1_minus : ∀ x ax : Fin 5,
    Tbool (x, ax, ax + 1) (2 * (ax - x), x + 3)
      (d12Of x (2 * (ax - x)) false false) = true := by decide

private lemma supp_d3 : ∀ x ax x' ax' bx' : Fin 5,
    Tbool (x', ax', bx') (2 * (ax - x), x + 2)
      (d12Of x (2 * (ax - x)) false true) = true →
    (x', ax', bx') = (x, ax, ax + 3) := by decide

private lemma entry_d3 : ∀ x ax : Fin 5,
    Tbool (x, ax, ax + 3) (2 * (ax - x), x + 2)
      (d12Of x (2 * (ax - x)) false true) = true := by decide

private lemma supp_d4 : ∀ x ax x' ax' bx' : Fin 5,
    Tbool (x', ax', bx') (2 * (ax - x) + 1, x + 1)
      (d12Of x (2 * (ax - x) + 1) true false) = true →
    (x', ax', bx') = (x, ax, ax + 4) := by decide

private lemma entry_d4 : ∀ x ax : Fin 5,
    Tbool (x, ax, ax + 4) (2 * (ax - x) + 1, x + 1)
      (d12Of x (2 * (ax - x) + 1) true false) = true := by decide

private lemma supp_d0_e1 : ∀ x ax x' ax' bx' : Fin 5,
    Tbool (x', ax', bx') (2 * (ax - x) + 3, x + 1)
      (d12Of x (2 * (ax - x) + 3) false false) = true →
    (x', ax', bx') = (x, ax, ax) ∨ (x', ax', bx') = (x, ax - 1, ax) := by
  decide

private lemma entry_d0_e1 : ∀ x ax : Fin 5,
    Tbool (x, ax, ax) (2 * (ax - x) + 3, x + 1)
      (d12Of x (2 * (ax - x) + 3) false false) = true := by decide

private lemma supp_d0_e2 : ∀ x ax x' ax' bx' : Fin 5,
    Tbool (x', ax', bx') (2 * (ax - x) + 1, x + 2)
      (d12Of x (2 * (ax - x) + 1) true false) = true →
    (x', ax', bx') = (x, ax, ax) ∨ (x', ax', bx') = (x, ax, ax - 1) := by
  decide

private lemma entry_d0_e2 : ∀ x ax : Fin 5,
    Tbool (x, ax, ax) (2 * (ax - x) + 1, x + 2)
      (d12Of x (2 * (ax - x) + 1) true false) = true := by decide

private lemma supp_d2_e1 : ∀ x ax x' ax' bx' : Fin 5,
    Tbool (x', ax', bx') (2 * (ax - x), x + 2)
      (d12Of x (2 * (ax - x)) false false) = true →
    (x', ax', bx') = (x, ax, ax + 2) ∨
    (x', ax', bx') = (x, ax, ax + 1) := by decide

private lemma entry_d2_e1 : ∀ x ax : Fin 5,
    Tbool (x, ax, ax + 2) (2 * (ax - x), x + 2)
      (d12Of x (2 * (ax - x)) false false) = true := by decide

private lemma supp_d2_e2 : ∀ x ax x' ax' bx' : Fin 5,
    Tbool (x', ax', bx') (2 * (ax - x) + 3, x + 1)
      (d12Of x (2 * (ax - x) + 3) false true) = true →
    (x', ax', bx') = (x, ax, ax + 2) ∨
    (x', ax', bx') = (x, ax - 1, ax + 2) := by decide

private lemma entry_d2_e2 : ∀ x ax : Fin 5,
    Tbool (x, ax, ax + 2) (2 * (ax - x) + 3, x + 1)
      (d12Of x (2 * (ax - x) + 3) false true) = true := by decide

private lemma supp_core_d3 : ∀ x ax s x' ax' bx' : Fin 5,
    Tbool (x', ax', bx') (2 * (ax - x), s)
      (d12Of x (2 * (ax - x)) false true) = true →
    (x', ax', bx') = (x, ax, ax + 3) ∨
    (x', ax', bx') = (x, ax + 1, ax + 3) := by decide

private lemma entry_core_d3 : ∀ x ax s : Fin 5,
    Tbool (x, ax, ax + 3) (2 * (ax - x), s)
      (d12Of x (2 * (ax - x)) false true) = true := by decide

private lemma supp_core_d4 : ∀ x ax s x' ax' bx' : Fin 5,
    Tbool (x', ax', bx') (2 * (ax - x) + 1, s)
      (d12Of x (2 * (ax - x) + 1) true false) = true →
    (x', ax', bx') = (x, ax, ax + 4) ∨
    (x', ax', bx') = (x, ax, ax) := by decide

private lemma entry_core_d4 : ∀ x ax s : Fin 5,
    Tbool (x, ax, ax + 4) (2 * (ax - x) + 1, s)
      (d12Of x (2 * (ax - x) + 1) true false) = true := by decide


private lemma fin5_ne1 : ∀ a b : Fin 5, 2 * (a - b) + 1 ≠ 2 * (a - b) := by decide
private lemma fin5_ne2 : ∀ a b : Fin 5, 2 * (a - b) + 1 ≠ 2 * (a - b) + 3 := by decide
private lemma fin5_ne3 : ∀ a b : Fin 5, 2 * (a - b) + 3 ≠ 2 * (a - b) := by decide
private lemma delta_a_sub_a_sub1 : ∀ a : Fin 5, a - (a - 1) = 1 := by decide
private lemma delta_add1 : ∀ a : Fin 5, (a + 1) - a = 1 := by decide
private lemma delta_sub1 : ∀ a : Fin 5, (a - 1) - a = 4 := by decide
private lemma delta_d3other : ∀ a : Fin 5, (a + 2) - (a - 1) = 3 := by decide
private lemma delta_core3 : ∀ a : Fin 5, (a + 3) - (a + 1) = 2 := by decide
private lemma delta_self : ∀ a : Fin 5, a - a = 0 := by decide
private lemma fin5_shift : ∀ a b : Fin 5,
    2 * (a - 1 - b) = 2 * (a - b) + 3 := by decide

/-- Kernel peeling: every non-core coefficient vanishes, and core
coefficients are constant along the diagonal slice.  The pivot in
each `δ = bx - ax` class is a singleton (or two-point) support row
of the restricted tensor; the opposite side is empty by the
Y-row mismatch, except in the core case where the extra support
point lies in an already-killed class. -/
private lemma kernel_peel {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5) → F}
    (hlam : ∀ a1 a2 c,
      (∑ bp, lam (a1, bp) * Tval F bp a2 c) =
        ∑ bp, lam (a2, bp) * Tval F bp a1 c) :
    (∀ a bp, ¬ coreCol a bp → lam (a, bp) = 0) ∧
    (∀ y t bp, coreCol (y, t) bp → lam ((y, t), bp) = lam ((y, 4), bp)) := by
  -- Stage 1: δ = 1, and non-core δ = 3, 4.
  have stage1_d1 : ∀ (a : Fin 5 × Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
      bp.2.2 - bp.2.1 = 1 → lam (a, bp) = 0 := by
    intro ⟨y, t⟩ ⟨x, ax, bx⟩ hδ
    have hbx : bx = ax + 1 := by rw [← hδ]; abel
    subst hbx
    by_cases hy : y = 2 * (ax - x) + 1
    · refine pivot_zero hlam (a2 := (2 * (ax - x), x + 3))
        (c := d12Of x (2 * (ax - x)) false false) (entry_d1_minus x ax) ?_ ?_
      · intro bp' hne hb
        obtain ⟨x', ax', bx'⟩ := bp'
        exact absurd (supp_d1_minus x ax x' ax' bx' hb) hne
      · intro bp' hb
        obtain ⟨-, hy', -, -⟩ := Tbool_forces hb
        rw [hy] at hy'
        exact (fin5_ne1 ax x hy').elim
    · refine pivot_zero hlam (a2 := (2 * (ax - x) + 1, 0))
        (c := d12Of x (2 * (ax - x) + 1) true true) (entry_d1_plus x ax) ?_ ?_
      · intro bp' hne hb
        obtain ⟨x', ax', bx'⟩ := bp'
        exact absurd (supp_d1_plus x ax x' ax' bx' hb) hne
      · intro bp' hb
        obtain ⟨-, hy', -, -⟩ := Tbool_forces hb
        exact absurd hy' hy
  have stage1_d3 : ∀ (a : Fin 5 × Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
      bp.2.2 - bp.2.1 = 3 → a.1 ≠ 2 * (bp.2.1 - bp.1) →
      lam (a, bp) = 0 := by
    intro ⟨y, t⟩ ⟨x, ax, bx⟩ hδ hy
    have hbx : bx = ax + 3 := by rw [← hδ]; abel
    subst hbx
    refine pivot_zero hlam (a2 := (2 * (ax - x), x + 2))
      (c := d12Of x (2 * (ax - x)) false true) (entry_d3 x ax) ?_ ?_
    · intro bp' hne hb
      obtain ⟨x', ax', bx'⟩ := bp'
      exact absurd (supp_d3 x ax x' ax' bx' hb) hne
    · intro bp' hb
      obtain ⟨-, hy', -, -⟩ := Tbool_forces hb
      exact absurd hy' hy
  have stage1_d4 : ∀ (a : Fin 5 × Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
      bp.2.2 - bp.2.1 = 4 → a.1 ≠ 2 * (bp.2.1 - bp.1) + 1 →
      lam (a, bp) = 0 := by
    intro ⟨y, t⟩ ⟨x, ax, bx⟩ hδ hy
    have hbx : bx = ax + 4 := by rw [← hδ]; abel
    subst hbx
    refine pivot_zero hlam (a2 := (2 * (ax - x) + 1, x + 1))
      (c := d12Of x (2 * (ax - x) + 1) true false) (entry_d4 x ax) ?_ ?_
    · intro bp' hne hb
      obtain ⟨x', ax', bx'⟩ := bp'
      exact absurd (supp_d4 x ax x' ax' bx' hb) hne
    · intro bp' hb
      obtain ⟨-, hy', -, -⟩ := Tbool_forces hb
      exact absurd hy' hy
  -- Stage 2a: δ = 0.
  have stage_d0 : ∀ (a : Fin 5 × Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
      bp.2.2 - bp.2.1 = 0 → lam (a, bp) = 0 := by
    intro ⟨y, t⟩ ⟨x, ax, bx⟩ hδ
    have hbx : bx = ax := sub_eq_zero.mp hδ
    subst bx
    by_cases hy : y = 2 * (ax - x) + 1
    · refine pivot_zero hlam (a2 := (2 * (ax - x) + 3, x + 1))
        (c := d12Of x (2 * (ax - x) + 3) false false)
        (entry_d0_e1 x ax) ?_ ?_
      · intro bp' hne hb
        obtain ⟨x', ax', bx'⟩ := bp'
        rcases supp_d0_e1 x ax x' ax' bx' hb with h | h
        · exact absurd h hne
        · rw [h]
          exact stage1_d1 _ _ (delta_a_sub_a_sub1 ax)
      · intro bp' hb
        obtain ⟨-, hy', -, -⟩ := Tbool_forces hb
        rw [hy] at hy'
        exact (fin5_ne2 ax x hy').elim
    · refine pivot_zero hlam (a2 := (2 * (ax - x) + 1, x + 2))
        (c := d12Of x (2 * (ax - x) + 1) true false)
        (entry_d0_e2 x ax) ?_ ?_
      · intro bp' hne hb
        obtain ⟨x', ax', bx'⟩ := bp'
        rcases supp_d0_e2 x ax x' ax' bx' hb with h | h
        · exact absurd h hne
        · rw [h]
          exact stage1_d4 _ _ (delta_sub1 ax) (by
            simp only []
            exact hy)
      · intro bp' hb
        obtain ⟨-, hy', -, -⟩ := Tbool_forces hb
        exact absurd hy' hy
  -- Stage 2b: δ = 2.
  have stage_d2 : ∀ (a : Fin 5 × Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
      bp.2.2 - bp.2.1 = 2 → lam (a, bp) = 0 := by
    intro ⟨y, t⟩ ⟨x, ax, bx⟩ hδ
    have hbx : bx = ax + 2 := by rw [← hδ]; abel
    subst hbx
    by_cases hy : y = 2 * (ax - x) + 3
    · refine pivot_zero hlam (a2 := (2 * (ax - x), x + 2))
        (c := d12Of x (2 * (ax - x)) false false)
        (entry_d2_e1 x ax) ?_ ?_
      · intro bp' hne hb
        obtain ⟨x', ax', bx'⟩ := bp'
        rcases supp_d2_e1 x ax x' ax' bx' hb with h | h
        · exact absurd h hne
        · rw [h]
          exact stage1_d1 _ _ (delta_add1 ax)
      · intro bp' hb
        obtain ⟨-, hy', -, -⟩ := Tbool_forces hb
        rw [hy] at hy'
        exact (fin5_ne3 ax x hy').elim
    · refine pivot_zero hlam (a2 := (2 * (ax - x) + 3, x + 1))
        (c := d12Of x (2 * (ax - x) + 3) false true)
        (entry_d2_e2 x ax) ?_ ?_
      · intro bp' hne hb
        obtain ⟨x', ax', bx'⟩ := bp'
        rcases supp_d2_e2 x ax x' ax' bx' hb with h | h
        · exact absurd h hne
        · rw [h]
          refine stage1_d3 _ _ (delta_d3other ax) ?_
          intro hcon
          apply hy
          have : 2 * (ax - 1 - x) = 2 * (ax - x) + 3 := fin5_shift ax x
          rw [this] at hcon
          exact hcon
      · intro bp' hb
        obtain ⟨-, hy', -, -⟩ := Tbool_forces hb
        exact absurd hy' hy
  constructor
  · intro a bp hcore
    have hδ : bp.2.2 - bp.2.1 = 0 ∨ bp.2.2 - bp.2.1 = 1 ∨
        bp.2.2 - bp.2.1 = 2 ∨ bp.2.2 - bp.2.1 = 3 ∨
        bp.2.2 - bp.2.1 = 4 := by
      generalize bp.2.2 - bp.2.1 = d
      revert d; decide
    rcases hδ with h | h | h | h | h
    · exact stage_d0 a bp h
    · exact stage1_d1 a bp h
    · exact stage_d2 a bp h
    · refine stage1_d3 a bp h ?_
      intro hy
      exact hcore (Or.inl ⟨h, hy⟩)
    · refine stage1_d4 a bp h ?_
      intro hy
      exact hcore (Or.inr ⟨h, hy⟩)
  · intro y t ⟨x, ax, bx⟩ hcore
    rcases hcore with ⟨hδ, hy⟩ | ⟨hδ, hy⟩
    · have hbx : bx = ax + 3 := by rw [← hδ]; abel
      subst hbx hy
      refine pivot_eq hlam (a1 := (2 * (ax - x), t))
        (a2 := (2 * (ax - x), 4))
        (c := d12Of x (2 * (ax - x)) false true)
        (entry_core_d3 x ax t) (entry_core_d3 x ax 4) ?_ ?_
      · intro bp' hne hb
        obtain ⟨x', ax', bx'⟩ := bp'
        rcases supp_core_d3 x ax 4 x' ax' bx' hb with h | h
        · exact absurd h hne
        · rw [h]
          exact stage_d2 _ _ (delta_core3 ax)
      · intro bp' hne hb
        obtain ⟨x', ax', bx'⟩ := bp'
        rcases supp_core_d3 x ax t x' ax' bx' hb with h | h
        · exact absurd h hne
        · rw [h]
          exact stage_d2 _ _ (delta_core3 ax)
    · have hbx : bx = ax + 4 := by rw [← hδ]; abel
      subst hbx hy
      refine pivot_eq hlam (a1 := (2 * (ax - x) + 1, t))
        (a2 := (2 * (ax - x) + 1, 4))
        (c := d12Of x (2 * (ax - x) + 1) true false)
        (entry_core_d4 x ax t) (entry_core_d4 x ax 4) ?_ ?_
      · intro bp' hne hb
        obtain ⟨x', ax', bx'⟩ := bp'
        rcases supp_core_d4 x ax 4 x' ax' bx' hb with h | h
        · exact absurd h hne
        · rw [h]
          exact stage_d0 _ _ (delta_self ax)
      · intro bp' hne hb
        obtain ⟨x', ax', bx'⟩ := bp'
        rcases supp_core_d4 x ax t x' ax' bx' hb with h | h
        · exact absurd h hne
        · rw [h]
          exact stage_d0 _ _ (delta_self ax)


/-! ## Koszul dimension count: rank at least 3075, each term at most 24 -/

private def koszulMap (F : Type*) [Field F] :
    ((Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5) → F) →ₗ[F]
      ((Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 64 × Fin 64) → F) where
  toFun lam := fun p =>
    (∑ bp, lam (p.1, bp) * Tval F bp p.2.1 p.2.2) -
      ∑ bp, lam (p.2.1, bp) * Tval F bp p.1 p.2.2
  map_add' lam1 lam2 := by
    funext p
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c lam := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun bp _ => by ring

private lemma ker_equation {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5) → F}
    (h : lam ∈ LinearMap.ker (koszulMap F)) :
    ∀ a1 a2 c,
      (∑ bp, lam (a1, bp) * Tval F bp a2 c) =
        ∑ bp, lam (a2, bp) * Tval F bp a1 c := by
  intro a1 a2 c
  have h0 := LinearMap.mem_ker.mp h
  have := congrFun h0 (a1, a2, c)
  simp only [koszulMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
  exact sub_eq_zero.mp this

/-- The 50 surviving core parameters, indexed by `(y, side, x)`. -/
private def coreParamMap (F : Type*) [Field F] :
    ((Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5) → F) →ₗ[F]
      (Fin 5 × Fin 2 × Fin 5 → F) where
  toFun lam := fun p =>
    if p.2.1 = 0 then lam ((p.1, 4), (p.2.2, p.2.2 + 3 * p.1,
      p.2.2 + 3 * p.1 + 3))
    else lam ((p.1, 4), (p.2.2, p.2.2 + 3 * p.1 + 2,
      p.2.2 + 3 * p.1 + 1))
  map_add' lam1 lam2 := by
    funext p
    by_cases hp : p.2.1 = 0 <;> simp [hp]
  map_smul' c lam := by
    funext p
    by_cases hp : p.2.1 = 0 <;> simp [hp]


private lemma core3_delta : ∀ x y : Fin 5,
    (x + 3 * y + 3) - (x + 3 * y) = 3 := by decide
private lemma core3_y : ∀ x y : Fin 5, y = 2 * (x + 3 * y - x) := by decide
private lemma core4_delta : ∀ x y : Fin 5,
    (x + 3 * y + 1) - (x + 3 * y + 2) = 4 := by decide
private lemma core4_y : ∀ x y : Fin 5,
    y = 2 * (x + 3 * y + 2 - x) + 1 := by decide

private lemma finrank_ker_le (F : Type*) [Field F] :
    Module.finrank F (LinearMap.ker (koszulMap F)) ≤ 50 := by
  have hinj : Function.Injective
      ((coreParamMap F).comp (LinearMap.ker (koszulMap F)).subtype) := by
    intro u v huv
    apply Subtype.ext
    funext ⟨a, bp⟩
    obtain ⟨hzero_u, hcore_u⟩ := kernel_peel (ker_equation u.2)
    obtain ⟨hzero_v, hcore_v⟩ := kernel_peel (ker_equation v.2)
    by_cases hcore : coreCol a bp
    · obtain ⟨y, t⟩ := a
      obtain ⟨x, ax, bx⟩ := bp
      rcases hcore with ⟨hδ, hy⟩ | ⟨hδ, hy⟩
      · dsimp only at hδ hy
        have hax : ax = x + 3 * y := by
          rw [hy]
          have h : ∀ a b : Fin 5, a = b + 3 * (2 * (a - b)) := by decide
          exact h ax x
        have hbx : bx = x + 3 * y + 3 := by
          have h1 : bx = ax + 3 := by rw [← hδ]; abel
          rw [h1, hax]
        subst hax hbx
        rw [hcore_u y t _ (Or.inl ⟨core3_delta x y, core3_y x y⟩),
          hcore_v y t _ (Or.inl ⟨core3_delta x y, core3_y x y⟩)]
        have h := congrFun huv (y, 0, x)
        simp only [LinearMap.comp_apply, Submodule.subtype_apply,
          coreParamMap, LinearMap.coe_mk, AddHom.coe_mk] at h
        change u.1 ((y, 4), (x, x + 3 * y, x + 3 * y + 3)) =
          v.1 ((y, 4), (x, x + 3 * y, x + 3 * y + 3)) at h
        exact h
      · dsimp only at hδ hy
        have hax : ax = x + 3 * y + 2 := by
          rw [hy]
          have h : ∀ a b : Fin 5,
              a = b + 3 * (2 * (a - b) + 1) + 2 := by decide
          exact h ax x
        have hbx : bx = x + 3 * y + 1 := by
          have h1 : bx = ax + 4 := by rw [← hδ]; abel
          rw [h1, hax]
          have h : ∀ a b : Fin 5,
              a + 3 * b + 2 + 4 = a + 3 * b + 1 := by decide
          exact h x y
        subst hax hbx
        rw [hcore_u y t _ (Or.inr ⟨core4_delta x y, core4_y x y⟩),
          hcore_v y t _ (Or.inr ⟨core4_delta x y, core4_y x y⟩)]
        have h := congrFun huv (y, 1, x)
        simp only [LinearMap.comp_apply, Submodule.subtype_apply,
          coreParamMap, LinearMap.coe_mk, AddHom.coe_mk] at h
        change u.1 ((y, 4), (x, x + 3 * y + 2, x + 3 * y + 1)) =
          v.1 ((y, 4), (x, x + 3 * y + 2, x + 3 * y + 1)) at h
        exact h
    · rw [hzero_u a bp hcore, hzero_v a bp hcore]
  calc Module.finrank F (LinearMap.ker (koszulMap F))
      ≤ Module.finrank F (Fin 5 × Fin 2 × Fin 5 → F) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = 50 := by simp [Module.finrank_pi]

private lemma finrank_range_le_of_cp {F : Type*} [Field F] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → F)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → F)
    (hcp : ∀ X Y Z, Wpair F X Y Z = ∑ t, f t X * g t Y * h t Z) :
    Module.finrank F (LinearMap.range (koszulMap F)) ≤ 24 * r := by
  classical
  -- Restricted factors on the diagonal slice.
  set G : Fin r → (Fin 5 × Fin 5) → F :=
    fun t a => g t (a.1, a.2, a.2) with hG
  set H : Fin r → (Fin 64 × Fin 64) → F :=
    fun t c => h t (0, -c.1, -c.2) with hH
  have hT : ∀ bp a c, Tval F bp a c =
      ∑ t, f t bp * G t a * H t c := by
    intro bp a c
    have h1 := hcp bp (a.1, a.2, a.2) (0, -c.1, -c.2)
    rw [Wpair_eq] at h1
    simp only [zero_sub, neg_neg] at h1
    rw [← h1]
    rfl
  -- Wedge vectors, one per term and slice point.
  set v : Fin r → (Fin 5 × Fin 5) →
      ((Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 64 × Fin 64) → F) :=
    fun t a p =>
      ((if a = p.1 then (1 : F) else 0) * G t p.2.1 -
        (if a = p.2.1 then 1 else 0) * G t p.1) * H t p.2.2 with hv
  -- A distinguished slice point per term where `G t` may be nonzero.
  set a0 : Fin r → (Fin 5 × Fin 5) := fun t =>
    if hex : ∃ a, G t a ≠ 0 then Classical.choose hex else (0, 0) with ha0
  have ha0_spec : ∀ t, G t (a0 t) ≠ 0 ∨ ∀ a, G t a = 0 := by
    intro t
    by_cases hex : ∃ a, G t a ≠ 0
    · left
      have : a0 t = Classical.choose hex := dif_pos hex
      rw [this]
      exact Classical.choose_spec hex
    · right
      intro a
      by_contra hne
      exact hex ⟨a, hne⟩
  -- The spanning set: wedge vectors away from the distinguished point.
  set S : Set ((Fin 5 × Fin 5) × (Fin 5 × Fin 5) ×
      (Fin 64 × Fin 64) → F) :=
    Set.range (fun p : Fin r × Fin 24 =>
      v p.1 ((Fintype.equivFinOfCardEq (α := {a : Fin 5 × Fin 5 //
        a ≠ a0 p.1}) (by simp [Fintype.card_subtype_compl])).symm p.2).1)
    with hS
  have hv_mem : ∀ t a, v t a ∈ Submodule.span F S := by
    intro t a
    by_cases ha : a = a0 t
    · subst ha
      rcases ha0_spec t with hne | hall
      · -- Relation `∑ a, G t a • v t a = 0` solves for `v t (a0 t)`.
        have hrel : (∑ a, G t a • v t a) = 0 := by
          funext ⟨a1, a2, c⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv,
            Pi.zero_apply, ← Finset.sum_mul]
          rw [Finset.sum_congr rfl (g := fun a =>
            G t a * ((if a = a1 then (1 : F) else 0) * G t a2) * H t c -
              G t a * ((if a = a2 then (1 : F) else 0) * G t a1) * H t c)
            (fun a _ => by ring), Finset.sum_sub_distrib,
            Finset.sum_eq_single a1, Finset.sum_eq_single a2]
          · simp only [if_true, mul_one, one_mul]; ring
          · intro b _ hb; simp [hb]
          · intro hmem; exact absurd (Finset.mem_univ a2) hmem
          · intro b _ hb; simp [hb]
          · intro hmem; exact absurd (Finset.mem_univ a1) hmem
        have hmem : (∑ a ∈ Finset.univ \ {a0 t}, G t a • v t a) ∈
            Submodule.span F S := by
          refine Submodule.sum_mem _ fun a ha => ?_
          refine Submodule.smul_mem _ _ ?_
          have hane : a ≠ a0 t := by
            simpa using (Finset.mem_sdiff.mp ha).2
          refine Submodule.subset_span ⟨(t,
            Fintype.equivFinOfCardEq (α := {a : Fin 5 × Fin 5 //
              a ≠ a0 t}) (by simp [Fintype.card_subtype_compl])
              ⟨a, hane⟩), ?_⟩
          simp
        have hsum : G t (a0 t) • v t (a0 t) +
            ∑ a ∈ Finset.univ \ {a0 t}, G t a • v t a = 0 := by
          have h1 := Finset.add_sum_erase Finset.univ
            (fun a => G t a • v t a) (Finset.mem_univ (a0 t))
          rw [hrel] at h1
          rw [Finset.sdiff_singleton_eq_erase]
          exact h1
        have hveq : v t (a0 t) =
            (G t (a0 t))⁻¹ • (-∑ a ∈ Finset.univ \ {a0 t},
              G t a • v t a) := by
          have h2 : G t (a0 t) • v t (a0 t) =
              -∑ a ∈ Finset.univ \ {a0 t}, G t a • v t a :=
            eq_neg_of_add_eq_zero_left hsum
          calc v t (a0 t) = (G t (a0 t))⁻¹ • (G t (a0 t) • v t (a0 t)) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = _ := by rw [h2]
        rw [hveq]
        exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hmem)
      · have hv0 : v t (a0 t) = 0 := by
          funext ⟨a1, a2, c⟩
          simp [hv, hall a1, hall a2]
        rw [hv0]
        exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨(t,
        Fintype.equivFinOfCardEq (α := {a : Fin 5 × Fin 5 //
          a ≠ a0 t}) (by simp [Fintype.card_subtype_compl])
          ⟨a, ha⟩), ?_⟩
      simp
  -- Every Koszul image is a combination of wedge vectors.
  have hrange : LinearMap.range (koszulMap F) ≤ Submodule.span F S := by
    rintro w ⟨lam, rfl⟩
    have hK : koszulMap F lam =
        ∑ t, ∑ a, (∑ bp, lam (a, bp) * f t bp) • v t a := by
      funext ⟨a1, a2, c⟩
      have hL : ∀ (a a' : Fin 5 × Fin 5) (c : Fin 64 × Fin 64),
          (∑ bp, lam (a, bp) * Tval F bp a' c) =
            ∑ t, (∑ bp, lam (a, bp) * f t bp) * G t a' * H t c := by
        intro a a' c
        simp only [hT, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun bp _ => by ring
      have hR : ∀ t, (∑ a, ((∑ bp, lam (a, bp) * f t bp) • v t a)
            (a1, a2, c)) =
          (∑ bp, lam (a1, bp) * f t bp) * G t a2 * H t c -
            (∑ bp, lam (a2, bp) * f t bp) * G t a1 * H t c := by
        intro t
        simp only [Pi.smul_apply, smul_eq_mul, hv]
        rw [Finset.sum_congr rfl (g := fun a =>
            (∑ bp, lam (a, bp) * f t bp) *
                ((if a = a1 then (1 : F) else 0) * G t a2) * H t c -
              (∑ bp, lam (a, bp) * f t bp) *
                ((if a = a2 then (1 : F) else 0) * G t a1) * H t c)
            (fun a _ => by ring),
          Finset.sum_sub_distrib, Finset.sum_eq_single a1,
          Finset.sum_eq_single a2]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ a2) hmem
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ a1) hmem
      simp only [koszulMap, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_apply]
      rw [hL a1 a2 c, hL a2 a1 c, Finset.sum_congr rfl
        (fun t _ => hR t), Finset.sum_sub_distrib]
    rw [hK]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (hv_mem t a)
  calc Module.finrank F (LinearMap.range (koszulMap F))
      ≤ Module.finrank F (Submodule.span F S) :=
        Submodule.finrank_mono hrange
    _ ≤ S.toFinset.card := finrank_span_le_card S
    _ ≤ 24 * r := by
        rw [Set.toFinset_card]
        refine (Fintype.card_range_le _).trans_eq ?_
        simp [Nat.mul_comm]

private lemma lower129_field {F : Type*} [Field F] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → F)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → F)
    (hcp : ∀ X Y Z, Wpair F X Y Z = ∑ t, f t X * g t Y * h t Z) :
    129 ≤ r := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (koszulMap F)
  have hdom : Module.finrank F
      ((Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5) → F) = 3125 := by
    simp [Module.finrank_pi]
  have hker := finrank_ker_le F
  have hrange := finrank_range_le_of_cp f g h hcp
  by_contra hlt
  push_neg at hlt
  have h24 : 24 * r ≤ 24 * 128 :=
    Nat.mul_le_mul_left 24 (by omega)
  omega

private lemma lower129 {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → R)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → R)
    (hcp : ∀ X Y Z, Wpair R X Y Z = ∑ t, f t X * g t Y * h t Z) :
    129 ≤ r := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  letI := hM
  letI := Ideal.Quotient.field M
  set φ := Ideal.Quotient.mk M with hφ
  refine lower129_field (fun t X => φ (f t X)) (fun t Y => φ (g t Y))
    (fun t Z => φ (h t Z)) fun X Y Z => ?_
  have hW : Wpair (R ⧸ M) X Y Z = φ (Wpair R X Y Z) := by
    unfold Wpair
    cases lamBit (X.1 + 1) X.2.1 Y.1 Y.2.1 Z.1 Z.2.1 <;>
    cases lamBit (X.1 + 2) X.2.2 Y.1 Y.2.2 Z.1 Z.2.2 <;> simp
  rw [hW, hcp X Y Z, map_sum]
  refine Finset.sum_congr rfl fun t _ => by
    simp [map_mul]

/-! ## Terminal extension and the common minimum -/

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

private lemma cp_ext_iff {R : Type*} [CommRing R] (r : ℕ) :
    (∃ (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → R)
      (w : Fin r → (Fin 64 × (Fin 64 → R) × (Fin 64 → R)) → R),
      ∀ X Y u, (∑ a : Fin 64, ∑ b : Fin 64,
          Wpair R X Y (u.1, a, b) * u.2.1 a * u.2.2 b) =
        ∑ t, f t X * g t Y * w t u) ↔
    (∃ (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → R)
      (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → R),
      ∀ X Y Z, Wpair R X Y Z = ∑ t, f t X * g t Y * h t Z) := by
  constructor
  · rintro ⟨f, g, w, hcp⟩
    refine ⟨f, g, fun t Z => w t (Z.1,
      fun a => if a = Z.2.1 then 1 else 0,
      fun b => if b = Z.2.2 then 1 else 0), fun X Y Z => ?_⟩
    have hL := hcp X Y (Z.1, fun a => if a = Z.2.1 then (1 : R) else 0,
      fun b => if b = Z.2.2 then (1 : R) else 0)
    rw [Finset.sum_eq_single Z.2.1, Finset.sum_eq_single Z.2.2] at hL
    · simpa using hL
    · intro b _ hb; simp [hb]
    · intro hmem; exact absurd (Finset.mem_univ Z.2.2) hmem
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => by simp [ha]
    · intro hmem; exact absurd (Finset.mem_univ Z.2.1) hmem
  · rintro ⟨f, g, h, hcp⟩
    refine ⟨f, g, fun t u => ∑ a : Fin 64, ∑ b : Fin 64,
      h t (u.1, a, b) * u.2.1 a * u.2.2 b, fun X Y u => ?_⟩
    have hterm : ∀ a b : Fin 64,
        Wpair R X Y (u.1, a, b) * u.2.1 a * u.2.2 b =
          ∑ t, f t X * g t Y * (h t (u.1, a, b) * u.2.1 a * u.2.2 b) := by
      intro a b
      rw [hcp X Y (u.1, a, b), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b _ => hterm a b)),
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]

private lemma sandwich {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ n, 129 ≤ n ∧ n ≤ 225 ∧ ∀ r,
      ((∃ (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → R)
        (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → R),
        ∀ X Y Z, Wpair R X Y Z = ∑ t, f t X * g t Y * h t Z) ↔ n ≤ r) ∧
      ((∃ (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → R)
        (w : Fin r → (Fin 64 × (Fin 64 → R) × (Fin 64 → R)) → R),
        ∀ X Y u, (∑ a : Fin 64, ∑ b : Fin 64,
            Wpair R X Y (u.1, a, b) * u.2.1 a * u.2.2 b) =
          ∑ t, f t X * g t Y * w t u) ↔ n ≤ r) := by
  classical
  let P : ℕ → Prop := fun r =>
    ∃ (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → R)
      (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → R),
      ∀ X Y Z, Wpair R X Y Z = ∑ t, f t X * g t Y * h t Z
  have hex : ∃ r, P r := ⟨225, upper225⟩
  have hpad : ∀ {r : ℕ}, Nat.find hex ≤ r → P r := by
    intro r hle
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
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex upper225, fun r => ⟨?_, ?_⟩⟩
  · obtain ⟨f, g, h, hcp⟩ := Nat.find_spec hex
    exact lower129 f g h hcp
  · constructor
    · intro hPr
      exact Nat.find_min' hex hPr
    · exact hpad
  · rw [cp_ext_iff]
    constructor
    · intro hPr
      exact Nat.find_min' hex hPr
    · exact hpad

/-- The paired chi-lambda wiring tensor of a full Keccak round,
grouped as `X = (x, ax, bx)`, `Y = (y, ay, by)`, `Z = (z, az, bz)`:
the product of the lambda singleton bits at output lanes `x + 1`
and `x + 2`.  In characteristic two it is exactly the quadratic
part of the EthLib `chi ∘ lambda` bit.  Over every nontrivial
commutative ring its coordinate-separable term count has a minimum
`n` with `129 ≤ n ≤ 225`, and the same minimum governs the terminal
extension `K` that sums both input depths against two independent
weight vectors, the paired evaluator form used by Keccak GKR layer
reductions.  This sharpens the lower end of the previously merged
interval `[125, 225]` past the flattening bound 125: restricting to
the diagonal Y-slice `ay = by`, a Koszul flattening has rank at
least 3075 (kernel at most the 50 core parameters, by explicit
pivot peeling in each `bx - ax` class), while each separable term
contributes at most 24.  The exact minimum inside `[129, 225]`
remains open. -/
theorem result (R : Type) [CommRing R] :
    (∀ [CharP R 2] (s : State) (x y : Fin 5) (z : Fin 64),
      cond ((EthLib.Cryptography.Hash.Keccak.chi (lambda s)).bit
          (bitIndex x y z)) (1 : R) 0 =
        cond ((lambda s).bit (bitIndex x y z)) 1 0 +
        cond ((lambda s).bit (bitIndex (x + 2) y z)) 1 0 +
        ∑ ax : Fin 5, ∑ bx : Fin 5, ∑ ay : Fin 5,
        ∑ by_ : Fin 5, ∑ az : Fin 64, ∑ bz : Fin 64,
          (cond (lamBit (x + 1) ax y ay z az) 1 0 *
            cond (lamBit (x + 2) bx y by_ z bz) 1 0) *
            cond (s.bit (bitIndex ax ay az)) 1 0 *
            cond (s.bit (bitIndex bx by_ bz)) 1 0) ∧
    (∀ [Nontrivial R],
      let X := Fin 5 × Fin 5 × Fin 5
      let Z := Fin 64 × Fin 64 × Fin 64
      let W : X → X → Z → R := fun X Y Z =>
        cond (lamBit (X.1 + 1) X.2.1 Y.1 Y.2.1 Z.1 Z.2.1) 1 0 *
        cond (lamBit (X.1 + 2) X.2.2 Y.1 Y.2.2 Z.1 Z.2.2) 1 0
      let K : X → X → (Fin 64 × (Fin 64 → R) × (Fin 64 → R)) → R :=
        fun X Y u => ∑ a : Fin 64, ∑ b : Fin 64,
          W X Y (u.1, a, b) * u.2.1 a * u.2.2 b
      let cp : ∀ {J : Type}, (X → X → J → R) → ℕ → Prop :=
        fun {J} H r => ∃ (f g : Fin r → X → R) (h : Fin r → J → R),
          ∀ x y z, H x y z = ∑ t, f t x * g t y * h t z
      ∃ n, 129 ≤ n ∧ n ≤ 225 ∧ ∀ r, (cp W r ↔ n ≤ r) ∧ (cp K r ↔ n ≤ r)) := by
  refine ⟨fun s x y z => ?_, ?_⟩
  · have h := chi_lambda_identity (R := R) s x y z
    simpa [Wpair, mul_assoc] using h
  · intro _
    exact sandwich

end Contribution

#print axioms Contribution.result
