-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import EthLib.Cryptography.Proofs.Models.KeccakBits
import EthLib.Cryptography.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.Linear
import EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false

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
      fun k1 k2 ↦ by simp only [f', g', h', ite_true]; ring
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

/-! ## Degree-two Koszul flattening: rank at least 35925, each term
at most 276, giving the lower bound 131.

The domain is the alternating space of `lam a b bp` over diagonal
slice points `a b : Fin 5 × Fin 5` and `bp : Fin 5 × Fin 5 × Fin 5`
(dimension `300 * 125 = 37500`).  The Koszul map sends `lam` to the
triple equations
`∑ bp, lam a2 a3 bp * T bp a1 c - ∑ bp, lam a1 a3 bp * T bp a2 c
  + ∑ bp, lam a1 a2 bp * T bp a3 c`.
Its kernel injects into 1575 explicit parameters: writing
`u = ax - x` and `δ = bx - ax` for `bp = (x, ax, bx)`, a coefficient
can survive only in the alive patterns
`δ = 3`: pair contains row `2u`; `δ = 4`: pair contains row
`2u + 1`; `δ = 1`: pair rows `{2u, 2u + 1}`;
`δ = 0`: pair rows `{2u + 1, 2u + 3}` with the row-`2u + 3`
coordinate `t - x ∈ {1, 2}`;
`δ = 2`: pair rows `{2u, 2u + 3}` with the row-`2u` coordinate
`t - x ∈ {1, 2}`.
Alive coefficients collapse to 2000 components (2000 = 650 + 650
for `δ = 3, 4`, 25 for `δ = 1`, 125 + 125 + 125 for the
`δ = 0, 2` classes), and 425 components are determined by a single
further equation each: the 125 mixed `δ = 0/2` components and the
300 non-star diagonal `δ = 3/4` components (star centre `t = x + 1`).
Hence `finrank ker ≤ 1575`, `finrank range ≤ 276 * r`, and
`37500 ≤ 1575 + 276 * r` forces `r ≥ 131`. -/

/-! ## Degree-three Koszul flattening: rank at least 267225, each term
at most 2024, giving the lower bound 133.

The domain is the alternating space of `lam a b c bp` over diagonal
slice points `a b c : Fin 5 × Fin 5` and `bp : Fin 5 × Fin 5 × Fin 5`
(dimension `2300 * 125 = 287500`).  Writing `u = ax - x` and
`δ = bx - ax` for `bp = (x, ax, bx)`, a coefficient can survive only
in the alive patterns (rows relative to `2u`)
`δ = 3`: triple contains row `0`; `δ = 4`: contains row `1`;
`δ = 1`: contains rows `0, 1`;
`δ = 0`: contains rows `1, 3` and (a row-`3` point with
`t - x ∈ {1, 2}` or a row-`4` point);
`δ = 2`: contains rows `0, 3` and (a row-`0` point with
`t - x ∈ {1, 2}` or a row-`1` point).
Alive coefficients collapse under size-two equations to components;
the kernel injects into the 20275 explicit representatives selected
by `repBool` below: all components of size at least four, the star
singletons (`δ = 3` row-`0` point at `t = x + 1`, `δ = 4` row-`1`
point at `t = x + 2`), and the remaining undetermined singletons,
while 15575 components are each determined by a single further
equation whose other components are parameters.  Hence
`finrank ker ≤ 20275`, `finrank range ≤ 2024 * r`, and
`287500 ≤ 20275 + 2024 * r` forces `r ≥ 133`. -/

set_option maxRecDepth 16384

/-- Alternating coefficients on ordered triples of slice points. -/
def altSub (F : Type*) [Field F] :
    Submodule F ((Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5) → (Fin 5 × Fin 5 × Fin 5) → F) where
  carrier := {lam | (∀ a b bp, lam a a b bp = 0) ∧
    (∀ a b c bp, lam b a c bp = -lam a b c bp) ∧
    ∀ a b c bp, lam b c a bp = lam a b c bp}
  add_mem' := by
    rintro lam mu ⟨h1, h2, h2'⟩ ⟨h3, h4, h4'⟩
    exact ⟨fun a b bp => by
        show lam a a b bp + mu a a b bp = 0
        rw [h1, h3, add_zero],
      fun a b c bp => by
        show lam b a c bp + mu b a c bp = -(lam a b c bp + mu a b c bp)
        rw [h2, h4, neg_add],
      fun a b c bp => by
        show lam b c a bp + mu b c a bp = lam a b c bp + mu a b c bp
        rw [h2', h4']⟩
  zero_mem' := ⟨fun a b bp => rfl,
    fun a b c bp => by simp only [Pi.zero_apply, neg_zero],
    fun a b c bp => rfl⟩
  smul_mem' := by
    rintro r lam ⟨h1, h2, h2'⟩
    exact ⟨fun a b bp => by
        show (r • lam) a a b bp = 0
        simp only [Pi.smul_apply, h1, smul_zero],
      fun a b d bp => by
        show (r • lam) b a d bp = -((r • lam) a b d bp)
        simp only [Pi.smul_apply]
        rw [h2, smul_neg],
      fun a b d bp => by
        show (r • lam) b d a bp = (r • lam) a b d bp
        simp only [Pi.smul_apply, h2']⟩

/-- Degree-three Koszul map on alternating coefficients. -/
def koszul3Map (F : Type*) [Field F] :
    ((Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F) →ₗ[F]
      ((Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 5 × Fin 5) ×
        (Fin 5 × Fin 5) × (Fin 64 × Fin 64) → F) where
  toFun lam := fun p =>
    (∑ bp, lam p.2.1 p.2.2.1 p.2.2.2.1 bp * Tval F bp p.1 p.2.2.2.2) -
      (∑ bp, lam p.1 p.2.2.1 p.2.2.2.1 bp * Tval F bp p.2.1 p.2.2.2.2) +
      (∑ bp, lam p.1 p.2.1 p.2.2.2.1 bp * Tval F bp p.2.2.1 p.2.2.2.2) -
      (∑ bp, lam p.1 p.2.1 p.2.2.1 bp * Tval F bp p.2.2.2.1 p.2.2.2.2)
  map_add' lam mu := by
    funext p
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c lam := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sub, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · congr 1 <;> refine Finset.sum_congr rfl fun bp _ => by ring
      · refine Finset.sum_congr rfl fun bp _ => by ring
    · refine Finset.sum_congr rfl fun bp _ => by ring

lemma ker3_equation {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F}
    (h : lam ∈ LinearMap.ker (koszul3Map F)) :
    ∀ a1 a2 a3 a4 c,
      (∑ bp, lam a2 a3 a4 bp * Tval F bp a1 c) -
        (∑ bp, lam a1 a3 a4 bp * Tval F bp a2 c) +
        (∑ bp, lam a1 a2 a4 bp * Tval F bp a3 c) -
        (∑ bp, lam a1 a2 a3 bp * Tval F bp a4 c) = 0 := by
  intro a1 a2 a3 a4 c
  have h0 := LinearMap.mem_ker.mp h
  have := congrFun h0 (a1, a2, a3, a4, c)
  simpa [koszul3Map] using this

/-- Support of the restricted tensor at `c = d12Of x0 y0 b1 b2`:
only slice points in row `y0` contribute, and `bp.1 = x0`. -/
lemma Tbool_row {bp : Fin 5 × Fin 5 × Fin 5} {a : Fin 5 × Fin 5}
    {x0 y0 : Fin 5} {b1 b2 : Bool}
    (h : Tbool bp a (d12Of x0 y0 b1 b2) = true) :
    bp.1 = x0 ∧ a.1 = y0 := by
  obtain ⟨h1, h2, -, -⟩ := Tbool_forces h
  exact ⟨h1, h2⟩

/-- One-point support reduction for a Koszul sum. -/
lemma sum_Tval_single {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F}
    {a b c a' : Fin 5 × Fin 5} {cc : Fin 64 × Fin 64}
    {bp0 : Fin 5 × Fin 5 × Fin 5}
    (hentry : Tbool bp0 a' cc = true)
    (hzero : ∀ bp, bp ≠ bp0 → Tbool bp a' cc = true →
      lam a b c bp = 0) :
    (∑ bp, lam a b c bp * Tval F bp a' cc) = lam a b c bp0 := by
  rw [Finset.sum_eq_single bp0]
  · simp [Tval, hentry]
  · intro bp _ hne
    by_cases hb : Tbool bp a' cc = true
    · rw [hzero bp hne hb, zero_mul]
    · simp [Tval, Bool.not_eq_true] at hb ⊢
      rw [hb]; simp
  · intro hmem
    exact absurd (Finset.mem_univ bp0) hmem

/-- Empty support reduction for a Koszul sum. -/
lemma sum_Tval_zero {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F}
    {a b c a' : Fin 5 × Fin 5} {cc : Fin 64 × Fin 64}
    (hzero : ∀ bp, Tbool bp a' cc = true → lam a b c bp = 0) :
    (∑ bp, lam a b c bp * Tval F bp a' cc) = 0 := by
  refine Finset.sum_eq_zero fun bp _ => ?_
  by_cases hb : Tbool bp a' cc = true
  · rw [hzero bp hb, zero_mul]
  · simp [Tval, Bool.not_eq_true] at hb ⊢
    rw [hb]; simp

/-- Two-point support reduction for a Koszul sum. -/
lemma sum_Tval_pair {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F}
    {a b c a' : Fin 5 × Fin 5} {cc : Fin 64 × Fin 64}
    {bp0 bp1 : Fin 5 × Fin 5 × Fin 5}
    (hne : bp0 ≠ bp1)
    (hentry0 : Tbool bp0 a' cc = true)
    (hentry1 : Tbool bp1 a' cc = true)
    (hzero : ∀ bp, bp ≠ bp0 → bp ≠ bp1 → Tbool bp a' cc = true →
      lam a b c bp = 0) :
    (∑ bp, lam a b c bp * Tval F bp a' cc) =
      lam a b c bp0 + lam a b c bp1 := by
  have hsub : (∑ bp ∈ ({bp0, bp1} : Finset (Fin 5 × Fin 5 × Fin 5)),
        lam a b c bp * Tval F bp a' cc) =
      ∑ bp, lam a b c bp * Tval F bp a' cc := by
    refine Finset.sum_subset (Finset.subset_univ _) fun bp _ hb => ?_
    by_cases htb : Tbool bp a' cc = true
    · have h0 : bp ≠ bp0 := fun h => hb (by simp [h])
      have h1 : bp ≠ bp1 := fun h => hb (by simp [h])
      rw [hzero bp h0 h1 htb, zero_mul]
    · simp [Tval, Bool.not_eq_true] at htb ⊢
      rw [htb]; simp
  rw [← hsub, Finset.sum_pair hne]
  simp [Tval, hentry0, hentry1]

/-! ### Support lists for the pivot rows `c = d12Of x y0 b1 b2` -/

lemma supp_pivot_d3 : ∀ (x u t : Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
    Tbool bp (2 * u, t) (d12Of x (2 * u) false true) = true →
    bp = (x, x + u, x + u + 3) ∨
      (bp = (x, x + u + 1, x + u + 3) ∧ t = x + 1) := by decide

lemma entry_pivot_d3 : ∀ (x u t : Fin 5),
    Tbool (x, x + u, x + u + 3) (2 * u, t)
      (d12Of x (2 * u) false true) = true := by decide

lemma supp_pivot_d4 : ∀ (x u t : Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
    Tbool bp (2 * u + 1, t) (d12Of x (2 * u + 1) true false) = true →
    bp = (x, x + u, x + u + 4) ∨
      (bp = (x, x + u, x + u) ∧ t = x + 2) := by decide

lemma entry_pivot_d4 : ∀ (x u t : Fin 5),
    Tbool (x, x + u, x + u + 4) (2 * u + 1, t)
      (d12Of x (2 * u + 1) true false) = true := by decide

lemma supp_pivot_d1a : ∀ (x u t : Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
    Tbool bp (2 * u, t) (d12Of x (2 * u) false false) = true →
    bp = (x, x + u, x + u + 1) ∨
      (bp = (x, x + u + 1, x + u + 1) ∧ t = x + 1) ∨
      (bp = (x, x + u, x + u + 2) ∧ t = x + 2) ∨
      (bp = (x, x + u + 1, x + u + 2) ∧ t = x + 1 ∧ t = x + 2) := by
  decide

lemma entry_pivot_d1a : ∀ (x u t : Fin 5),
    Tbool (x, x + u, x + u + 1) (2 * u, t)
      (d12Of x (2 * u) false false) = true := by decide

lemma supp_pivot_d1b : ∀ (x u t : Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
    Tbool bp (2 * u + 1, t) (d12Of x (2 * u + 1) true true) = true →
    bp = (x, x + u, x + u + 1) := by decide

lemma entry_pivot_d1b : ∀ (x u t : Fin 5),
    Tbool (x, x + u, x + u + 1) (2 * u + 1, t)
      (d12Of x (2 * u + 1) true true) = true := by decide

lemma supp_pivot_d0a : ∀ (x u t : Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
    Tbool bp (2 * u + 3, t) (d12Of x (2 * u + 3) false false) = true →
    bp = (x, x + u - 1, x + u) ∨
      (bp = (x, x + u, x + u) ∧ t = x + 1) ∨
      (bp = (x, x + u - 1, x + u + 1) ∧ t = x + 2) ∨
      (bp = (x, x + u, x + u + 1) ∧ t = x + 1 ∧ t = x + 2) := by
  decide

lemma entry_pivot_d0a : ∀ (x u : Fin 5),
    Tbool (x, x + u, x + u) (2 * u + 3, x + 1)
      (d12Of x (2 * u + 3) false false) = true := by decide

lemma supp_pivot_d0b : ∀ (x u t : Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
    Tbool bp (2 * u + 1, t) (d12Of x (2 * u + 1) true false) = true →
    bp = (x, x + u, x + u + 4) ∨
      (bp = (x, x + u, x + u) ∧ t = x + 2) := by decide

lemma entry_pivot_d0b : ∀ (x u : Fin 5),
    Tbool (x, x + u, x + u) (2 * u + 1, x + 2)
      (d12Of x (2 * u + 1) true false) = true := by decide

lemma supp_pivot_d2b : ∀ (x u t : Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
    Tbool bp (2 * u + 3, t) (d12Of x (2 * u + 3) false true) = true →
    bp = (x, x + u - 1, x + u + 2) ∨
      (bp = (x, x + u, x + u + 2) ∧ t = x + 1) := by decide

lemma entry_pivot_d2b : ∀ (x u : Fin 5),
    Tbool (x, x + u, x + u + 2) (2 * u + 3, x + 1)
      (d12Of x (2 * u + 3) false true) = true := by decide

/-! ### Fin 5 arithmetic helpers (by decide) -/

lemma fin5_two_sub_one : ∀ u : Fin 5, 2 * (u - 1) = 2 * u + 3 := by
  decide
lemma fin5_two_add_one : ∀ u : Fin 5, 2 * (u + 1) = 2 * u + 2 := by
  decide
lemma fin5_add_sub_one : ∀ x u : Fin 5, x + (u - 1) = x + u - 1 := by
  decide
lemma fin5_add_add_one : ∀ x u : Fin 5, x + (u + 1) = x + u + 1 := by
  decide
lemma fin5_add_sub_one_add : ∀ x u : Fin 5,
    x + (u - 1) + 1 = x + u := by decide
lemma fin5_add_sub_one_add3 : ∀ x u : Fin 5,
    x + (u - 1) + 3 = x + u + 2 := by decide
lemma fin5_add_add_one_add2 : ∀ x u : Fin 5,
    x + (u + 1) + 2 = x + u + 3 := by decide
lemma fin5_add_add_one_add1 : ∀ x u : Fin 5,
    x + (u + 1) + 1 = x + u + 2 := by decide
lemma fin5_add1_add2 : ∀ x u : Fin 5, x + u + 1 + 2 = x + u + 3 := by
  decide
lemma fin5_add1_add1 : ∀ x u : Fin 5, x + u + 1 + 1 = x + u + 2 := by
  decide
lemma fin5_two_add_one_add2 : ∀ u : Fin 5, 2 * u + 1 + 2 = 2 * u + 3 := by
  decide
lemma fin5_ne_self_add : ∀ (x : Fin 5) (k : Fin 5), k ≠ 0 → x ≠ x + k := by
  decide

/-! ### Parameter representatives -/

/-- Encoding of slice points as `Fin 25`. -/
def encPt (a : Fin 5 × Fin 5) : Fin 25 :=
  ⟨5 * a.1.val + a.2.val, by
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    omega⟩

lemma encPt_inj : ∀ a b : Fin 5 × Fin 5, encPt a = encPt b → a = b := by
  decide

/-- Unordered triples of slice points. -/
abbrev TripleIdx := {q : (Fin 5 × Fin 5) × (Fin 5 × Fin 5) ×
    (Fin 5 × Fin 5) // encPt q.1 < encPt q.2.1 ∧
    encPt q.2.1 < encPt q.2.2}

lemma tripleIdx_card : Fintype.card TripleIdx = 2300 := by decide

/-- Row counts of the three points, rows relative to `2u`. -/
def repCnt (u : Fin 5) (a b c : Fin 5 × Fin 5) (r : Fin 5) : ℕ :=
  (if a.1 = 2 * u + r then 1 else 0) +
  (if b.1 = 2 * u + r then 1 else 0) +
  (if c.1 = 2 * u + r then 1 else 0)

/-- Existence of a point at relative row `r`, relative coordinate `t`. -/
def repEx (x u : Fin 5) (a b c : Fin 5 × Fin 5) (r t : Fin 5) : Bool :=
  (a.1 = 2 * u + r && a.2 = x + t) ||
  (b.1 = 2 * u + r && b.2 = x + t) ||
  (c.1 = 2 * u + r && c.2 = x + t)

/-- Representative core: depends only on `δ` and the symmetric
statistics `cnt`/`ex`, never on the order of the three points. -/
def repCore (δ : Fin 5) (cnt : Fin 5 → ℕ)
    (ex : Fin 5 → Fin 5 → Bool) : Bool :=
  let alive : Bool :=
    if δ = 3 then decide (1 ≤ cnt 0)
    else if δ = 4 then decide (1 ≤ cnt 1)
    else if δ = 1 then decide (1 ≤ cnt 0 ∧ 1 ≤ cnt 1)
    else if δ = 0 then
      decide (1 ≤ cnt 1 ∧ 1 ≤ cnt 3) && (ex 3 1 || ex 3 2 ||
        decide (1 ≤ cnt 4))
    else if δ = 2 then
      decide (1 ≤ cnt 0 ∧ 1 ≤ cnt 3) && (ex 0 1 || ex 0 2 ||
        decide (1 ≤ cnt 1))
    else false
  alive &&
  if δ = 3 then
    if cnt 0 = 1 then
      ex 0 0 || (ex 0 1 && (ex 2 1 || ex 2 2 ||
        decide (1 ≤ cnt 2 ∧ 1 ≤ cnt 3)))
    else if cnt 0 = 2 then
      ex 0 1 || (decide (cnt 2 = 1) && (ex 2 1 || ex 2 2))
    else decide (cnt 0 = 3)
  else if δ = 4 then
    if cnt 1 = 1 then
      ex 1 0 || (ex 1 2 && decide (1 ≤ cnt 3) &&
        (ex 3 1 || ex 3 2 || decide (1 ≤ cnt 4)))
    else if cnt 1 = 2 then
      ex 1 2 || (decide (cnt 3 = 1) && (ex 3 1 || ex 3 2))
    else decide (cnt 1 = 3)
  else if δ = 1 then
    (decide (cnt 0 = 2 ∧ cnt 1 = 1) && ex 1 0) ||
    (decide (cnt 0 = 1 ∧ cnt 1 = 2) && ex 0 0) ||
    (decide ((cnt 2 = 1 ∨ cnt 4 = 1) ∧ cnt 0 = 1 ∧ cnt 1 = 1) &&
      ex 0 0 && ex 1 0) ||
    (decide (cnt 3 = 1 ∧ cnt 0 = 1 ∧ cnt 1 = 1) && ex 1 0 &&
      (ex 0 0 || ex 0 1 || ex 0 2))
  else if δ = 0 then
    (decide (cnt 1 = 2 ∧ cnt 3 = 1) && ex 3 1) ||
    (decide (cnt 4 = 1 ∧ cnt 1 = 1 ∧ cnt 3 = 1) && ex 1 2 &&
      (ex 3 1 || ex 3 2)) ||
    (decide (cnt 1 = 1 ∧ cnt 4 = 0) && ex 1 2 && ex 3 1)
  else if δ = 2 then
    decide (cnt 3 = 2 ∧ cnt 0 = 1) ||
    (ex 3 1 &&
      ((decide (cnt 0 = 2 ∧ cnt 3 = 1) && ex 0 2) ||
       (decide (cnt 0 = 1 ∧ cnt 1 = 1 ∧ cnt 3 = 1) &&
         (ex 0 1 || ex 0 2)) ||
       (decide ((cnt 2 = 1 ∨ cnt 4 = 1) ∧ cnt 0 = 1 ∧ cnt 3 = 1) &&
         ex 0 2)))
  else false

/-- Representative predicate: selects exactly one coefficient from
each parameter component (size at least four, star singleton, or
undetermined singleton) and none from a determined component.
Rows are relative to `2u`, coordinates `t` relative to `x`, where
`bp = (x, x + u, x + u + δ)`. -/
def repBool (a b c : Fin 5 × Fin 5) (bp : Fin 5 × Fin 5 × Fin 5) :
    Bool :=
  repCore (bp.2.2 - bp.2.1) (repCnt (bp.2.1 - bp.1) a b c)
    (repEx bp.1 (bp.2.1 - bp.1) a b c)

/-- Distinct offsets give distinct rows/coordinates in `Fin 5`.
The simp lemma the det callers were missing. -/
lemma fin5_add_left_ne : ∀ (x i j : Fin 5), i ≠ j → x + i ≠ x + j := by
  decide

/-- Per-`δ` equations for `repCore`: only one branch survives.
Each is `rfl`: the `δ` literal reduces the two if-chains. -/
lemma repCore_three (cnt : Fin 5 → ℕ) (ex : Fin 5 → Fin 5 → Bool) :
    repCore 3 cnt ex = (decide (1 ≤ cnt 0) &&
      (if cnt 0 = 1 then
        ex 0 0 || (ex 0 1 && (ex 2 1 || ex 2 2 ||
          decide (1 ≤ cnt 2 ∧ 1 ≤ cnt 3)))
       else if cnt 0 = 2 then
        ex 0 1 || (decide (cnt 2 = 1) && (ex 2 1 || ex 2 2))
       else decide (cnt 0 = 3))) := rfl

lemma repCore_four (cnt : Fin 5 → ℕ) (ex : Fin 5 → Fin 5 → Bool) :
    repCore 4 cnt ex = (decide (1 ≤ cnt 1) &&
      (if cnt 1 = 1 then
        ex 1 0 || (ex 1 2 && decide (1 ≤ cnt 3) &&
          (ex 3 1 || ex 3 2 || decide (1 ≤ cnt 4)))
       else if cnt 1 = 2 then
        ex 1 2 || (decide (cnt 3 = 1) && (ex 3 1 || ex 3 2))
       else decide (cnt 1 = 3))) := rfl

lemma repCore_one (cnt : Fin 5 → ℕ) (ex : Fin 5 → Fin 5 → Bool) :
    repCore 1 cnt ex = (decide (1 ≤ cnt 0 ∧ 1 ≤ cnt 1) &&
      ((decide (cnt 0 = 2 ∧ cnt 1 = 1) && ex 1 0) ||
       (decide (cnt 0 = 1 ∧ cnt 1 = 2) && ex 0 0) ||
       (decide ((cnt 2 = 1 ∨ cnt 4 = 1) ∧ cnt 0 = 1 ∧ cnt 1 = 1) &&
         ex 0 0 && ex 1 0) ||
       (decide (cnt 3 = 1 ∧ cnt 0 = 1 ∧ cnt 1 = 1) && ex 1 0 &&
         (ex 0 0 || ex 0 1 || ex 0 2)))) := rfl

lemma repCore_zero (cnt : Fin 5 → ℕ) (ex : Fin 5 → Fin 5 → Bool) :
    repCore 0 cnt ex =
      ((decide (1 ≤ cnt 1 ∧ 1 ≤ cnt 3) && (ex 3 1 || ex 3 2 ||
        decide (1 ≤ cnt 4))) &&
      ((decide (cnt 1 = 2 ∧ cnt 3 = 1) && ex 3 1) ||
       (decide (cnt 4 = 1 ∧ cnt 1 = 1 ∧ cnt 3 = 1) && ex 1 2 &&
         (ex 3 1 || ex 3 2)) ||
       (decide (cnt 1 = 1 ∧ cnt 4 = 0) && ex 1 2 && ex 3 1))) := rfl

lemma repCore_two (cnt : Fin 5 → ℕ) (ex : Fin 5 → Fin 5 → Bool) :
    repCore 2 cnt ex =
      ((decide (1 ≤ cnt 0 ∧ 1 ≤ cnt 3) && (ex 0 1 || ex 0 2 ||
        decide (1 ≤ cnt 1))) &&
      (decide (cnt 3 = 2 ∧ cnt 0 = 1) ||
       (ex 3 1 &&
         ((decide (cnt 0 = 2 ∧ cnt 3 = 1) && ex 0 2) ||
          (decide (cnt 0 = 1 ∧ cnt 1 = 1 ∧ cnt 3 = 1) &&
            (ex 0 1 || ex 0 2)) ||
          (decide ((cnt 2 = 1 ∨ cnt 4 = 1) ∧ cnt 0 = 1 ∧ cnt 3 = 1) &&
            ex 0 2))))) := rfl

lemma repBool_d3 (x u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repBool a b c (x, x + u, x + u + 3) =
      (decide (1 ≤ repCnt u a b c 0) &&
        (if repCnt u a b c 0 = 1 then
          repEx x u a b c 0 0 || (repEx x u a b c 0 1 &&
            (repEx x u a b c 2 1 || repEx x u a b c 2 2 ||
              decide (1 ≤ repCnt u a b c 2 ∧
                1 ≤ repCnt u a b c 3)))
         else if repCnt u a b c 0 = 2 then
          repEx x u a b c 0 1 ||
            (decide (repCnt u a b c 2 = 1) &&
              (repEx x u a b c 2 1 || repEx x u a b c 2 2))
         else decide (repCnt u a b c 0 = 3))) := by
  have hu : (x + u) - x = u := by
    clear * - x u; decide +revert
  have hδ : (x + u + 3) - (x + u) = 3 := by
    clear * - x u; decide +revert
  dsimp only [repBool]
  rw [hu, hδ]
  exact repCore_three _ _

lemma repBool_d4 (x u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repBool a b c (x, x + u, x + u + 4) =
      (decide (1 ≤ repCnt u a b c 1) &&
        (if repCnt u a b c 1 = 1 then
          repEx x u a b c 1 0 || (repEx x u a b c 1 2 &&
            decide (1 ≤ repCnt u a b c 3) &&
            (repEx x u a b c 3 1 || repEx x u a b c 3 2 ||
              decide (1 ≤ repCnt u a b c 4)))
         else if repCnt u a b c 1 = 2 then
          repEx x u a b c 1 2 ||
            (decide (repCnt u a b c 3 = 1) &&
              (repEx x u a b c 3 1 || repEx x u a b c 3 2))
         else decide (repCnt u a b c 1 = 3))) := by
  have hu : (x + u) - x = u := by
    clear * - x u; decide +revert
  have hδ : (x + u + 4) - (x + u) = 4 := by
    clear * - x u; decide +revert
  dsimp only [repBool]
  rw [hu, hδ]
  exact repCore_four _ _

lemma repBool_d1 (x u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repBool a b c (x, x + u, x + u + 1) =
      (decide (1 ≤ repCnt u a b c 0 ∧ 1 ≤ repCnt u a b c 1) &&
        ((decide (repCnt u a b c 0 = 2 ∧ repCnt u a b c 1 = 1) &&
            repEx x u a b c 1 0) ||
         (decide (repCnt u a b c 0 = 1 ∧ repCnt u a b c 1 = 2) &&
            repEx x u a b c 0 0) ||
         (decide ((repCnt u a b c 2 = 1 ∨ repCnt u a b c 4 = 1) ∧
              repCnt u a b c 0 = 1 ∧ repCnt u a b c 1 = 1) &&
            repEx x u a b c 0 0 && repEx x u a b c 1 0) ||
         (decide (repCnt u a b c 3 = 1 ∧ repCnt u a b c 0 = 1 ∧
              repCnt u a b c 1 = 1) && repEx x u a b c 1 0 &&
            (repEx x u a b c 0 0 || repEx x u a b c 0 1 ||
              repEx x u a b c 0 2)))) := by
  have hu : (x + u) - x = u := by
    clear * - x u; decide +revert
  have hδ : (x + u + 1) - (x + u) = 1 := by
    clear * - x u; decide +revert
  dsimp only [repBool]
  rw [hu, hδ]
  exact repCore_one _ _

lemma repBool_d0 (x u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repBool a b c (x, x + u, x + u) =
      ((decide (1 ≤ repCnt u a b c 1 ∧ 1 ≤ repCnt u a b c 3) &&
        (repEx x u a b c 3 1 || repEx x u a b c 3 2 ||
          decide (1 ≤ repCnt u a b c 4))) &&
      ((decide (repCnt u a b c 1 = 2 ∧ repCnt u a b c 3 = 1) &&
          repEx x u a b c 3 1) ||
       (decide (repCnt u a b c 4 = 1 ∧ repCnt u a b c 1 = 1 ∧
            repCnt u a b c 3 = 1) && repEx x u a b c 1 2 &&
          (repEx x u a b c 3 1 || repEx x u a b c 3 2)) ||
       (decide (repCnt u a b c 1 = 1 ∧ repCnt u a b c 4 = 0) &&
          repEx x u a b c 1 2 && repEx x u a b c 3 1))) := by
  have hu : (x + u) - x = u := by
    clear * - x u; decide +revert
  have hδ : (x + u) - (x + u) = 0 := by
    clear * - x u; decide +revert
  dsimp only [repBool]
  rw [hu, hδ]
  exact repCore_zero _ _

lemma repBool_d2 (x u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repBool a b c (x, x + u, x + u + 2) =
      ((decide (1 ≤ repCnt u a b c 0 ∧ 1 ≤ repCnt u a b c 3) &&
        (repEx x u a b c 0 1 || repEx x u a b c 0 2 ||
          decide (1 ≤ repCnt u a b c 1))) &&
      (decide (repCnt u a b c 3 = 2 ∧ repCnt u a b c 0 = 1) ||
       (repEx x u a b c 3 1 &&
         ((decide (repCnt u a b c 0 = 2 ∧ repCnt u a b c 3 = 1) &&
              repEx x u a b c 0 2) ||
          (decide (repCnt u a b c 0 = 1 ∧ repCnt u a b c 1 = 1 ∧
              repCnt u a b c 3 = 1) &&
            (repEx x u a b c 0 1 || repEx x u a b c 0 2)) ||
          (decide ((repCnt u a b c 2 = 1 ∨ repCnt u a b c 4 = 1) ∧
                repCnt u a b c 0 = 1 ∧ repCnt u a b c 3 = 1) &&
              repEx x u a b c 0 2))))) := by
  have hu : (x + u) - x = u := by
    clear * - x u; decide +revert
  have hδ : (x + u + 2) - (x + u) = 2 := by
    clear * - x u; decide +revert
  dsimp only [repBool]
  rw [hu, hδ]
  exact repCore_two _ _

lemma repCnt_swap12 (u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repCnt u b a c = repCnt u a b c := by
  funext r
  unfold repCnt
  split_ifs <;> omega

lemma repCnt_swap23 (u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repCnt u a c b = repCnt u a b c := by
  funext r
  unfold repCnt
  split_ifs <;> omega

lemma repEx_swap12 (x u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repEx x u b a c = repEx x u a b c := by
  funext r t
  unfold repEx
  generalize h1 : (a.1 = 2 * u + r && a.2 = x + t) = p
  generalize h2 : (b.1 = 2 * u + r && b.2 = x + t) = q
  generalize h3 : (c.1 = 2 * u + r && c.2 = x + t) = s
  cases p <;> cases q <;> cases s <;> rfl

lemma repEx_swap23 (x u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repEx x u a c b = repEx x u a b c := by
  funext r t
  unfold repEx
  generalize h1 : (a.1 = 2 * u + r && a.2 = x + t) = p
  generalize h2 : (b.1 = 2 * u + r && b.2 = x + t) = q
  generalize h3 : (c.1 = 2 * u + r && c.2 = x + t) = s
  cases p <;> cases q <;> cases s <;> rfl

/-- Parameter index type: the 20275 representative coefficients. -/
abbrev ParamIdx := {q : TripleIdx × (Fin 5 × Fin 5 × Fin 5) //
  repBool q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 = true}


/-- Restriction of coefficients to the 20275 parameters. -/
def paramMap (F : Type*) [Field F] :
    ((Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F) →ₗ[F] (ParamIdx → F) where
  toFun lam idx :=
    lam idx.1.1.1.1 idx.1.1.1.2.1 idx.1.1.1.2.2 idx.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### Alternating helpers -/

section AltHelpers
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (halt : ∀ a b c bp, lam b a c bp = -lam a b c bp)
  (hcyc : ∀ a b c bp, lam b c a bp = lam a b c bp)

include halt hcyc
lemma lam_swap23 (a b c : Fin 5 × Fin 5) (bp : Fin 5 × Fin 5 × Fin 5) :
    lam a c b bp = -lam a b c bp := by
  rw [← hcyc a c b bp, halt b c a bp, hcyc a b c bp]

include halt hcyc
lemma lam_diag23 (a b : Fin 5 × Fin 5) (bp : Fin 5 × Fin 5 × Fin 5)
    (halt0 : ∀ a b bp, lam a a b bp = 0) :
    lam a b b bp = 0 := by
  rw [← hcyc a b b bp]
  exact halt0 b a bp

end AltHelpers

/-! ### Stage A: `δ = 3, 4, 1` non-alive coefficients vanish -/

section StageA
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (heq : ∀ a1 a2 a3 a4 c,
    (∑ bp, lam a2 a3 a4 bp * Tval F bp a1 c) -
      (∑ bp, lam a1 a3 a4 bp * Tval F bp a2 c) +
      (∑ bp, lam a1 a2 a4 bp * Tval F bp a3 c) -
      (∑ bp, lam a1 a2 a3 bp * Tval F bp a4 c) = 0)

include heq
lemma dead_d3 (x u : Fin 5) {a b c : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u) (hb : b.1 ≠ 2 * u) (hc : c.1 ≠ 2 * u) :
    lam a b c (x, x + u, x + u + 3) = 0 := by
  have h := heq a b c (2 * u, x) (d12Of x (2 * u) false true)
  rw [sum_Tval_zero (a := b) (b := c) (c := (2 * u, x))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := c) (c := (2 * u, x))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_zero (a := a) (b := b) (c := (2 * u, x))
      (fun bp hbp => absurd (Tbool_row hbp).2 hc),
    sum_Tval_single (entry_pivot_d3 x u x) (fun bp hne hbp => ?_)] at h
  · simpa using h
  · rcases supp_pivot_d3 x u x bp hbp with rfl | ⟨-, ht⟩
    · exact absurd rfl hne
    · exact absurd ht (by clear * - x; decide +revert)

include heq
lemma dead_d4 (x u : Fin 5) {a b c : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u + 1) (hb : b.1 ≠ 2 * u + 1)
    (hc : c.1 ≠ 2 * u + 1) :
    lam a b c (x, x + u, x + u + 4) = 0 := by
  have h := heq a b c (2 * u + 1, x) (d12Of x (2 * u + 1) true false)
  rw [sum_Tval_zero (a := b) (b := c) (c := (2 * u + 1, x))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := c) (c := (2 * u + 1, x))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_zero (a := a) (b := b) (c := (2 * u + 1, x))
      (fun bp hbp => absurd (Tbool_row hbp).2 hc),
    sum_Tval_single (entry_pivot_d4 x u x) (fun bp hne hbp => ?_)] at h
  · simpa using h
  · rcases supp_pivot_d4 x u x bp hbp with rfl | ⟨-, ht⟩
    · exact absurd rfl hne
    · exact absurd ht (by clear * - x; decide +revert)

include heq
lemma dead_d1 (x u : Fin 5) {a b c : Fin 5 × Fin 5}
    (hrow : (a.1 ≠ 2 * u ∧ b.1 ≠ 2 * u ∧ c.1 ≠ 2 * u) ∨
      (a.1 ≠ 2 * u + 1 ∧ b.1 ≠ 2 * u + 1 ∧ c.1 ≠ 2 * u + 1)) :
    lam a b c (x, x + u, x + u + 1) = 0 := by
  rcases hrow with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have h := heq a b c (2 * u, x) (d12Of x (2 * u) false false)
    rw [sum_Tval_zero (a := b) (b := c) (c := (2 * u, x))
        (fun bp hbp => absurd (Tbool_row hbp).2 ha),
      sum_Tval_zero (a := a) (b := c) (c := (2 * u, x))
        (fun bp hbp => absurd (Tbool_row hbp).2 hb),
      sum_Tval_zero (a := a) (b := b) (c := (2 * u, x))
        (fun bp hbp => absurd (Tbool_row hbp).2 hc),
      sum_Tval_single (entry_pivot_d1a x u x) (fun bp hne hbp => ?_)] at h
    · simpa using h
    · rcases supp_pivot_d1a x u x bp hbp with rfl | ⟨-, ht⟩ |
        ⟨-, ht⟩ | ⟨-, ht, -⟩
      · exact absurd rfl hne
      · exact absurd ht (by clear * - x; decide +revert)
      · exact absurd ht (by clear * - x; decide +revert)
      · exact absurd ht (by clear * - x; decide +revert)
  · have h := heq a b c (2 * u + 1, x) (d12Of x (2 * u + 1) true true)
    rw [sum_Tval_zero (a := b) (b := c) (c := (2 * u + 1, x))
        (fun bp hbp => absurd (Tbool_row hbp).2 ha),
      sum_Tval_zero (a := a) (b := c) (c := (2 * u + 1, x))
        (fun bp hbp => absurd (Tbool_row hbp).2 hb),
      sum_Tval_zero (a := a) (b := b) (c := (2 * u + 1, x))
        (fun bp hbp => absurd (Tbool_row hbp).2 hc),
      sum_Tval_single (entry_pivot_d1b x u x) (fun bp hne hbp => ?_)] at h
    · simpa using h
    · exact absurd (supp_pivot_d1b x u x bp hbp) hne

end StageA

/-! ### Stage B: `δ = 0, 2` non-alive coefficients vanish -/

section StageB
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (heq : ∀ a1 a2 a3 a4 c,
    (∑ bp, lam a2 a3 a4 bp * Tval F bp a1 c) -
      (∑ bp, lam a1 a3 a4 bp * Tval F bp a2 c) +
      (∑ bp, lam a1 a2 a4 bp * Tval F bp a3 c) -
      (∑ bp, lam a1 a2 a3 bp * Tval F bp a4 c) = 0)

include heq
lemma dead_d0_kill1 (x u : Fin 5) {a b c : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u + 3) (hb : b.1 ≠ 2 * u + 3)
    (hc : c.1 ≠ 2 * u + 3) :
    lam a b c (x, x + u, x + u) = 0 := by
  have h := heq a b c (2 * u + 3, x + 1)
    (d12Of x (2 * u + 3) false false)
  rw [sum_Tval_zero (a := b) (b := c) (c := (2 * u + 3, x + 1))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := c) (c := (2 * u + 3, x + 1))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_zero (a := a) (b := b) (c := (2 * u + 3, x + 1))
      (fun bp hbp => absurd (Tbool_row hbp).2 hc),
    sum_Tval_pair (bp0 := (x, x + u, x + u))
      (bp1 := (x, x + u - 1, x + u))
      (by clear * - x u; decide +revert)
      (entry_pivot_d0a x u)
      (by clear * - x u; decide +revert)
      (fun bp h0 h1 hbp => ?_)] at h
  · have hcomp : lam a b c (x, x + u - 1, x + u) = 0 := by
      have e : (2 : Fin 5) * (u - 1) = 2 * u + 3 := by
        clear * - u; decide +revert
      have hkill := dead_d1 heq x (u - 1) (a := a) (b := b) (c := c)
        (Or.inl ⟨fun hcon => ha (e ▸ hcon),
          fun hcon => hb (e ▸ hcon), fun hcon => hc (e ▸ hcon)⟩)
      rwa [fin5_add_sub_one_add x u, fin5_add_sub_one x u] at hkill
    rw [hcomp, add_zero] at h
    simpa using h
  · rcases supp_pivot_d0a x u (x + 1) bp hbp with rfl | ⟨rfl, -⟩ |
      ⟨-, ht⟩ | ⟨-, -, ht⟩
    · exact absurd rfl h1
    · exact absurd rfl h0
    · exact absurd ht (by clear * - x; decide +revert)
    · exact absurd ht (by clear * - x; decide +revert)

include heq
lemma dead_d0_kill2 (x u : Fin 5) {a b c : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u + 1) (hb : b.1 ≠ 2 * u + 1)
    (hc : c.1 ≠ 2 * u + 1) :
    lam a b c (x, x + u, x + u) = 0 := by
  have h := heq a b c (2 * u + 1, x + 2)
    (d12Of x (2 * u + 1) true false)
  rw [sum_Tval_zero (a := b) (b := c) (c := (2 * u + 1, x + 2))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := c) (c := (2 * u + 1, x + 2))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_zero (a := a) (b := b) (c := (2 * u + 1, x + 2))
      (fun bp hbp => absurd (Tbool_row hbp).2 hc),
    sum_Tval_pair (bp0 := (x, x + u, x + u))
      (bp1 := (x, x + u, x + u + 4))
      (by clear * - x u; decide +revert)
      (entry_pivot_d0b x u)
      (entry_pivot_d4 x u (x + 2))
      (fun bp h0 h1 hbp => ?_)] at h
  · have hcomp : lam a b c (x, x + u, x + u + 4) = 0 :=
      dead_d4 heq x u ha hb hc
    rw [hcomp, add_zero] at h
    simpa using h
  · rcases supp_pivot_d0b x u (x + 2) bp hbp with rfl | ⟨rfl, -⟩
    · exact absurd rfl h1
    · exact absurd rfl h0

include heq
lemma dead_d0_kill3 (x u : Fin 5) {a b c : Fin 5 × Fin 5}
    (h4a : a.1 ≠ 2 * u + 4) (h4b : b.1 ≠ 2 * u + 4)
    (h4c : c.1 ≠ 2 * u + 4)
    (hbad : ∀ p : Fin 5 × Fin 5, p = a ∨ p = b ∨ p = c →
      p.1 = 2 * u + 3 → p.2 ≠ x + 1 ∧ p.2 ≠ x + 2) :
    lam a b c (x, x + u, x + u) = 0 := by
  -- companion `δ = 1` coefficients vanish: no row `2u + 4`
  have hd1 : ∀ p q r : Fin 5 × Fin 5,
      p.1 ≠ 2 * u + 4 → q.1 ≠ 2 * u + 4 → r.1 ≠ 2 * u + 4 →
      lam p q r (x, x + u - 1, x + u) = 0 := by
    intro p q r hp hq hr
    have e : (2 : Fin 5) * (u - 1) + 1 = 2 * u + 4 := by
      clear * - u; decide +revert
    have hkill := dead_d1 heq x (u - 1) (a := p) (b := q) (c := r)
      (Or.inr ⟨fun hcon => hp (e ▸ hcon),
        fun hcon => hq (e ▸ hcon), fun hcon => hr (e ▸ hcon)⟩)
    rwa [fin5_add_sub_one_add x u, fin5_add_sub_one x u] at hkill
  have hsum : ∀ p q r : Fin 5 × Fin 5,
      q.1 ≠ 2 * u + 4 → r.1 ≠ 2 * u + 4 →
      (p = a ∨ p = b ∨ p = c) →
      (∑ bp, lam q r (2 * u + 3, x + 1) bp *
        Tval F bp p (d12Of x (2 * u + 3) false false)) = 0 := by
    intro p q r hq hr hmem
    by_cases hrow : p.1 = 2 * u + 3
    · obtain ⟨ht1, ht2⟩ := hbad p hmem hrow
      have hp' : p = (2 * u + 3, p.2) := Prod.ext hrow rfl
      rw [hp']
      refine sum_Tval_single (a := q) (b := r)
        (c := (2 * u + 3, x + 1)) (bp0 := (x, x + u - 1, x + u))
        ((by decide : ∀ x u t : Fin 5,
          Tbool (x, x + u - 1, x + u) (2 * u + 3, t)
            (d12Of x (2 * u + 3) false false) = true) x u p.2)
        (fun bp hne hbp => ?_) |>.trans ?_
      · rcases supp_pivot_d0a x u p.2 bp hbp with rfl | ⟨-, ht⟩ |
          ⟨-, ht⟩ | ⟨-, ht, -⟩
        · exact absurd rfl hne
        · exact absurd ht ht1
        · exact absurd ht ht2
        · exact absurd ht ht1
      · exact hd1 q r (2 * u + 3, x + 1) hq hr
          (by clear * - u; decide +revert)
    · exact sum_Tval_zero (fun bp hbp =>
        absurd (Tbool_row hbp).2 hrow)
  have h := heq a b c (2 * u + 3, x + 1)
    (d12Of x (2 * u + 3) false false)
  rw [hsum a b c h4b h4c (Or.inl rfl),
    hsum b a c h4a h4c (Or.inr (Or.inl rfl)),
    hsum c a b h4a h4b (Or.inr (Or.inr rfl)),
    sum_Tval_pair (bp0 := (x, x + u, x + u))
      (bp1 := (x, x + u - 1, x + u))
      (by clear * - x u; decide +revert)
      (entry_pivot_d0a x u)
      (by clear * - x u; decide +revert)
      (fun bp h0 h1 hbp => ?_)] at h
  · rw [hd1 a b c h4a h4b h4c, add_zero] at h
    simpa using h
  · rcases supp_pivot_d0a x u (x + 1) bp hbp with rfl | ⟨rfl, -⟩ |
      ⟨-, ht⟩ | ⟨-, -, ht⟩
    · exact absurd rfl h1
    · exact absurd rfl h0
    · exact absurd ht (by clear * - x; decide +revert)
    · exact absurd ht (by clear * - x; decide +revert)

include heq
lemma dead_d2_kill1 (x u : Fin 5) {a b c : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u) (hb : b.1 ≠ 2 * u) (hc : c.1 ≠ 2 * u) :
    lam a b c (x, x + u, x + u + 2) = 0 := by
  have h := heq a b c (2 * u, x + 2) (d12Of x (2 * u) false false)
  rw [sum_Tval_zero (a := b) (b := c) (c := (2 * u, x + 2))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := c) (c := (2 * u, x + 2))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_zero (a := a) (b := b) (c := (2 * u, x + 2))
      (fun bp hbp => absurd (Tbool_row hbp).2 hc),
    sum_Tval_pair (bp0 := (x, x + u, x + u + 2))
      (bp1 := (x, x + u, x + u + 1))
      (by clear * - x u; decide +revert)
      (by clear * - x u; decide +revert)
      (entry_pivot_d1a x u (x + 2))
      (fun bp h0 h1 hbp => ?_)] at h
  · have hcomp : lam a b c (x, x + u, x + u + 1) = 0 :=
      dead_d1 heq x u (Or.inl ⟨ha, hb, hc⟩)
    rw [hcomp, add_zero] at h
    simpa using h
  · rcases supp_pivot_d1a x u (x + 2) bp hbp with rfl | ⟨-, ht⟩ |
      ⟨rfl, -⟩ | ⟨-, ht, -⟩
    · exact absurd rfl h1
    · exact absurd ht (by clear * - x; decide +revert)
    · exact absurd rfl h0
    · exact absurd ht (by clear * - x; decide +revert)

include heq
lemma dead_d2_kill2 (x u : Fin 5) {a b c : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u + 3) (hb : b.1 ≠ 2 * u + 3)
    (hc : c.1 ≠ 2 * u + 3) :
    lam a b c (x, x + u, x + u + 2) = 0 := by
  have h := heq a b c (2 * u + 3, x + 1)
    (d12Of x (2 * u + 3) false true)
  rw [sum_Tval_zero (a := b) (b := c) (c := (2 * u + 3, x + 1))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := c) (c := (2 * u + 3, x + 1))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_zero (a := a) (b := b) (c := (2 * u + 3, x + 1))
      (fun bp hbp => absurd (Tbool_row hbp).2 hc),
    sum_Tval_pair (bp0 := (x, x + u, x + u + 2))
      (bp1 := (x, x + u - 1, x + u + 2))
      (by clear * - x u; decide +revert)
      (entry_pivot_d2b x u)
      (by clear * - x u; decide +revert)
      (fun bp h0 h1 hbp => ?_)] at h
  · have hcomp : lam a b c (x, x + u - 1, x + u + 2) = 0 := by
      have e : (2 : Fin 5) * (u - 1) = 2 * u + 3 := by
        clear * - u; decide +revert
      have hkill := dead_d3 heq x (u - 1) (a := a) (b := b) (c := c)
        (fun hcon => ha (e ▸ hcon)) (fun hcon => hb (e ▸ hcon))
        (fun hcon => hc (e ▸ hcon))
      have hbp : (x, x + (u - 1), x + (u - 1) + 3) =
          (x, x + u - 1, x + u + 2) := by
        clear * - x u; decide +revert
      rwa [hbp] at hkill
    rw [hcomp, add_zero] at h
    simpa using h
  · rcases supp_pivot_d2b x u (x + 1) bp hbp with rfl | ⟨rfl, -⟩
    · exact absurd rfl h1
    · exact absurd rfl h0

include heq
lemma dead_d2_kill3 (x u : Fin 5) {a b c : Fin 5 × Fin 5}
    (h1a : a.1 ≠ 2 * u + 1) (h1b : b.1 ≠ 2 * u + 1)
    (h1c : c.1 ≠ 2 * u + 1)
    (hbad : ∀ p : Fin 5 × Fin 5, p = a ∨ p = b ∨ p = c →
      p.1 = 2 * u → p.2 ≠ x + 1 ∧ p.2 ≠ x + 2) :
    lam a b c (x, x + u, x + u + 2) = 0 := by
  have hd1 : ∀ p q r : Fin 5 × Fin 5,
      p.1 ≠ 2 * u + 1 → q.1 ≠ 2 * u + 1 → r.1 ≠ 2 * u + 1 →
      lam p q r (x, x + u, x + u + 1) = 0 :=
    fun p q r hp hq hr => dead_d1 heq x u (Or.inr ⟨hp, hq, hr⟩)
  have hsum : ∀ p q r : Fin 5 × Fin 5,
      q.1 ≠ 2 * u + 1 → r.1 ≠ 2 * u + 1 →
      (p = a ∨ p = b ∨ p = c) →
      (∑ bp, lam q r (2 * u, x + 2) bp *
        Tval F bp p (d12Of x (2 * u) false false)) = 0 := by
    intro p q r hq hr hmem
    by_cases hrow : p.1 = 2 * u
    · obtain ⟨ht1, ht2⟩ := hbad p hmem hrow
      have hp' : p = (2 * u, p.2) := Prod.ext hrow rfl
      rw [hp']
      refine (sum_Tval_single (a := q) (b := r) (c := (2 * u, x + 2))
        (bp0 := (x, x + u, x + u + 1))
        (entry_pivot_d1a x u p.2)
        (fun bp hne hbp => ?_)).trans ?_
      · rcases supp_pivot_d1a x u p.2 bp hbp with rfl | ⟨-, ht⟩ |
          ⟨-, ht⟩ | ⟨-, ht, -⟩
        · exact absurd rfl hne
        · exact absurd ht ht1
        · exact absurd ht ht2
        · exact absurd ht ht1
      · exact hd1 q r (2 * u, x + 2) hq hr
          (by clear * - u; decide +revert)
    · exact sum_Tval_zero (fun bp hbp =>
        absurd (Tbool_row hbp).2 hrow)
  have h := heq a b c (2 * u, x + 2) (d12Of x (2 * u) false false)
  rw [hsum a b c h1b h1c (Or.inl rfl),
    hsum b a c h1a h1c (Or.inr (Or.inl rfl)),
    hsum c a b h1a h1b (Or.inr (Or.inr rfl)),
    sum_Tval_pair (bp0 := (x, x + u, x + u + 2))
      (bp1 := (x, x + u, x + u + 1))
      (by clear * - x u; decide +revert)
      (by clear * - x u; decide +revert)
      (entry_pivot_d1a x u (x + 2))
      (fun bp h0 h1 hbp => ?_)] at h
  · rw [hd1 a b c h1a h1b h1c, add_zero] at h
    simpa using h
  · rcases supp_pivot_d1a x u (x + 2) bp hbp with rfl | ⟨-, ht⟩ |
      ⟨rfl, -⟩ | ⟨-, ht, -⟩
    · exact absurd rfl h1
    · exact absurd ht (by clear * - x; decide +revert)
    · exact absurd rfl h0
    · exact absurd ht (by clear * - x; decide +revert)

end StageB

/-! ### Stage C: component equalities -/

section StageC
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (heq : ∀ a1 a2 a3 a4 c,
    (∑ bp, lam a2 a3 a4 bp * Tval F bp a1 c) -
      (∑ bp, lam a1 a3 a4 bp * Tval F bp a2 c) +
      (∑ bp, lam a1 a2 a4 bp * Tval F bp a3 c) -
      (∑ bp, lam a1 a2 a3 bp * Tval F bp a4 c) = 0)

include heq
lemma comp_d3 (x u tc : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u) (h2 : s2.1 ≠ 2 * u)
    (hcomp : tc = x + 1 →
      lam (2 * u, x) s1 s2 (x, x + u + 1, x + u + 3) = 0) :
    lam (2 * u, tc) s1 s2 (x, x + u, x + u + 3) =
      lam (2 * u, x) s1 s2 (x, x + u, x + u + 3) := by
  have h := heq (2 * u, tc) (2 * u, x) s1 s2
    (d12Of x (2 * u) false true)
  have hsum2 : (∑ bp, lam (2 * u, tc) s1 s2 bp *
        Tval F bp (2 * u, x) (d12Of x (2 * u) false true)) =
      lam (2 * u, tc) s1 s2 (x, x + u, x + u + 3) :=
    sum_Tval_single (entry_pivot_d3 x u x) (fun bp hne hbp => by
      rcases supp_pivot_d3 x u x bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht (by clear * - x; decide +revert))
  have hsum3 : (∑ bp, lam (2 * u, tc) (2 * u, x) s2 bp *
        Tval F bp s1 (d12Of x (2 * u) false true)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 h1)
  have hsum4 : (∑ bp, lam (2 * u, tc) (2 * u, x) s1 bp *
        Tval F bp s2 (d12Of x (2 * u) false true)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 h2)
  by_cases htc : tc = x + 1
  · have hsum1 : (∑ bp, lam (2 * u, x) s1 s2 bp *
          Tval F bp (2 * u, tc) (d12Of x (2 * u) false true)) =
        lam (2 * u, x) s1 s2 (x, x + u, x + u + 3) := by
      rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 3))
        (bp1 := (x, x + u + 1, x + u + 3))
        (by clear * - x u; decide +revert)
        (entry_pivot_d3 x u tc)
        (by rw [htc]; clear * - x u; decide +revert)
        (fun bp h0 h1' hbp => by
          rcases supp_pivot_d3 x u tc bp hbp with rfl | ⟨rfl, -⟩
          · exact absurd rfl h0
          · exact absurd rfl h1'), hcomp htc, add_zero]
    rw [hsum1, hsum2, hsum3, hsum4] at h
    linear_combination -h
  · have hsum1 : (∑ bp, lam (2 * u, x) s1 s2 bp *
          Tval F bp (2 * u, tc) (d12Of x (2 * u) false true)) =
        lam (2 * u, x) s1 s2 (x, x + u, x + u + 3) :=
      sum_Tval_single (entry_pivot_d3 x u tc) (fun bp hne hbp => by
        rcases supp_pivot_d3 x u tc bp hbp with rfl | ⟨-, ht⟩
        · exact absurd rfl hne
        · exact absurd ht htc)
    rw [hsum1, hsum2, hsum3, hsum4] at h
    linear_combination -h

include heq
lemma comp_d4 (x u tc : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u + 1) (h2 : s2.1 ≠ 2 * u + 1)
    (hcomp : tc = x + 2 →
      lam (2 * u + 1, x) s1 s2 (x, x + u, x + u) = 0) :
    lam (2 * u + 1, tc) s1 s2 (x, x + u, x + u + 4) =
      lam (2 * u + 1, x) s1 s2 (x, x + u, x + u + 4) := by
  have h := heq (2 * u + 1, tc) (2 * u + 1, x) s1 s2
    (d12Of x (2 * u + 1) true false)
  have hsum2 : (∑ bp, lam (2 * u + 1, tc) s1 s2 bp *
        Tval F bp (2 * u + 1, x) (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, tc) s1 s2 (x, x + u, x + u + 4) :=
    sum_Tval_single (entry_pivot_d4 x u x) (fun bp hne hbp => by
      rcases supp_pivot_d4 x u x bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht (by clear * - x; decide +revert))
  have hsum3 : (∑ bp, lam (2 * u + 1, tc) (2 * u + 1, x) s2 bp *
        Tval F bp s1 (d12Of x (2 * u + 1) true false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 h1)
  have hsum4 : (∑ bp, lam (2 * u + 1, tc) (2 * u + 1, x) s1 bp *
        Tval F bp s2 (d12Of x (2 * u + 1) true false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 h2)
  by_cases htc : tc = x + 2
  · have hsum1 : (∑ bp, lam (2 * u + 1, x) s1 s2 bp *
          Tval F bp (2 * u + 1, tc)
            (d12Of x (2 * u + 1) true false)) =
        lam (2 * u + 1, x) s1 s2 (x, x + u, x + u + 4) := by
      rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 4))
        (bp1 := (x, x + u, x + u))
        (by clear * - x u; decide +revert)
        (entry_pivot_d4 x u tc)
        (by rw [htc]; exact entry_pivot_d0b x u)
        (fun bp h0 h1' hbp => by
          rcases supp_pivot_d4 x u tc bp hbp with rfl | ⟨rfl, -⟩
          · exact absurd rfl h0
          · exact absurd rfl h1'), hcomp htc, add_zero]
    rw [hsum1, hsum2, hsum3, hsum4] at h
    linear_combination -h
  · have hsum1 : (∑ bp, lam (2 * u + 1, x) s1 s2 bp *
          Tval F bp (2 * u + 1, tc)
            (d12Of x (2 * u + 1) true false)) =
        lam (2 * u + 1, x) s1 s2 (x, x + u, x + u + 4) :=
      sum_Tval_single (entry_pivot_d4 x u tc) (fun bp hne hbp => by
        rcases supp_pivot_d4 x u tc bp hbp with rfl | ⟨-, ht⟩
        · exact absurd rfl hne
        · exact absurd ht htc)
    rw [hsum1, hsum2, hsum3, hsum4] at h
    linear_combination -h

include heq
lemma comp_d1_row1 (x u t0 t1 : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 ≠ 2 * u + 1) :
    lam (2 * u, t0) (2 * u + 1, t1) s (x, x + u, x + u + 1) =
      lam (2 * u, t0) (2 * u + 1, x) s (x, x + u, x + u + 1) := by
  have h := heq (2 * u, t0) (2 * u + 1, t1) (2 * u + 1, x) s
    (d12Of x (2 * u + 1) true true)
  have hsum1 : (∑ bp, lam (2 * u + 1, t1) (2 * u + 1, x) s bp *
        Tval F bp (2 * u, t0) (d12Of x (2 * u + 1) true true)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
      (by clear * - u; decide +revert))
  have hsum2 : (∑ bp, lam (2 * u, t0) (2 * u + 1, x) s bp *
        Tval F bp (2 * u + 1, t1) (d12Of x (2 * u + 1) true true)) =
      lam (2 * u, t0) (2 * u + 1, x) s (x, x + u, x + u + 1) :=
    sum_Tval_single (entry_pivot_d1b x u t1) (fun bp hne hbp =>
      absurd (supp_pivot_d1b x u t1 bp hbp) hne)
  have hsum3 : (∑ bp, lam (2 * u, t0) (2 * u + 1, t1) s bp *
        Tval F bp (2 * u + 1, x) (d12Of x (2 * u + 1) true true)) =
      lam (2 * u, t0) (2 * u + 1, t1) s (x, x + u, x + u + 1) :=
    sum_Tval_single (entry_pivot_d1b x u x) (fun bp hne hbp =>
      absurd (supp_pivot_d1b x u x bp hbp) hne)
  have hsum4 : (∑ bp, lam (2 * u, t0) (2 * u + 1, t1)
        (2 * u + 1, x) bp *
        Tval F bp s (d12Of x (2 * u + 1) true true)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 hs)
  rw [hsum1, hsum2, hsum3, hsum4] at h
  linear_combination h

include heq
lemma comp_d1_row0 (x u t0 t1 : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 ≠ 2 * u)
    (hcomp1 : t0 = x + 1 →
      lam (2 * u, x) (2 * u + 1, t1) s (x, x + u + 1, x + u + 1) = 0)
    (hcomp2 : t0 = x + 2 →
      lam (2 * u, x) (2 * u + 1, t1) s (x, x + u, x + u + 2) = 0) :
    lam (2 * u, t0) (2 * u + 1, t1) s (x, x + u, x + u + 1) =
      lam (2 * u, x) (2 * u + 1, t1) s (x, x + u, x + u + 1) := by
  have h := heq (2 * u, t0) (2 * u, x) (2 * u + 1, t1) s
    (d12Of x (2 * u) false false)
  have hsum2 : (∑ bp, lam (2 * u, t0) (2 * u + 1, t1) s bp *
        Tval F bp (2 * u, x) (d12Of x (2 * u) false false)) =
      lam (2 * u, t0) (2 * u + 1, t1) s (x, x + u, x + u + 1) :=
    sum_Tval_single (entry_pivot_d1a x u x) (fun bp hne hbp => by
      rcases supp_pivot_d1a x u x bp hbp with rfl | ⟨-, ht⟩ |
        ⟨-, ht⟩ | ⟨-, ht, -⟩
      · exact absurd rfl hne
      · exact absurd ht (by clear * - x; decide +revert)
      · exact absurd ht (by clear * - x; decide +revert)
      · exact absurd ht (by clear * - x; decide +revert))
  have hsum3 : (∑ bp, lam (2 * u, t0) (2 * u, x) s bp *
        Tval F bp (2 * u + 1, t1) (d12Of x (2 * u) false false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
      (by clear * - u; decide +revert))
  have hsum4 : (∑ bp, lam (2 * u, t0) (2 * u, x) (2 * u + 1, t1) bp *
        Tval F bp s (d12Of x (2 * u) false false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 hs)
  have hsum1 : (∑ bp, lam (2 * u, x) (2 * u + 1, t1) s bp *
        Tval F bp (2 * u, t0) (d12Of x (2 * u) false false)) =
      lam (2 * u, x) (2 * u + 1, t1) s (x, x + u, x + u + 1) := by
    by_cases ht1 : t0 = x + 1
    · rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 1))
        (bp1 := (x, x + u + 1, x + u + 1))
        (by clear * - x u; decide +revert)
        (entry_pivot_d1a x u t0)
        (by rw [ht1]; clear * - x u; decide +revert)
        (fun bp h0 h1' hbp => by
          rcases supp_pivot_d1a x u t0 bp hbp with rfl | ⟨rfl, -⟩ |
            ⟨-, ht⟩ | ⟨-, -, ht⟩
          · exact absurd rfl h0
          · exact absurd rfl h1'
          · rw [ht1] at ht
            exact absurd ht (by clear * - x; decide +revert)
          · rw [ht1] at ht
            exact absurd ht (by clear * - x; decide +revert)),
        hcomp1 ht1, add_zero]
    · by_cases ht2 : t0 = x + 2
      · rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 1))
          (bp1 := (x, x + u, x + u + 2))
          (by clear * - x u; decide +revert)
          (entry_pivot_d1a x u t0)
          (by rw [ht2]; clear * - x u; decide +revert)
          (fun bp h0 h1' hbp => by
            rcases supp_pivot_d1a x u t0 bp hbp with rfl | ⟨-, ht⟩ |
              ⟨rfl, -⟩ | ⟨-, ht, -⟩
            · exact absurd rfl h0
            · exact absurd ht ht1
            · exact absurd rfl h1'
            · exact absurd ht ht1),
          hcomp2 ht2, add_zero]
      · exact sum_Tval_single (entry_pivot_d1a x u t0)
          (fun bp hne hbp => by
            rcases supp_pivot_d1a x u t0 bp hbp with rfl | ⟨-, ht⟩ |
              ⟨-, ht⟩ | ⟨-, ht, -⟩
            · exact absurd rfl hne
            · exact absurd ht ht1
            · exact absurd ht ht2
            · exact absurd ht ht1)
  rw [hsum1, hsum2, hsum3, hsum4] at h
  linear_combination -h

include heq
lemma comp_E (x u t1 : Fin 5) {s : Fin 5 × Fin 5}
    (hs4 : s.1 ≠ 2 * u + 4)
    (hs3 : s.1 = 2 * u + 3 → s.2 ≠ x + 1 ∧ s.2 ≠ x + 2) :
    lam (2 * u + 1, t1) s (2 * u + 3, x + 2) (x, x + u, x + u) =
      lam (2 * u + 1, t1) s (2 * u + 3, x + 1)
        (x, x + u - 1, x + u + 1) := by
  have hd1 : ∀ t : Fin 5,
      lam (2 * u + 1, t1) s (2 * u + 3, t) (x, x + u - 1, x + u) = 0 := by
    intro t
    have e : (2 : Fin 5) * (u - 1) + 1 = 2 * u + 4 := by
      clear * - u; decide +revert
    have hkill := dead_d1 heq x (u - 1) (a := (2 * u + 1, t1))
      (b := s) (c := (2 * u + 3, t))
      (Or.inr ⟨fun hcon => by
          have : (2 : Fin 5) * u + 1 ≠ 2 * u + 4 := by
            clear * - u; decide +revert
          exact this (e ▸ hcon),
        fun hcon => hs4 (e ▸ hcon),
        fun hcon => by
          have : (2 : Fin 5) * u + 3 ≠ 2 * u + 4 := by
            clear * - u; decide +revert
          exact this (e ▸ hcon)⟩)
    rwa [fin5_add_sub_one_add x u, fin5_add_sub_one x u] at hkill
  have h := heq (2 * u + 1, t1) s (2 * u + 3, x + 2)
    (2 * u + 3, x + 1) (d12Of x (2 * u + 3) false false)
  have hsum1 : (∑ bp, lam s (2 * u + 3, x + 2) (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u + 1, t1)
          (d12Of x (2 * u + 3) false false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
      (by clear * - u; decide +revert))
  have hsum2 : (∑ bp, lam (2 * u + 1, t1) (2 * u + 3, x + 2)
        (2 * u + 3, x + 1) bp *
        Tval F bp s (d12Of x (2 * u + 3) false false)) = 0 := by
    by_cases hsrow : s.1 = 2 * u + 3
    · obtain ⟨ht1, ht2⟩ := hs3 hsrow
      have hs' : s = (2 * u + 3, s.2) := Prod.ext hsrow rfl
      rw [hs']
      refine (sum_Tval_single (bp0 := (x, x + u - 1, x + u))
        ((by decide : ∀ x u t : Fin 5,
          Tbool (x, x + u - 1, x + u) (2 * u + 3, t)
            (d12Of x (2 * u + 3) false false) = true) x u s.2)
        (fun bp hne hbp => ?_)).trans ?_
      · rcases supp_pivot_d0a x u s.2 bp hbp with rfl | ⟨-, ht⟩ |
          ⟨-, ht⟩ | ⟨-, ht, -⟩
        · exact absurd rfl hne
        · exact absurd ht ht1
        · exact absurd ht ht2
        · exact absurd ht ht1
      · have e : (2 : Fin 5) * (u - 1) + 1 = 2 * u + 4 := by
          clear * - u; decide +revert
        have hkill := dead_d1 heq x (u - 1) (a := (2 * u + 1, t1))
          (b := (2 * u + 3, x + 2)) (c := (2 * u + 3, x + 1))
          (Or.inr ⟨fun hcon => by
              have hh : (2 : Fin 5) * u + 1 ≠ 2 * u + 4 := by
                clear * - u; decide +revert
              exact hh (e ▸ hcon),
            fun hcon => by
              have hh : (2 : Fin 5) * u + 3 ≠ 2 * u + 4 := by
                clear * - u; decide +revert
              exact hh (e ▸ hcon),
            fun hcon => by
              have hh : (2 : Fin 5) * u + 3 ≠ 2 * u + 4 := by
                clear * - u; decide +revert
              exact hh (e ▸ hcon)⟩)
        rwa [fin5_add_sub_one_add x u, fin5_add_sub_one x u] at hkill
    · exact sum_Tval_zero (fun bp hbp =>
        absurd (Tbool_row hbp).2 hsrow)
  have hsum3 : (∑ bp, lam (2 * u + 1, t1) s (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u + 3, x + 2)
          (d12Of x (2 * u + 3) false false)) =
      lam (2 * u + 1, t1) s (2 * u + 3, x + 1)
        (x, x + u - 1, x + u + 1) := by
    rw [sum_Tval_pair (bp0 := (x, x + u - 1, x + u + 1))
      (bp1 := (x, x + u - 1, x + u))
      (by clear * - x u; decide +revert)
      (by clear * - x u; decide +revert)
      (by clear * - x u; decide +revert)
      (fun bp h0 h1' hbp => by
        rcases supp_pivot_d0a x u (x + 2) bp hbp with rfl |
          ⟨-, ht⟩ | ⟨rfl, -⟩ | ⟨-, ht, -⟩
        · exact absurd rfl h1'
        · exact absurd ht (by clear * - x; decide +revert)
        · exact absurd rfl h0
        · exact absurd ht (by clear * - x; decide +revert)),
      hd1 (x + 1), add_zero]
  have hsum4 : (∑ bp, lam (2 * u + 1, t1) s (2 * u + 3, x + 2) bp *
        Tval F bp (2 * u + 3, x + 1)
          (d12Of x (2 * u + 3) false false)) =
      lam (2 * u + 1, t1) s (2 * u + 3, x + 2) (x, x + u, x + u) := by
    rw [sum_Tval_pair (bp0 := (x, x + u, x + u))
      (bp1 := (x, x + u - 1, x + u))
      (by clear * - x u; decide +revert)
      (entry_pivot_d0a x u)
      (by clear * - x u; decide +revert)
      (fun bp h0 h1' hbp => by
        rcases supp_pivot_d0a x u (x + 1) bp hbp with rfl |
          ⟨rfl, -⟩ | ⟨-, ht⟩ | ⟨-, -, ht⟩
        · exact absurd rfl h1'
        · exact absurd rfl h0
        · exact absurd ht (by clear * - x; decide +revert)
        · exact absurd ht (by clear * - x; decide +revert)),
      hd1 (x + 2), add_zero]
  rw [hsum1, hsum2, hsum3, hsum4] at h
  linear_combination -h

include heq
/-- Mirror of `comp_E`: a `δ = 2` coefficient whose row-`0` point is
at `x + 1` equals the `δ = 0` coefficient at `u + 1` with that point
moved to `x + 2`. -/
lemma comp_F (x u : Fin 5) {s : Fin 5 × Fin 5}
    (hs1 : s.1 ≠ 2 * u + 1)
    (hs0 : s.1 = 2 * u → s.2 ≠ x + 1 ∧ s.2 ≠ x + 2) :
    lam (2 * u, x + 1) s (2 * u + 3, x + 1) (x, x + u, x + u + 2) =
      lam (2 * u, x + 2) s (2 * u + 3, x + 1)
        (x, x + u + 1, x + u + 1) := by
  have hd1 : ∀ t : Fin 5,
      lam (2 * u, t) s (2 * u + 3, x + 1) (x, x + u, x + u + 1) = 0 := by
    intro t
    exact dead_d1 heq x u (Or.inr
      ⟨by clear * - u; decide +revert, hs1,
        by clear * - u; decide +revert⟩)
  have h := heq (2 * u, x + 2) (2 * u, x + 1) s (2 * u + 3, x + 1)
    (d12Of x (2 * u) false false)
  have hsum1 : (∑ bp, lam (2 * u, x + 1) s (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u, x + 2) (d12Of x (2 * u) false false)) =
      lam (2 * u, x + 1) s (2 * u + 3, x + 1) (x, x + u, x + u + 2) := by
    rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 2))
      (bp1 := (x, x + u, x + u + 1))
      (by clear * - x u; decide +revert)
      (by clear * - x u; decide +revert)
      (entry_pivot_d1a x u (x + 2))
      (fun bp h0 h1' hbp => by
        rcases supp_pivot_d1a x u (x + 2) bp hbp with rfl |
          ⟨-, ht⟩ | ⟨rfl, -⟩ | ⟨-, ht, -⟩
        · exact absurd rfl h1'
        · exact absurd ht (by clear * - x; decide +revert)
        · exact absurd rfl h0
        · exact absurd ht (by clear * - x; decide +revert)),
      hd1 (x + 1), add_zero]
  have hsum2 : (∑ bp, lam (2 * u, x + 2) s (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u, x + 1) (d12Of x (2 * u) false false)) =
      lam (2 * u, x + 2) s (2 * u + 3, x + 1)
        (x, x + u + 1, x + u + 1) := by
    rw [sum_Tval_pair (bp0 := (x, x + u + 1, x + u + 1))
      (bp1 := (x, x + u, x + u + 1))
      (by clear * - x u; decide +revert)
      (by clear * - x u; decide +revert)
      (entry_pivot_d1a x u (x + 1))
      (fun bp h0 h1' hbp => by
        rcases supp_pivot_d1a x u (x + 1) bp hbp with rfl |
          ⟨rfl, -⟩ | ⟨-, ht⟩ | ⟨-, -, ht⟩
        · exact absurd rfl h1'
        · exact absurd rfl h0
        · exact absurd ht (by clear * - x; decide +revert)
        · exact absurd ht (by clear * - x; decide +revert)),
      hd1 (x + 2), add_zero]
  have hsum3 : (∑ bp, lam (2 * u, x + 2) (2 * u, x + 1)
        (2 * u + 3, x + 1) bp *
        Tval F bp s (d12Of x (2 * u) false false)) = 0 := by
    by_cases hsrow : s.1 = 2 * u
    · obtain ⟨ht1, ht2⟩ := hs0 hsrow
      have hs' : s = (2 * u, s.2) := Prod.ext hsrow rfl
      rw [hs']
      refine (sum_Tval_single (bp0 := (x, x + u, x + u + 1))
        (entry_pivot_d1a x u s.2)
        (fun bp hne hbp => ?_)).trans ?_
      · rcases supp_pivot_d1a x u s.2 bp hbp with rfl |
          ⟨-, ht⟩ | ⟨-, ht⟩ | ⟨-, ht, -⟩
        · exact absurd rfl hne
        · exact absurd ht ht1
        · exact absurd ht ht2
        · exact absurd ht ht1
      · exact dead_d1 heq x u (Or.inr
          ⟨by clear * - u; decide +revert,
            by clear * - u; decide +revert,
            by clear * - u; decide +revert⟩)
    · exact sum_Tval_zero (fun bp hbp =>
        absurd (Tbool_row hbp).2 hsrow)
  have hsum4 : (∑ bp, lam (2 * u, x + 2) (2 * u, x + 1) s bp *
        Tval F bp (2 * u + 3, x + 1)
          (d12Of x (2 * u) false false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
      (by clear * - u; decide +revert))
  rw [hsum1, hsum2, hsum3, hsum4] at h
  linear_combination h

end StageC

/-! ### Stage D: determined components -/

section StageD
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (heq : ∀ a1 a2 a3 a4 c,
    (∑ bp, lam a2 a3 a4 bp * Tval F bp a1 c) -
      (∑ bp, lam a1 a3 a4 bp * Tval F bp a2 c) +
      (∑ bp, lam a1 a2 a4 bp * Tval F bp a3 c) -
      (∑ bp, lam a1 a2 a3 bp * Tval F bp a4 c) = 0)

include heq
lemma diag_d3 (x u t1 t2 : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 ≠ 2 * u) (ht1 : t1 ≠ x + 1) (ht2 : t2 ≠ x + 1)
    (hcomp : lam (2 * u, t1) (2 * u, t2) s
      (x, x + u + 1, x + u + 3) = 0) :
    lam (2 * u, t1) (2 * u, t2) s (x, x + u, x + u + 3) =
      lam (2 * u, x + 1) (2 * u, t2) s (x, x + u, x + u + 3) -
        lam (2 * u, x + 1) (2 * u, t1) s (x, x + u, x + u + 3) := by
  have h := heq (2 * u, x + 1) (2 * u, t1) (2 * u, t2) s
    (d12Of x (2 * u) false true)
  have hsum1 : (∑ bp, lam (2 * u, t1) (2 * u, t2) s bp *
        Tval F bp (2 * u, x + 1) (d12Of x (2 * u) false true)) =
      lam (2 * u, t1) (2 * u, t2) s (x, x + u, x + u + 3) := by
    rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 3))
      (bp1 := (x, x + u + 1, x + u + 3))
      (by clear * - x u; decide +revert)
      (entry_pivot_d3 x u (x + 1))
      (by clear * - x u; decide +revert)
      (fun bp h0 h1' hbp => by
        rcases supp_pivot_d3 x u (x + 1) bp hbp with rfl | ⟨rfl, -⟩
        · exact absurd rfl h0
        · exact absurd rfl h1'), hcomp, add_zero]
  have hsum2 : (∑ bp, lam (2 * u, x + 1) (2 * u, t2) s bp *
        Tval F bp (2 * u, t1) (d12Of x (2 * u) false true)) =
      lam (2 * u, x + 1) (2 * u, t2) s (x, x + u, x + u + 3) :=
    sum_Tval_single (entry_pivot_d3 x u t1) (fun bp hne hbp => by
      rcases supp_pivot_d3 x u t1 bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht ht1)
  have hsum3 : (∑ bp, lam (2 * u, x + 1) (2 * u, t1) s bp *
        Tval F bp (2 * u, t2) (d12Of x (2 * u) false true)) =
      lam (2 * u, x + 1) (2 * u, t1) s (x, x + u, x + u + 3) :=
    sum_Tval_single (entry_pivot_d3 x u t2) (fun bp hne hbp => by
      rcases supp_pivot_d3 x u t2 bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht ht2)
  have hsum4 : (∑ bp, lam (2 * u, x + 1) (2 * u, t1) (2 * u, t2) bp *
        Tval F bp s (d12Of x (2 * u) false true)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 hs)
  rw [hsum1, hsum2, hsum3, hsum4] at h
  linear_combination h

include heq
lemma diag_d4 (x u t1 t2 : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 ≠ 2 * u + 1) (ht1 : t1 ≠ x + 2) (ht2 : t2 ≠ x + 2)
    (hcomp : lam (2 * u + 1, t1) (2 * u + 1, t2) s
      (x, x + u, x + u) = 0) :
    lam (2 * u + 1, t1) (2 * u + 1, t2) s (x, x + u, x + u + 4) =
      lam (2 * u + 1, x + 2) (2 * u + 1, t2) s
          (x, x + u, x + u + 4) -
        lam (2 * u + 1, x + 2) (2 * u + 1, t1) s
          (x, x + u, x + u + 4) := by
  have h := heq (2 * u + 1, x + 2) (2 * u + 1, t1) (2 * u + 1, t2) s
    (d12Of x (2 * u + 1) true false)
  have hsum1 : (∑ bp, lam (2 * u + 1, t1) (2 * u + 1, t2) s bp *
        Tval F bp (2 * u + 1, x + 2)
          (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, t1) (2 * u + 1, t2) s (x, x + u, x + u + 4) := by
    rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 4))
      (bp1 := (x, x + u, x + u))
      (by clear * - x u; decide +revert)
      (entry_pivot_d4 x u (x + 2))
      (entry_pivot_d0b x u)
      (fun bp h0 h1' hbp => by
        rcases supp_pivot_d4 x u (x + 2) bp hbp with rfl | ⟨rfl, -⟩
        · exact absurd rfl h0
        · exact absurd rfl h1'), hcomp, add_zero]
  have hsum2 : (∑ bp, lam (2 * u + 1, x + 2) (2 * u + 1, t2) s bp *
        Tval F bp (2 * u + 1, t1)
          (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, x + 2) (2 * u + 1, t2) s
        (x, x + u, x + u + 4) :=
    sum_Tval_single (entry_pivot_d4 x u t1) (fun bp hne hbp => by
      rcases supp_pivot_d4 x u t1 bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht ht1)
  have hsum3 : (∑ bp, lam (2 * u + 1, x + 2) (2 * u + 1, t1) s bp *
        Tval F bp (2 * u + 1, t2)
          (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, x + 2) (2 * u + 1, t1) s
        (x, x + u, x + u + 4) :=
    sum_Tval_single (entry_pivot_d4 x u t2) (fun bp hne hbp => by
      rcases supp_pivot_d4 x u t2 bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht ht2)
  have hsum4 : (∑ bp, lam (2 * u + 1, x + 2) (2 * u + 1, t1)
        (2 * u + 1, t2) bp *
        Tval F bp s (d12Of x (2 * u + 1) true false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 hs)
  rw [hsum1, hsum2, hsum3, hsum4] at h
  linear_combination h

include heq
lemma det_d0 (x u t1 : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u + 1) (h2 : s2.1 ≠ 2 * u + 1)
    (ht1 : t1 ≠ x + 2) :
    lam (2 * u + 1, t1) s1 s2 (x, x + u, x + u) =
      lam (2 * u + 1, x + 2) s1 s2 (x, x + u, x + u + 4) -
        lam (2 * u + 1, t1) s1 s2 (x, x + u, x + u + 4) := by
  have h := heq (2 * u + 1, x + 2) (2 * u + 1, t1) s1 s2
    (d12Of x (2 * u + 1) true false)
  have hsum1 : (∑ bp, lam (2 * u + 1, t1) s1 s2 bp *
        Tval F bp (2 * u + 1, x + 2)
          (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, t1) s1 s2 (x, x + u, x + u + 4) +
        lam (2 * u + 1, t1) s1 s2 (x, x + u, x + u) :=
    sum_Tval_pair
      (by clear * - x u; decide +revert)
      (entry_pivot_d4 x u (x + 2))
      (entry_pivot_d0b x u)
      (fun bp h0 h1' hbp => by
        rcases supp_pivot_d4 x u (x + 2) bp hbp with rfl | ⟨rfl, -⟩
        · exact absurd rfl h0
        · exact absurd rfl h1')
  have hsum2 : (∑ bp, lam (2 * u + 1, x + 2) s1 s2 bp *
        Tval F bp (2 * u + 1, t1)
          (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, x + 2) s1 s2 (x, x + u, x + u + 4) :=
    sum_Tval_single (entry_pivot_d4 x u t1) (fun bp hne hbp => by
      rcases supp_pivot_d4 x u t1 bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht ht1)
  have hsum3 : (∑ bp, lam (2 * u + 1, x + 2) (2 * u + 1, t1) s2 bp *
        Tval F bp s1 (d12Of x (2 * u + 1) true false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 h1)
  have hsum4 : (∑ bp, lam (2 * u + 1, x + 2) (2 * u + 1, t1) s1 bp *
        Tval F bp s2 (d12Of x (2 * u + 1) true false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 h2)
  rw [hsum1, hsum2, hsum3, hsum4] at h
  linear_combination h

include heq
lemma det_d2 (x u t3 : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u + 3) (h2 : s2.1 ≠ 2 * u + 3)
    (ht3 : t3 ≠ x + 1) :
    lam s1 s2 (2 * u + 3, t3) (x, x + u, x + u + 2) =
      lam s1 s2 (2 * u + 3, x + 1) (x, x + u - 1, x + u + 2) -
        lam s1 s2 (2 * u + 3, t3) (x, x + u - 1, x + u + 2) := by
  have h := heq s1 s2 (2 * u + 3, t3) (2 * u + 3, x + 1)
    (d12Of x (2 * u + 3) false true)
  have hsum1 : (∑ bp, lam s2 (2 * u + 3, t3) (2 * u + 3, x + 1) bp *
        Tval F bp s1 (d12Of x (2 * u + 3) false true)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 h1)
  have hsum2 : (∑ bp, lam s1 (2 * u + 3, t3) (2 * u + 3, x + 1) bp *
        Tval F bp s2 (d12Of x (2 * u + 3) false true)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 h2)
  have hsum3 : (∑ bp, lam s1 s2 (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u + 3, t3)
          (d12Of x (2 * u + 3) false true)) =
      lam s1 s2 (2 * u + 3, x + 1) (x, x + u - 1, x + u + 2) :=
    sum_Tval_single
      (by clear * - x u t3; decide +revert)
      (fun bp hne hbp => by
        rcases supp_pivot_d2b x u t3 bp hbp with rfl | ⟨-, ht⟩
        · exact absurd rfl hne
        · exact absurd ht ht3)
  have hsum4 : (∑ bp, lam s1 s2 (2 * u + 3, t3) bp *
        Tval F bp (2 * u + 3, x + 1)
          (d12Of x (2 * u + 3) false true)) =
      lam s1 s2 (2 * u + 3, t3) (x, x + u - 1, x + u + 2) +
        lam s1 s2 (2 * u + 3, t3) (x, x + u, x + u + 2) :=
    sum_Tval_pair
      (by clear * - x u; decide +revert)
      (by clear * - x u; decide +revert)
      (entry_pivot_d2b x u)
      (fun bp h0 h1' hbp => by
        rcases supp_pivot_d2b x u (x + 1) bp hbp with rfl | ⟨rfl, -⟩
        · exact absurd rfl h0
        · exact absurd rfl h1')
  rw [hsum1, hsum2, hsum3, hsum4] at h
  linear_combination -h

include heq
lemma det_d0_alt (x u t1 t3 : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 ≠ 2 * u + 3) (ht3 : t3 ≠ x + 1) (ht3' : t3 ≠ x + 2) :
    lam (2 * u + 1, t1) (2 * u + 3, t3) s (x, x + u, x + u) =
      lam (2 * u + 1, t1) (2 * u + 3, x + 1) s
          (x, x + u - 1, x + u) -
        lam (2 * u + 1, t1) (2 * u + 3, t3) s
          (x, x + u - 1, x + u) := by
  have h := heq (2 * u + 1, t1) (2 * u + 3, t3) (2 * u + 3, x + 1) s
    (d12Of x (2 * u + 3) false false)
  have hsum1 : (∑ bp, lam (2 * u + 3, t3) (2 * u + 3, x + 1) s bp *
        Tval F bp (2 * u + 1, t1)
          (d12Of x (2 * u + 3) false false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
      (by clear * - u; decide +revert))
  have hsum2 : (∑ bp, lam (2 * u + 1, t1) (2 * u + 3, x + 1) s bp *
        Tval F bp (2 * u + 3, t3)
          (d12Of x (2 * u + 3) false false)) =
      lam (2 * u + 1, t1) (2 * u + 3, x + 1) s
        (x, x + u - 1, x + u) :=
    sum_Tval_single
      ((by decide : ∀ x u t : Fin 5,
        Tbool (x, x + u - 1, x + u) (2 * u + 3, t)
          (d12Of x (2 * u + 3) false false) = true) x u t3)
      (fun bp hne hbp => by
        rcases supp_pivot_d0a x u t3 bp hbp with rfl | ⟨-, ht⟩ |
          ⟨-, ht⟩ | ⟨-, ht, -⟩
        · exact absurd rfl hne
        · exact absurd ht ht3
        · exact absurd ht ht3'
        · exact absurd ht ht3)
  have hsum3 : (∑ bp, lam (2 * u + 1, t1) (2 * u + 3, t3) s bp *
        Tval F bp (2 * u + 3, x + 1)
          (d12Of x (2 * u + 3) false false)) =
      lam (2 * u + 1, t1) (2 * u + 3, t3) s (x, x + u, x + u) +
        lam (2 * u + 1, t1) (2 * u + 3, t3) s
          (x, x + u - 1, x + u) :=
    sum_Tval_pair
      (by clear * - x u; decide +revert)
      (entry_pivot_d0a x u)
      (by clear * - x u; decide +revert)
      (fun bp h0 h1' hbp => by
        rcases supp_pivot_d0a x u (x + 1) bp hbp with rfl |
          ⟨rfl, -⟩ | ⟨-, ht⟩ | ⟨-, -, ht⟩
        · exact absurd rfl h1'
        · exact absurd rfl h0
        · exact absurd ht (by clear * - x; decide +revert)
        · exact absurd ht (by clear * - x; decide +revert))
  have hsum4 : (∑ bp, lam (2 * u + 1, t1) (2 * u + 3, t3)
        (2 * u + 3, x + 1) bp *
        Tval F bp s (d12Of x (2 * u + 3) false false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 hs)
  rw [hsum1, hsum2, hsum3, hsum4] at h
  linear_combination h

include heq
lemma det_d2_alt (x u t0 : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 ≠ 2 * u) (ht0 : t0 ≠ x + 1) (ht0' : t0 ≠ x + 2) :
    lam (2 * u, t0) s (2 * u + 3, x + 1) (x, x + u, x + u + 2) =
      lam (2 * u, x + 2) s (2 * u + 3, x + 1)
          (x, x + u, x + u + 1) -
        lam (2 * u, t0) s (2 * u + 3, x + 1)
          (x, x + u, x + u + 1) := by
  have h := heq (2 * u, t0) (2 * u, x + 2) s (2 * u + 3, x + 1)
    (d12Of x (2 * u) false false)
  have hsum1 : (∑ bp, lam (2 * u, x + 2) s (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u, t0) (d12Of x (2 * u) false false)) =
      lam (2 * u, x + 2) s (2 * u + 3, x + 1)
        (x, x + u, x + u + 1) :=
    sum_Tval_single (entry_pivot_d1a x u t0) (fun bp hne hbp => by
      rcases supp_pivot_d1a x u t0 bp hbp with rfl | ⟨-, ht⟩ |
        ⟨-, ht⟩ | ⟨-, ht, -⟩
      · exact absurd rfl hne
      · exact absurd ht ht0
      · exact absurd ht ht0'
      · exact absurd ht ht0)
  have hsum2 : (∑ bp, lam (2 * u, t0) s (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u, x + 2) (d12Of x (2 * u) false false)) =
      lam (2 * u, t0) s (2 * u + 3, x + 1) (x, x + u, x + u + 1) +
        lam (2 * u, t0) s (2 * u + 3, x + 1)
          (x, x + u, x + u + 2) :=
    sum_Tval_pair
      (by clear * - x u; decide +revert)
      (entry_pivot_d1a x u (x + 2))
      (by clear * - x u; decide +revert)
      (fun bp h0 h1' hbp => by
        rcases supp_pivot_d1a x u (x + 2) bp hbp with rfl |
          ⟨-, ht⟩ | ⟨rfl, -⟩ | ⟨-, ht, -⟩
        · exact absurd rfl h0
        · exact absurd ht (by clear * - x; decide +revert)
        · exact absurd rfl h1'
        · exact absurd ht (by clear * - x; decide +revert))
  have hsum3 : (∑ bp, lam (2 * u, t0) (2 * u, x + 2)
        (2 * u + 3, x + 1) bp *
        Tval F bp s (d12Of x (2 * u) false false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 hs)
  have hsum4 : (∑ bp, lam (2 * u, t0) (2 * u, x + 2) s bp *
        Tval F bp (2 * u + 3, x + 1) (d12Of x (2 * u) false false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
      (by clear * - u; decide +revert))
  rw [hsum1, hsum2, hsum3, hsum4] at h
  linear_combination -h

end StageD

/-! ### Representative vanishing -/

lemma repBool_swap12 : ∀ (a b c : Fin 5 × Fin 5)
    (bp : Fin 5 × Fin 5 × Fin 5),
    repBool b a c bp = repBool a b c bp := by
  intro a b c bp
  dsimp only [repBool]
  rw [repCnt_swap12, repEx_swap12]

lemma repBool_swap23 : ∀ (a b c : Fin 5 × Fin 5)
    (bp : Fin 5 × Fin 5 × Fin 5),
    repBool a c b bp = repBool a b c bp := by
  intro a b c bp
  dsimp only [repBool]
  rw [repCnt_swap23, repEx_swap23]

lemma repBool_cyc : ∀ (a b c : Fin 5 × Fin 5)
    (bp : Fin 5 × Fin 5 × Fin 5),
    repBool b c a bp = repBool a b c bp := by
  intro a b c bp
  rw [← repBool_swap12 b c a bp, ← repBool_swap23 c b a bp,
    ← repBool_swap12 c a b bp, repBool_swap23 a b c bp]

section RepZero
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (halt0 : ∀ a b bp, lam a a b bp = 0)
  (halt : ∀ a b c bp, lam b a c bp = -lam a b c bp)
  (hcyc : ∀ a b c bp, lam b c a bp = lam a b c bp)
  (hpar : paramMap F lam = 0)

include halt0 halt hcyc hpar
/-- A representative coefficient vanishes when all parameters do,
whatever the order of its three points. -/
lemma rep_zero {a b c : Fin 5 × Fin 5} {bp : Fin 5 × Fin 5 × Fin 5}
    (hrep : repBool a b c bp = true) : lam a b c bp = 0 := by
  have hpar' : ∀ idx : ParamIdx,
      lam idx.1.1.1.1 idx.1.1.1.2.1 idx.1.1.1.2.2 idx.1.2 = 0 := by
    intro idx
    have h := congrFun hpar idx
    simpa [paramMap] using h
  by_cases hab : a = b
  · subst hab; exact halt0 a c bp
  by_cases hbc : b = c
  · subst hbc; exact lam_diag23 halt hcyc a b bp halt0
  by_cases hac : a = c
  · subst hac
    rw [← hcyc a b a bp]
    exact lam_diag23 halt hcyc b a bp halt0
  have eab : encPt a ≠ encPt b := fun h => hab (encPt_inj a b h)
  have ebc : encPt b ≠ encPt c := fun h => hbc (encPt_inj b c h)
  have eac : encPt a ≠ encPt c := fun h => hac (encPt_inj a c h)
  -- six strict orders; in each, the sorted triple is a parameter
  rcases lt_trichotomy (encPt a) (encPt b) with h1 | h1 | h1
  · rcases lt_trichotomy (encPt b) (encPt c) with h2 | h2 | h2
    · -- a < b < c
      exact hpar' ⟨⟨⟨(a, b, c), h1, h2⟩, bp⟩, hrep⟩
    · exact absurd h2 ebc
    · rcases lt_trichotomy (encPt a) (encPt c) with h3 | h3 | h3
      · -- a < c < b
        have h := hpar' ⟨⟨⟨(a, c, b), h3, h2⟩, bp⟩, by
          rw [repBool_swap23]; exact hrep⟩
        have hanti := lam_swap23 halt hcyc a b c bp
        rw [h] at hanti
        exact neg_eq_zero.mp hanti.symm
      · exact absurd h3 eac
      · -- c < a < b
        have h := hpar' ⟨⟨⟨(c, a, b), h3, h1⟩, bp⟩, by
          show repBool c a b bp = true
          rw [← repBool_cyc c a b bp]; exact hrep⟩
        exact (hcyc c a b bp).trans h
  · exact absurd h1 eab
  · rcases lt_trichotomy (encPt a) (encPt c) with h2 | h2 | h2
    · -- b < a < c
      have h := hpar' ⟨⟨⟨(b, a, c), h1, h2⟩, bp⟩, by
        rw [repBool_swap12]; exact hrep⟩
      have hanti := halt a b c bp
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · exact absurd h2 eac
    · rcases lt_trichotomy (encPt b) (encPt c) with h3 | h3 | h3
      · -- b < c < a
        have h := hpar' ⟨⟨⟨(b, c, a), h3, h2⟩, bp⟩, by
          rw [repBool_cyc]; exact hrep⟩
        rw [hcyc a b c bp] at h
        exact h
      · exact absurd h3 ebc
      · -- c < b < a
        have h := hpar' ⟨⟨⟨(c, b, a), h3, h1⟩, bp⟩, by
          show repBool c b a bp = true
          rw [← repBool_swap12 c b a bp, repBool_cyc a b c bp]
          exact hrep⟩
        have hanti := halt b c a bp
        rw [h] at hanti
        have h2' : lam b c a bp = 0 := neg_eq_zero.mp hanti.symm
        rw [hcyc a b c bp] at h2'
        exact h2'

end RepZero

/-! ### Parameter count by translation symmetry -/

/-- Representatives at fixed `(x, u)`, indexed by `δ`. -/
abbrev RepFixed (x u : Fin 5) :=
  {q : TripleIdx × Fin 5 //
    repBool q.1.1.1 q.1.1.2.1 q.1.1.2.2 (x, x + u, x + u + q.2) = true}

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
lemma repFixed_card_zero : Fintype.card (RepFixed 0 0) = 811 := by
  decide

/-- Sort three distinct points by encoding. -/
def sortTriple (a b c : Fin 5 × Fin 5) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : TripleIdx := by
  have eab : encPt a ≠ encPt b := fun h => hab (encPt_inj a b h)
  have eac : encPt a ≠ encPt c := fun h => hac (encPt_inj a c h)
  have ebc : encPt b ≠ encPt c := fun h => hbc (encPt_inj b c h)
  exact
    if h : encPt a < encPt b then
      if h2 : encPt b < encPt c then ⟨(a, b, c), h, h2⟩
      else if h3 : encPt a < encPt c then
        ⟨(a, c, b), h3, lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm ebc)⟩
      else ⟨(c, a, b), lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm eac), h⟩
    else if h2 : encPt a < encPt c then
      ⟨(b, a, c), lt_of_le_of_ne (le_of_not_gt h) (Ne.symm eab), h2⟩
    else if h3 : encPt b < encPt c then
      ⟨(b, c, a), h3, lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm eac)⟩
    else ⟨(c, b, a), lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm ebc), lt_of_le_of_ne (le_of_not_gt h) (Ne.symm eab)⟩

lemma sortTriple_perm (a b c : Fin 5 × Fin 5) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (sortTriple a b c hab hac hbc).1 = (a, b, c) ∨
    (sortTriple a b c hab hac hbc).1 = (a, c, b) ∨
    (sortTriple a b c hab hac hbc).1 = (b, a, c) ∨
    (sortTriple a b c hab hac hbc).1 = (b, c, a) ∨
    (sortTriple a b c hab hac hbc).1 = (c, a, b) ∨
    (sortTriple a b c hab hac hbc).1 = (c, b, a) := by
  unfold sortTriple
  split_ifs <;> tauto

lemma sortTriple_repBool (a b c : Fin 5 × Fin 5) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (bp : Fin 5 × Fin 5 × Fin 5) :
    repBool (sortTriple a b c hab hac hbc).1.1
        (sortTriple a b c hab hac hbc).1.2.1
        (sortTriple a b c hab hac hbc).1.2.2 bp =
      repBool a b c bp := by
  rcases sortTriple_perm a b c hab hac hbc with h | h | h | h | h | h <;>
    rw [h] <;> simp [repBool_swap12, repBool_swap23, repBool_cyc]

lemma sortTriple_eq (q : TripleIdx) {a b c : Fin 5 × Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hperm : (a, b, c) = q.1 ∨ (a, c, b) = q.1 ∨ (b, a, c) = q.1 ∨
      (b, c, a) = q.1 ∨ (c, a, b) = q.1 ∨ (c, b, a) = q.1) :
    sortTriple a b c hab hac hbc = q := by
  apply Subtype.ext
  have hsort := (sortTriple a b c hab hac hbc).2
  have hq := q.2
  rcases sortTriple_perm a b c hab hac hbc with
    h | h | h | h | h | h <;> rw [h] at hsort ⊢ <;>
    rcases hperm with hp | hp | hp | hp | hp | hp <;>
    rw [← hp] at hq ⊢ <;> dsimp only at hsort hq <;>
    first | rfl | (exfalso; omega)

/-- Translation of slice points by row `2u` and coordinate `x`. -/
def shiftPt (x u : Fin 5) (p : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (p.1 - 2 * u, p.2 - x)

lemma shiftPt_inj (x u : Fin 5) : Function.Injective (shiftPt x u) := by
  have key1 : ∀ y z u : Fin 5, y - 2 * u = z - 2 * u → y = z := by
    decide +revert
  have key2 : ∀ y z x : Fin 5, y - x = z - x → y = z := by
    decide +revert
  intro p q h
  simp only [shiftPt, Prod.mk.injEq] at h
  exact Prod.ext (key1 p.1 q.1 u h.1) (key2 p.2 q.2 x h.2)

lemma shiftPt_neg_shiftPt (x u : Fin 5) (p : Fin 5 × Fin 5) :
    shiftPt (-x) (-u) (shiftPt x u p) = p := by
  apply Prod.ext <;> simp only [shiftPt] <;>
    generalize p.1 = y <;> generalize p.2 = t <;> decide +revert

lemma repCnt_shift (x u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repCnt 0 (shiftPt x u a) (shiftPt x u b) (shiftPt x u c) =
      repCnt u a b c := by
  have hrow : ∀ y r : Fin 5, (y - 2 * u = r) ↔ y = 2 * u + r := by
    decide +revert
  funext r
  simp only [repCnt, shiftPt, mul_zero, zero_add, hrow]

lemma repEx_shift (x u : Fin 5) (a b c : Fin 5 × Fin 5) :
    repEx 0 0 (shiftPt x u a) (shiftPt x u b) (shiftPt x u c) =
      repEx x u a b c := by
  have hrow : ∀ y r : Fin 5, (y - 2 * u = r) ↔ y = 2 * u + r := by
    decide +revert
  have ht : ∀ t s : Fin 5, (t - x = s) ↔ t = x + s := by
    decide +revert
  funext r t
  simp only [repEx, shiftPt, mul_zero, zero_add, hrow, ht]

lemma repBool_shift (x u δ : Fin 5) (a b c : Fin 5 × Fin 5) :
    repBool (shiftPt x u a) (shiftPt x u b) (shiftPt x u c)
        (0, 0, δ) =
      repBool a b c (x, x + u, x + u + δ) := by
  have hu : (x + u) - x = u := by
    clear * - x u; decide +revert
  have hδ : (x + u + δ) - (x + u) = δ := by
    clear * - x u δ; decide +revert
  dsimp only [repBool]
  simp only [hu, hδ, sub_zero]
  rw [repCnt_shift, repEx_shift]

/-- Translate a sorted triple and re-sort. -/
def shiftTriple (x u : Fin 5) (q : TripleIdx) : TripleIdx :=
  sortTriple (shiftPt x u q.1.1) (shiftPt x u q.1.2.1)
    (shiftPt x u q.1.2.2)
    (fun h => by
      have h1 : q.1.1 = q.1.2.1 := shiftPt_inj x u h
      have hp := q.2.1
      rw [h1] at hp
      exact absurd hp (lt_irrefl _))
    (fun h => by
      have h1 : q.1.1 = q.1.2.2 := shiftPt_inj x u h
      have hp1 := q.2.1
      have hp2 := q.2.2
      rw [h1] at hp1
      omega)
    (fun h => by
      have h1 : q.1.2.1 = q.1.2.2 := shiftPt_inj x u h
      have hp := q.2.2
      rw [h1] at hp
      exact absurd hp (lt_irrefl _))

lemma shiftTriple_repBool (x u δ : Fin 5) (q : TripleIdx) :
    repBool (shiftTriple x u q).1.1 (shiftTriple x u q).1.2.1
        (shiftTriple x u q).1.2.2 (0, 0, δ) =
      repBool q.1.1 q.1.2.1 q.1.2.2 (x, x + u, x + u + δ) := by
  unfold shiftTriple
  rw [sortTriple_repBool, repBool_shift]

lemma shiftTriple_neg_shiftTriple (x u : Fin 5) (q : TripleIdx) :
    shiftTriple (-x) (-u) (shiftTriple x u q) = q := by
  unfold shiftTriple
  apply sortTriple_eq
  have hperm := sortTriple_perm (shiftPt x u q.1.1)
    (shiftPt x u q.1.2.1) (shiftPt x u q.1.2.2)
    (by
      intro h
      have h1 : q.1.1 = q.1.2.1 := shiftPt_inj x u h
      have hp := q.2.1
      rw [h1] at hp
      exact absurd hp (lt_irrefl _))
    (by
      intro h
      have h1 : q.1.1 = q.1.2.2 := shiftPt_inj x u h
      have hp1 := q.2.1
      have hp2 := q.2.2
      rw [h1] at hp1
      omega)
    (by
      intro h
      have h1 : q.1.2.1 = q.1.2.2 := shiftPt_inj x u h
      have hp := q.2.2
      rw [h1] at hp
      exact absurd hp (lt_irrefl _))
  rcases hperm with h | h | h | h | h | h <;>
    simp only [h, shiftPt_neg_shiftPt] <;> tauto

lemma repFixed_card (x u : Fin 5) :
    Fintype.card (RepFixed x u) = 811 := by
  have e : RepFixed x u ≃ RepFixed 0 0 :=
    { toFun := fun q => ⟨(shiftTriple x u q.1.1, q.1.2), by
        have h := q.2
        rw [← shiftTriple_repBool x u q.1.2 q.1.1] at h
        simpa using h⟩
      invFun := fun q => ⟨(shiftTriple (-x) (-u) q.1.1, q.1.2), by
        have h := q.2
        have hbp : (0, 0 + 0, 0 + 0 + q.1.2) =
            ((0 : Fin 5), (0 : Fin 5), q.1.2) := by simp
        rw [hbp] at h
        have e : ∀ p : Fin 5 × Fin 5,
            shiftPt x u (shiftPt (-x) (-u) p) = p := fun p => by
          have hh := shiftPt_neg_shiftPt (-x) (-u) p
          simpa using hh
        unfold shiftTriple
        rw [sortTriple_repBool, ← repBool_shift x u q.1.2, e, e, e]
        exact h⟩
      left_inv := fun q => by
        apply Subtype.ext
        dsimp only
        exact Prod.ext (shiftTriple_neg_shiftTriple x u q.1.1) rfl
      right_inv := fun q => by
        apply Subtype.ext
        dsimp only
        refine Prod.ext ?_ rfl
        have h := shiftTriple_neg_shiftTriple (-x) (-u) q.1.1
        simpa using h }
  rw [Fintype.card_congr e, repFixed_card_zero]

lemma paramIdx_card : Fintype.card ParamIdx = 20275 := by
  have e : ParamIdx ≃ Σ x : Fin 5, Σ u : Fin 5, RepFixed x u :=
    { toFun := fun idx =>
        ⟨idx.1.2.1, idx.1.2.2.1 - idx.1.2.1, ⟨(idx.1.1,
          idx.1.2.2.2 - idx.1.2.2.1), by
          have hbp : (idx.1.2.1,
              idx.1.2.1 + (idx.1.2.2.1 - idx.1.2.1),
              idx.1.2.1 + (idx.1.2.2.1 - idx.1.2.1) +
                (idx.1.2.2.2 - idx.1.2.2.1)) = idx.1.2 := by
            apply Prod.ext <;> simp <;> decide +revert
          rw [hbp]
          exact idx.2⟩⟩
      invFun := fun p =>
        ⟨(p.2.2.1.1, (p.1, p.1 + p.2.1, p.1 + p.2.1 + p.2.2.1.2)),
          p.2.2.2⟩
      left_inv := fun idx => by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        apply Prod.ext <;> simp <;> decide +revert
      right_inv := fun p => by
        obtain ⟨x, u, q, hq⟩ := p
        have hu : (x + u) - x = u := by
          clear * - x u; decide +revert
        have hδ : (x + u + q.2) - (x + u) = q.2 := by
          generalize q.2 = δ
          clear * - x u δ; decide +revert
        have key : ∀ (v : Fin 5) (hv : v = u) (r : RepFixed x v),
            r.1 = q → (⟨x, v, r⟩ :
              Σ x : Fin 5, Σ u : Fin 5, RepFixed x u) =
              ⟨x, u, ⟨q, hq⟩⟩ := by
          intro v hv r hr
          subst hv
          rw [show r = ⟨q, hq⟩ from Subtype.ext hr]
        dsimp only
        simp only [hδ]
        exact key (x + u - x) hu _ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [repFixed_card, Fintype.card_sigma, Finset.sum_const,
    Finset.card_univ]


/-! ### Kernel determination, `δ = 3, 4` -/

section KernelDet34
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (halt0 : ∀ a b bp, lam a a b bp = 0)
  (halt : ∀ a b c bp, lam b a c bp = -lam a b c bp)
  (hcyc : ∀ a b c bp, lam b c a bp = lam a b c bp)
  (heq : ∀ a1 a2 a3 a4 c,
    (∑ bp, lam a2 a3 a4 bp * Tval F bp a1 c) -
      (∑ bp, lam a1 a3 a4 bp * Tval F bp a2 c) +
      (∑ bp, lam a1 a2 a4 bp * Tval F bp a3 c) -
      (∑ bp, lam a1 a2 a3 bp * Tval F bp a4 c) = 0)
  (hpar : paramMap F lam = 0)

include halt0 halt hcyc hpar
lemma rep_zero' {a b c : Fin 5 × Fin 5} {bp : Fin 5 × Fin 5 × Fin 5}
    (hrep : repBool a b c bp = true) : lam a b c bp = 0 :=
  rep_zero halt0 halt hcyc hpar hrep

/-- Companion-alive condition for a `δ = 3` star singleton. -/
def compAlive3 (x u : Fin 5) (s1 s2 : Fin 5 × Fin 5) : Prop :=
  (s1.1 = 2 * u + 2 ∧ (s1.2 = x + 1 ∨ s1.2 = x + 2)) ∨
  (s2.1 = 2 * u + 2 ∧ (s2.2 = x + 1 ∨ s2.2 = x + 2)) ∨
  ((s1.1 = 2 * u + 2 ∨ s2.1 = 2 * u + 2) ∧
    (s1.1 = 2 * u + 3 ∨ s2.1 = 2 * u + 3))

/-- Companion-alive condition for a `δ = 4` star singleton. -/
def compAlive4 (x u : Fin 5) (s1 s2 : Fin 5 × Fin 5) : Prop :=
  (s1.1 = 2 * u + 3 ∨ s2.1 = 2 * u + 3) ∧
  ((s1.1 = 2 * u + 3 ∧ (s1.2 = x + 1 ∨ s1.2 = x + 2)) ∨
    (s2.1 = 2 * u + 3 ∧ (s2.2 = x + 1 ∨ s2.2 = x + 2)) ∨
    s1.1 = 2 * u + 4 ∨ s2.1 = 2 * u + 4)

include heq
lemma companion_d3_dead (x u : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u) (h2 : s2.1 ≠ 2 * u)
    (hP : ¬compAlive3 x u s1 s2) :
    lam (2 * u, x) s1 s2 (x, x + u + 1, x + u + 3) = 0 := by
  have hbp : (x, x + (u + 1), x + (u + 1) + 2) =
      (x, x + u + 1, x + u + 3) := by
    clear * - x u; decide +revert
  rw [← hbp]
  by_cases hr2 : s1.1 = 2 * u + 2 ∨ s2.1 = 2 * u + 2
  · -- row-2 spectator present, its `t` bad, no row-3 spectator
    have hno3 : s1.1 ≠ 2 * u + 3 ∧ s2.1 ≠ 2 * u + 3 := by
      constructor <;> intro hcon
      · exact hP (Or.inr (Or.inr ⟨hr2, Or.inl hcon⟩))
      · exact hP (Or.inr (Or.inr ⟨hr2, Or.inr hcon⟩))
    refine dead_d2_kill3 heq x (u + 1) ?_ ?_ ?_ ?_
    · clear * - u; decide +revert
    · intro hcon
      apply hno3.1
      have e : (2 : Fin 5) * (u + 1) + 1 = 2 * u + 3 := by
        clear * - u; decide +revert
      rw [e] at hcon; exact hcon
    · intro hcon
      apply hno3.2
      have e : (2 : Fin 5) * (u + 1) + 1 = 2 * u + 3 := by
        clear * - u; decide +revert
      rw [e] at hcon; exact hcon
    · intro p hmem hrow
      have e : (2 : Fin 5) * (u + 1) = 2 * u + 2 := by
        clear * - u; decide +revert
      rw [e] at hrow
      rcases hmem with rfl | rfl | rfl
      · exact absurd hrow (by clear * - u; decide +revert)
      · constructor <;> intro ht
        · exact hP (Or.inl ⟨hrow, Or.inl ht⟩)
        · exact hP (Or.inl ⟨hrow, Or.inr ht⟩)
      · constructor <;> intro ht
        · exact hP (Or.inr (Or.inl ⟨hrow, Or.inl ht⟩))
        · exact hP (Or.inr (Or.inl ⟨hrow, Or.inr ht⟩))
  · push Not at hr2
    refine dead_d2_kill1 heq x (u + 1) ?_ ?_ ?_
    · have e : (2 : Fin 5) * (u + 1) = 2 * u + 2 := by
        clear * - u; decide +revert
      rw [e]; clear * - u; decide +revert
    · have e : (2 : Fin 5) * (u + 1) = 2 * u + 2 := by
        clear * - u; decide +revert
      rw [e]; exact hr2.1
    · have e : (2 : Fin 5) * (u + 1) = 2 * u + 2 := by
        clear * - u; decide +revert
      rw [e]; exact hr2.2

include heq
lemma companion_d4_dead (x u : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u + 1) (h2 : s2.1 ≠ 2 * u + 1)
    (hP : ¬compAlive4 x u s1 s2) :
    lam (2 * u + 1, x) s1 s2 (x, x + u, x + u) = 0 := by
  by_cases hr3 : s1.1 = 2 * u + 3 ∨ s2.1 = 2 * u + 3
  · have hno4 : s1.1 ≠ 2 * u + 4 ∧ s2.1 ≠ 2 * u + 4 := by
      constructor <;> intro hcon
      · exact hP ⟨hr3, Or.inr (Or.inr (Or.inl hcon))⟩
      · exact hP ⟨hr3, Or.inr (Or.inr (Or.inr hcon))⟩
    refine dead_d0_kill3 heq x u ?_ ?_ ?_ ?_
    · clear * - u; decide +revert
    · exact hno4.1
    · exact hno4.2
    · intro p hmem hrow
      rcases hmem with rfl | rfl | rfl
      · exact absurd hrow (by clear * - u; decide +revert)
      · constructor <;> intro ht
        · exact hP ⟨hr3, Or.inl ⟨hrow, Or.inl ht⟩⟩
        · exact hP ⟨hr3, Or.inl ⟨hrow, Or.inr ht⟩⟩
      · constructor <;> intro ht
        · exact hP ⟨hr3, Or.inr (Or.inl ⟨hrow, Or.inl ht⟩)⟩
        · exact hP ⟨hr3, Or.inr (Or.inl ⟨hrow, Or.inr ht⟩)⟩
  · push Not at hr3
    refine dead_d0_kill1 heq x u ?_ hr3.1 hr3.2
    clear * - u; decide +revert

include halt0 halt hcyc heq hpar
lemma det_d3_one (x u tc : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u) (h2 : s2.1 ≠ 2 * u) :
    lam (2 * u, tc) s1 s2 (x, x + u, x + u + 3) = 0 := by
  by_cases hstar : tc = x + 1 ∧ compAlive3 x u s1 s2
  · obtain ⟨rfl, hP⟩ := hstar
    refine rep_zero' halt0 halt hcyc hpar ?_
    rcases hP with ⟨hr, ht⟩ | ⟨hr, ht⟩ | ⟨hr2, hr3⟩
    · rcases ht with ht | ht <;> rw [repBool_d3] <;>
        simp [repCnt, repEx, fin5_add_left_ne, h1, h2, hr, ht]
    · rcases ht with ht | ht <;> rw [repBool_d3] <;>
        simp [repCnt, repEx, fin5_add_left_ne, h1, h2, hr, ht]
    · rcases hr2 with hr2 | hr2 <;> rcases hr3 with hr3 | hr3
      · exfalso
        exact fin5_add_left_ne (2 * u) 2 3 (by decide)
          (hr2.symm.trans hr3)
      · rw [repBool_d3]
        simp [repCnt, repEx, fin5_add_left_ne, h1, h2, hr2, hr3]
      · rw [repBool_d3]
        simp [repCnt, repEx, fin5_add_left_ne, h1, h2, hr2, hr3]
      · exfalso
        exact fin5_add_left_ne (2 * u) 2 3 (by decide)
          (hr2.symm.trans hr3)
  · rw [comp_d3 heq x u tc h1 h2 (fun htc =>
      companion_d3_dead halt0 halt hcyc heq hpar x u h1 h2 (fun hP =>
        hstar ⟨htc, hP⟩))]
    refine rep_zero' halt0 halt hcyc hpar ?_
    rw [repBool_d3]
    simp [repCnt, repEx, fin5_add_left_ne, h1, h2]

include halt0 halt hcyc heq hpar
lemma det_d4_one (x u tc : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u + 1) (h2 : s2.1 ≠ 2 * u + 1) :
    lam (2 * u + 1, tc) s1 s2 (x, x + u, x + u + 4) = 0 := by
  by_cases hstar : tc = x + 2 ∧ compAlive4 x u s1 s2
  · obtain ⟨rfl, hP⟩ := hstar
    refine rep_zero' halt0 halt hcyc hpar ?_
    obtain ⟨hr3, hgood⟩ := hP
    rcases hr3 with hr | hr <;> rcases hgood with ⟨hr', ht⟩ |
      ⟨hr', ht⟩ | hr' | hr'
    · rcases ht with ht | ht <;> rw [repBool_d4] <;>
        simp [repCnt, repEx, fin5_add_left_ne, h1, h2, hr, hr', ht]
    · rcases ht with ht | ht <;> rw [repBool_d4] <;>
        simp [repCnt, repEx, fin5_add_left_ne, h1, h2, hr, hr', ht]
    · exfalso
      exact fin5_add_left_ne (2 * u) 3 4 (by decide)
        (hr.symm.trans hr')
    · rw [repBool_d4]
      simp [repCnt, repEx, fin5_add_left_ne, h1, h2, hr, hr']
    · rcases ht with ht | ht <;> rw [repBool_d4] <;>
        simp [repCnt, repEx, fin5_add_left_ne, h1, h2, hr, hr', ht]
    · rcases ht with ht | ht <;> rw [repBool_d4] <;>
        simp [repCnt, repEx, fin5_add_left_ne, h1, h2, hr, hr', ht]
    · rw [repBool_d4]
      simp [repCnt, repEx, fin5_add_left_ne, h1, h2, hr, hr']
    · exfalso
      exact fin5_add_left_ne (2 * u) 3 4 (by decide)
        (hr.symm.trans hr')
  · rw [comp_d4 heq x u tc h1 h2 (fun htc =>
      companion_d4_dead halt0 halt hcyc heq hpar x u h1 h2 (fun hP =>
        hstar ⟨htc, hP⟩))]
    refine rep_zero' halt0 halt hcyc hpar ?_
    rw [repBool_d4]
    simp [repCnt, repEx, fin5_add_left_ne, h1, h2]

include halt0 halt hcyc heq hpar
lemma det_d3_two (x u t1 t2 : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 ≠ 2 * u) :
    lam (2 * u, t1) (2 * u, t2) s (x, x + u, x + u + 3) = 0 := by
  by_cases ht : t1 = x + 1 ∨ t2 = x + 1
  · refine rep_zero' halt0 halt hcyc hpar ?_
    rcases ht with rfl | rfl <;> rw [repBool_d3] <;>
        simp [repCnt, repEx, fin5_add_left_ne, hs]
  · push Not at ht
    by_cases hunk : s.1 = 2 * u + 2 ∧ (s.2 = x + 1 ∨ s.2 = x + 2)
    · refine rep_zero' halt0 halt hcyc hpar ?_
      obtain ⟨hr, ht'⟩ := hunk
      rcases ht' with ht' | ht' <;>
        rw [repBool_d3] <;>
        simp [repCnt, repEx, fin5_add_left_ne, hs, hr, ht', ht.1, ht.2]
    · have hcomp : lam (2 * u, t1) (2 * u, t2) s
          (x, x + u + 1, x + u + 3) = 0 := by
        have hbp : (x, x + (u + 1), x + (u + 1) + 2) =
            (x, x + u + 1, x + u + 3) := by
          clear * - x u; decide +revert
        rw [← hbp]
        by_cases hr : s.1 = 2 * u + 2
        · refine dead_d2_kill3 heq x (u + 1) ?_ ?_ ?_ ?_
          · clear * - u; decide +revert
          · clear * - u; decide +revert
          · intro hcon
            have e : (2 : Fin 5) * (u + 1) + 1 = 2 * u + 3 := by
              clear * - u; decide +revert
            rw [e] at hcon
            exact absurd hcon (by
              rw [hr]; clear * - u; decide +revert)
          · intro p hmem hrow
            have e : (2 : Fin 5) * (u + 1) = 2 * u + 2 := by
              clear * - u; decide +revert
            rw [e] at hrow
            rcases hmem with rfl | rfl | rfl
            · exact absurd hrow (by clear * - u; decide +revert)
            · exact absurd hrow (by clear * - u; decide +revert)
            · constructor <;> intro ht'
              · exact hunk ⟨hr, Or.inl ht'⟩
              · exact hunk ⟨hr, Or.inr ht'⟩
        · refine dead_d2_kill1 heq x (u + 1) ?_ ?_ ?_
          · have e : (2 : Fin 5) * (u + 1) = 2 * u + 2 := by
              clear * - u; decide +revert
            rw [e]; clear * - u; decide +revert
          · have e : (2 : Fin 5) * (u + 1) = 2 * u + 2 := by
              clear * - u; decide +revert
            rw [e]; clear * - u; decide +revert
          · have e : (2 : Fin 5) * (u + 1) = 2 * u + 2 := by
              clear * - u; decide +revert
            rw [e]; exact hr
      rw [diag_d3 heq x u t1 t2 hs ht.1 ht.2 hcomp]
      have hstar1 : lam (2 * u, x + 1) (2 * u, t2) s
          (x, x + u, x + u + 3) = 0 :=
        rep_zero' halt0 halt hcyc hpar (by rw [repBool_d3]; simp [repCnt, repEx, fin5_add_left_ne, hs])
      have hstar2 : lam (2 * u, x + 1) (2 * u, t1) s
          (x, x + u, x + u + 3) = 0 :=
        rep_zero' halt0 halt hcyc hpar (by rw [repBool_d3]; simp [repCnt, repEx, fin5_add_left_ne, hs])
      rw [hstar1, hstar2, sub_zero]

include halt0 halt hcyc heq hpar
lemma det_d4_two (x u t1 t2 : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 ≠ 2 * u + 1) :
    lam (2 * u + 1, t1) (2 * u + 1, t2) s (x, x + u, x + u + 4) = 0 := by
  by_cases ht : t1 = x + 2 ∨ t2 = x + 2
  · refine rep_zero' halt0 halt hcyc hpar ?_
    rcases ht with rfl | rfl <;> rw [repBool_d4] <;>
        simp [repCnt, repEx, fin5_add_left_ne, hs]
  · push Not at ht
    by_cases hunk : s.1 = 2 * u + 3 ∧ (s.2 = x + 1 ∨ s.2 = x + 2)
    · refine rep_zero' halt0 halt hcyc hpar ?_
      obtain ⟨hr, ht'⟩ := hunk
      rcases ht' with ht' | ht' <;>
        rw [repBool_d4] <;>
        simp [repCnt, repEx, fin5_add_left_ne, hs, hr, ht', ht.1, ht.2]
    · have hcomp : lam (2 * u + 1, t1) (2 * u + 1, t2) s
          (x, x + u, x + u) = 0 := by
        by_cases hr : s.1 = 2 * u + 3
        · refine dead_d0_kill3 heq x u ?_ ?_ ?_ ?_
          · clear * - u; decide +revert
          · clear * - u; decide +revert
          · intro hcon
            rw [hr] at hcon
            exact absurd hcon (by clear * - u; decide +revert)
          · intro p hmem hrow
            rcases hmem with rfl | rfl | rfl
            · exact absurd hrow (by clear * - u; decide +revert)
            · exact absurd hrow (by clear * - u; decide +revert)
            · constructor <;> intro ht'
              · exact hunk ⟨hr, Or.inl ht'⟩
              · exact hunk ⟨hr, Or.inr ht'⟩
        · exact dead_d0_kill1 heq x u
            (by clear * - u; decide +revert)
            (by clear * - u; decide +revert) hr
      rw [diag_d4 heq x u t1 t2 hs ht.1 ht.2 hcomp]
      have hstar1 : lam (2 * u + 1, x + 2) (2 * u + 1, t2) s
          (x, x + u, x + u + 4) = 0 :=
        rep_zero' halt0 halt hcyc hpar (by rw [repBool_d4]; simp [repCnt, repEx, fin5_add_left_ne, hs])
      have hstar2 : lam (2 * u + 1, x + 2) (2 * u + 1, t1) s
          (x, x + u, x + u + 4) = 0 :=
        rep_zero' halt0 halt hcyc hpar (by rw [repBool_d4]; simp [repCnt, repEx, fin5_add_left_ne, hs])
      rw [hstar1, hstar2, sub_zero]

end KernelDet34

lemma rep_d0_113 : ∀ x u t1a t1b t3 : Fin 5,
    repBool (2 * u + 1, t1a) (2 * u + 1, t1b) (2 * u + 3, t3)
        (x, x + u, x + u) = true ↔ t3 = x + 1 := by decide
lemma rep_d0_133 : ∀ x u t1 t3a t3b : Fin 5,
    repBool (2 * u + 1, t1) (2 * u + 3, t3a) (2 * u + 3, t3b)
        (x, x + u, x + u) = true ↔
      t1 = x + 2 ∧ (t3a = x + 1 ∨ t3b = x + 1) := by decide
lemma rep_d0_013 : ∀ x u t1 t0 t3 : Fin 5,
    repBool (2 * u + 1, t1) (2 * u, t0) (2 * u + 3, t3)
        (x, x + u, x + u) = true ↔ t1 = x + 2 ∧ t3 = x + 1 := by decide
lemma rep_d0_123 : ∀ x u t1 t2 t3 : Fin 5,
    repBool (2 * u + 1, t1) (2 * u + 2, t2) (2 * u + 3, t3)
        (x, x + u, x + u) = true ↔ t1 = x + 2 ∧ t3 = x + 1 := by decide
lemma rep_d0_134 : ∀ x u t1 t3 t4 : Fin 5,
    repBool (2 * u + 1, t1) (2 * u + 3, t3) (2 * u + 4, t4)
        (x, x + u, x + u) = true ↔
      t1 = x + 2 ∧ (t3 = x + 1 ∨ t3 = x + 2) := by decide
lemma rep_d2_033 : ∀ x u t0 t3a t3b : Fin 5,
    repBool (2 * u, t0) (2 * u + 3, t3a) (2 * u + 3, t3b)
        (x, x + u, x + u + 2) = true ↔ t0 = x + 1 ∨ t0 = x + 2 := by
  decide
lemma rep_d2_003 : ∀ x u t0a t0b t3 : Fin 5,
    repBool (2 * u, t0a) (2 * u, t0b) (2 * u + 3, t3)
        (x, x + u, x + u + 2) = true ↔
      t3 = x + 1 ∧ (t0a = x + 2 ∨ t0b = x + 2) := by decide
lemma rep_d2_013 : ∀ x u t0 t1 t3 : Fin 5,
    repBool (2 * u, t0) (2 * u + 1, t1) (2 * u + 3, t3)
        (x, x + u, x + u + 2) = true ↔
      t3 = x + 1 ∧ (t0 = x + 1 ∨ t0 = x + 2) := by decide
lemma rep_d2_023 : ∀ x u t0 t2 t3 : Fin 5,
    repBool (2 * u, t0) (2 * u + 2, t2) (2 * u + 3, t3)
        (x, x + u, x + u + 2) = true ↔ t3 = x + 1 ∧ t0 = x + 2 := by
  decide
lemma rep_d2_034 : ∀ x u t0 t4 t3 : Fin 5,
    repBool (2 * u, t0) (2 * u + 4, t4) (2 * u + 3, t3)
        (x, x + u, x + u + 2) = true ↔ t3 = x + 1 ∧ t0 = x + 2 := by
  decide
/-- RHS of `comp_E` in profile 113 is a `δ = 2` representative. -/
lemma rep_d2_033_compE : ∀ x u t1a t1b : Fin 5,
    repBool (2 * u + 1, t1a) (2 * u + 1, t1b) (2 * u + 3, x + 1)
      (x, x + u - 1, x + u + 1) = true := by decide

/-! ### Kernel determination, `δ = 1, 0, 2` -/

section KernelDet120
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (halt0 : ∀ a b bp, lam a a b bp = 0)
  (halt : ∀ a b c bp, lam b a c bp = -lam a b c bp)
  (hcyc : ∀ a b c bp, lam b c a bp = lam a b c bp)
  (heq : ∀ a1 a2 a3 a4 c,
    (∑ bp, lam a2 a3 a4 bp * Tval F bp a1 c) -
      (∑ bp, lam a1 a3 a4 bp * Tval F bp a2 c) +
      (∑ bp, lam a1 a2 a4 bp * Tval F bp a3 c) -
      (∑ bp, lam a1 a2 a3 bp * Tval F bp a4 c) = 0)
  (hpar : paramMap F lam = 0)

include heq
/-- Companions in `comp_d1_row0` vanish when the spectator is not
in row `2u + 3`. -/
lemma comp_d1_companions_dead (x u t1 : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 ≠ 2 * u + 3) :
    lam (2 * u, x) (2 * u + 1, t1) s (x, x + u + 1, x + u + 1) = 0 ∧
    lam (2 * u, x) (2 * u + 1, t1) s (x, x + u, x + u + 2) = 0 := by
  constructor
  · have hbp : (x, x + (u + 1), x + (u + 1)) =
        (x, x + u + 1, x + u + 1) := by
      clear * - x u; decide +revert
    rw [← hbp]
    refine dead_d0_kill2 heq x (u + 1) ?_ ?_ ?_ <;>
      · have e : (2 : Fin 5) * (u + 1) + 1 = 2 * u + 3 := by
          clear * - u; decide +revert
        rw [e]
        first
          | exact hs
          | (clear * - u; decide +revert)
  · exact dead_d2_kill2 heq x u
      (by clear * - u; decide +revert)
      (by clear * - u; decide +revert) hs

include halt0 halt hcyc heq hpar
lemma det_d1_001 (x u t0a t0b t1 : Fin 5) :
    lam (2 * u, t0a) (2 * u, t0b) (2 * u + 1, t1)
      (x, x + u, x + u + 1) = 0 := by
  rw [← hcyc (2 * u, t0a) (2 * u, t0b) (2 * u + 1, t1)
      (x, x + u, x + u + 1),
    comp_d1_row1 heq x u t0b t1
      (s := (2 * u, t0a)) (by clear * - u; decide +revert)]
  refine rep_zero' halt0 halt hcyc hpar ?_
  rw [repBool_d1]
  simp [repCnt, repEx, fin5_add_left_ne]

include halt0 halt hcyc heq hpar
lemma det_d1_011 (x u t0 t1a t1b : Fin 5) :
    lam (2 * u, t0) (2 * u + 1, t1a) (2 * u + 1, t1b)
      (x, x + u, x + u + 1) = 0 := by
  have hcomp := comp_d1_companions_dead heq x u t1a
    (s := (2 * u + 1, t1b)) (by clear * - u; decide +revert)
  rw [comp_d1_row0 heq x u t0 t1a
    (s := (2 * u + 1, t1b)) (by clear * - u; decide +revert)
    (fun _ => hcomp.1) (fun _ => hcomp.2)]
  refine rep_zero' halt0 halt hcyc hpar ?_
  rw [repBool_d1]
  simp [repCnt, repEx, fin5_add_left_ne]

include halt0 halt hcyc heq hpar
lemma det_d1_0124 (x u t0 t1 : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 = 2 * u + 2 ∨ s.1 = 2 * u + 4) :
    lam (2 * u, t0) (2 * u + 1, t1) s (x, x + u, x + u + 1) = 0 := by
  have hs0 : s.1 ≠ 2 * u := by
    rcases hs with h | h <;> rw [h] <;>
      (clear * - u; decide +revert)
  have hs1 : s.1 ≠ 2 * u + 1 := by
    rcases hs with h | h <;> rw [h] <;>
      (clear * - u; decide +revert)
  have hs3 : s.1 ≠ 2 * u + 3 := by
    rcases hs with h | h <;> rw [h] <;>
      (clear * - u; decide +revert)
  have hcomp := comp_d1_companions_dead heq x u x (s := s) hs3
  rw [comp_d1_row1 heq x u t0 t1 hs1,
    comp_d1_row0 heq x u t0 x hs0 (fun _ => hcomp.1)
      (fun _ => hcomp.2)]
  refine rep_zero' halt0 halt hcyc hpar ?_
  rcases hs with h | h <;> rw [repBool_d1] <;>
    simp [repCnt, repEx, fin5_add_left_ne, h]

include halt0 halt hcyc heq hpar
lemma det_d1_013 (x u t0 t1 t3 : Fin 5) :
    lam (2 * u, t0) (2 * u + 1, t1) (2 * u + 3, t3)
      (x, x + u, x + u + 1) = 0 := by
  rw [comp_d1_row1 heq x u t0 t1
    (s := (2 * u + 3, t3)) (by clear * - u; decide +revert)]
  by_cases ht0 : t0 = x ∨ t0 = x + 1 ∨ t0 = x + 2
  · refine rep_zero' halt0 halt hcyc hpar ?_
    rcases ht0 with rfl | rfl | rfl <;> rw [repBool_d1] <;>
      simp [repCnt, repEx, fin5_add_left_ne]
  · push Not at ht0
    rw [comp_d1_row0 heq x u t0 x
      (s := (2 * u + 3, t3)) (by clear * - u; decide +revert)
      (fun h => absurd h ht0.2.1) (fun h => absurd h ht0.2.2)]
    refine rep_zero' halt0 halt hcyc hpar ?_
    rw [repBool_d1]
    simp [repCnt, repEx, fin5_add_left_ne]

include halt0 halt hcyc heq hpar
/-- `δ = 0`, one row-`1` point off the star coordinate: determined
by two `δ = 4` coefficients.  (The star case is per-profile below;
there is no such formula at `t1 = x + 2`.) -/
lemma det_d0_one_ne (x u t1 : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u + 1) (h2 : s2.1 ≠ 2 * u + 1)
    (ht1 : t1 ≠ x + 2) :
    lam (2 * u + 1, t1) s1 s2 (x, x + u, x + u) = 0 := by
  rw [det_d0 heq x u t1 h1 h2 ht1,
    det_d4_one halt0 halt hcyc heq hpar x u (x + 2) h1 h2,
    det_d4_one halt0 halt hcyc heq hpar x u t1 h1 h2, sub_zero]

include halt0 halt hcyc heq hpar
/-- `δ = 2`, one row-`3` point off the star coordinate. -/
lemma det_d2_one_ne (x u t3 : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u + 3) (h2 : s2.1 ≠ 2 * u + 3)
    (ht3 : t3 ≠ x + 1) :
    lam s1 s2 (2 * u + 3, t3) (x, x + u, x + u + 2) = 0 := by
  have hd3 : ∀ t : Fin 5,
      lam s1 s2 (2 * u + 3, t) (x, x + u - 1, x + u + 2) = 0 := by
    intro t
    have hbp : (x, x + (u - 1), x + (u - 1) + 3) =
        (x, x + u - 1, x + u + 2) := by
      clear * - x u; decide +revert
    have hrow : (2 : Fin 5) * (u - 1) = 2 * u + 3 := by
      clear * - u; decide +revert
    rw [← hbp, ← hrow, hcyc (2 * (u - 1), t) s1 s2
      (x, x + (u - 1), x + (u - 1) + 3)]
    exact det_d3_one halt0 halt hcyc heq hpar x (u - 1) t
      (by rw [hrow]; exact h1) (by rw [hrow]; exact h2)
  rw [det_d2 heq x u t3 h1 h2 ht3, hd3 (x + 1), hd3 t3, sub_zero]

include halt0 halt hcyc heq hpar
/-- RHS of `comp_E` when it is not a representative: a `δ = 2`
coefficient at `u - 1` whose row-`3'` point is at `x + 2 ≠ x + 1`. -/
lemma det_d2_ne_at_compE (x u : Fin 5) {s1 s2 : Fin 5 × Fin 5}
    (h1 : s1.1 ≠ 2 * u + 1) (h2 : s2.1 ≠ 2 * u + 1) :
    lam (2 * u + 1, x + 2) s1 s2 (x, x + u - 1, x + u + 1) = 0 := by
  have hrow : (2 : Fin 5) * (u - 1) + 3 = 2 * u + 1 := by
    clear * - u; decide +revert
  have hbp : (x, x + (u - 1), x + (u - 1) + 2) =
      (x, x + u - 1, x + u + 1) := by
    clear * - x u; decide +revert
  rw [← hcyc (2 * u + 1, x + 2) s1 s2 (x, x + u - 1, x + u + 1),
    ← hrow, ← hbp]
  exact det_d2_one_ne halt0 halt hcyc heq hpar x (u - 1) (x + 2)
    (by rw [hrow]; exact h1) (by rw [hrow]; exact h2)
    (by clear * - x; decide +revert)

include halt0 halt hcyc heq hpar
/-- RHS of `comp_F`: a `δ = 0` coefficient at `u + 1` whose
row-`1'` point `(2u+3, x+1)` is off the star `x + 2`. -/
lemma det_d0_ne_at_compF (x u : Fin 5) {s : Fin 5 × Fin 5}
    (hs : s.1 ≠ 2 * u + 3) :
    lam (2 * u, x + 2) s (2 * u + 3, x + 1)
      (x, x + u + 1, x + u + 1) = 0 := by
  have hrow : (2 : Fin 5) * (u + 1) + 1 = 2 * u + 3 := by
    clear * - u; decide +revert
  have hbp : (x, x + (u + 1), x + (u + 1)) =
      (x, x + u + 1, x + u + 1) := by
    clear * - x u; decide +revert
  rw [hcyc (2 * u + 3, x + 1) (2 * u, x + 2) s
      (x, x + u + 1, x + u + 1), ← hrow, ← hbp]
  exact det_d0_one_ne halt0 halt hcyc heq hpar x (u + 1) (x + 1)
    (s1 := (2 * u, x + 2)) (s2 := s)
    (by clear * - u; decide +revert)
    (by rw [hrow]; exact hs)
    (by clear * - x; decide +revert)

include halt0 halt hcyc heq hpar
/-- RHS terms of `det_d0_alt` in profile 134: `δ = 1` profile 013
at `u - 1`. -/
lemma det_d1_013_shift (x u t3 t4 : Fin 5) :
    lam (2 * u + 1, x + 2) (2 * u + 3, t3) (2 * u + 4, t4)
      (x, x + u - 1, x + u) = 0 := by
  have h0 : (2 : Fin 5) * (u - 1) = 2 * u + 3 := by
    clear * - u; decide +revert
  have h1 : (2 : Fin 5) * (u - 1) + 1 = 2 * u + 4 := by
    clear * - u; decide +revert
  have h3 : (2 : Fin 5) * (u - 1) + 3 = 2 * u + 1 := by
    clear * - u; decide +revert
  have hbp : (x, x + (u - 1), x + (u - 1) + 1) =
      (x, x + u - 1, x + u) := by
    clear * - x u; decide +revert
  rw [← hcyc (2 * u + 1, x + 2) (2 * u + 3, t3) (2 * u + 4, t4)
      (x, x + u - 1, x + u), ← h0, ← h1, ← h3, ← hbp]
  exact det_d1_013 halt0 halt hcyc heq hpar x (u - 1) t3 t4 (x + 2)

include halt0 halt hcyc heq hpar
lemma det_d0_113 (x u t1a t1b t3 : Fin 5) :
    lam (2 * u + 1, t1a) (2 * u + 1, t1b) (2 * u + 3, t3)
      (x, x + u, x + u) = 0 := by
  by_cases ht3 : t3 = x + 1
  · exact rep_zero' halt0 halt hcyc hpar
      ((rep_d0_113 x u t1a t1b t3).mpr ht3)
  · by_cases ht3' : t3 = x + 2
    · subst ht3'
      rw [comp_E heq x u t1a (s := (2 * u + 1, t1b))
        (by clear * - u; decide +revert)
        (fun h => absurd h (by clear * - u; decide +revert))]
      exact rep_zero' halt0 halt hcyc hpar
        (rep_d2_033_compE x u t1a t1b)
    · refine dead_d0_kill3 heq x u
        (by clear * - u; decide +revert)
        (by clear * - u; decide +revert)
        (by clear * - u; decide +revert) ?_
      intro p hmem hrow
      rcases hmem with rfl | rfl | rfl
      · exact absurd hrow (by clear * - u; decide +revert)
      · exact absurd hrow (by clear * - u; decide +revert)
      · exact ⟨ht3, ht3'⟩

include halt0 halt hcyc heq hpar
lemma det_d0_133 (x u t1 t3a t3b : Fin 5) :
    lam (2 * u + 1, t1) (2 * u + 3, t3a) (2 * u + 3, t3b)
      (x, x + u, x + u) = 0 := by
  by_cases ht1 : t1 = x + 2
  · subst ht1
    by_cases h1 : t3a = x + 1 ∨ t3b = x + 1
    · exact rep_zero' halt0 halt hcyc hpar
        ((rep_d0_133 x u (x + 2) t3a t3b).mpr ⟨rfl, h1⟩)
    · push Not at h1
      by_cases h2 : t3a = x + 2 ∨ t3b = x + 2
      · rcases h2 with rfl | rfl
        · by_cases hb : t3b = x + 2
          · subst hb
            exact lam_diag23 halt hcyc _ _ _ halt0
          · have hcomp := comp_E heq x u (x + 2)
              (s := (2 * u + 3, t3b))
              (by clear * - u; decide +revert)
              (fun _ => ⟨h1.2, hb⟩)
            have hanti := lam_swap23 halt hcyc (2 * u + 1, x + 2)
              (2 * u + 3, x + 2) (2 * u + 3, t3b) (x, x + u, x + u)
            rw [hcomp, det_d2_ne_at_compE halt0 halt hcyc heq hpar
              x u (s1 := (2 * u + 3, t3b)) (s2 := (2 * u + 3, x + 1))
              (by clear * - u; decide +revert)
              (by clear * - u; decide +revert)] at hanti
            exact neg_eq_zero.mp hanti.symm
        · by_cases ha : t3a = x + 2
          · subst ha
            exact lam_diag23 halt hcyc _ _ _ halt0
          · rw [comp_E heq x u (x + 2) (s := (2 * u + 3, t3a))
              (by clear * - u; decide +revert)
              (fun _ => ⟨h1.1, ha⟩)]
            exact det_d2_ne_at_compE halt0 halt hcyc heq hpar x u
              (s1 := (2 * u + 3, t3a)) (s2 := (2 * u + 3, x + 1))
              (by clear * - u; decide +revert)
              (by clear * - u; decide +revert)
      · push Not at h2
        refine dead_d0_kill3 heq x u
            (by clear * - u; decide +revert)
            (by clear * - u; decide +revert)
            (by clear * - u; decide +revert) ?_
        intro p hmem hrow
        rcases hmem with rfl | rfl | rfl
        · exact absurd hrow (by clear * - u; decide +revert)
        · exact ⟨h1.1, h2.1⟩
        · exact ⟨h1.2, h2.2⟩
  · exact det_d0_one_ne halt0 halt hcyc heq hpar x u t1
      (s1 := (2 * u + 3, t3a)) (s2 := (2 * u + 3, t3b))
      (by clear * - u; decide +revert)
      (by clear * - u; decide +revert) ht1

include halt0 halt hcyc heq hpar
lemma det_d0_013 (x u t1 t0 t3 : Fin 5) :
    lam (2 * u + 1, t1) (2 * u, t0) (2 * u + 3, t3)
      (x, x + u, x + u) = 0 := by
  by_cases ht1 : t1 = x + 2
  · subst ht1
    by_cases h3 : t3 = x + 1
    · exact rep_zero' halt0 halt hcyc hpar
        ((rep_d0_013 x u (x + 2) t0 t3).mpr ⟨rfl, h3⟩)
    · by_cases h3' : t3 = x + 2
      · subst h3'
        rw [comp_E heq x u (x + 2) (s := (2 * u, t0))
          (by clear * - u; decide +revert)
          (fun h => absurd h (by clear * - u; decide +revert))]
        exact det_d2_ne_at_compE halt0 halt hcyc heq hpar x u
          (s1 := (2 * u, t0)) (s2 := (2 * u + 3, x + 1))
          (by clear * - u; decide +revert)
          (by clear * - u; decide +revert)
      · refine dead_d0_kill3 heq x u
          (by clear * - u; decide +revert)
          (by clear * - u; decide +revert)
          (by clear * - u; decide +revert) ?_
        intro p hmem hrow
        rcases hmem with rfl | rfl | rfl
        · exact absurd hrow (by clear * - u; decide +revert)
        · exact absurd hrow (by clear * - u; decide +revert)
        · exact ⟨h3, h3'⟩
  · exact det_d0_one_ne halt0 halt hcyc heq hpar x u t1
      (s1 := (2 * u, t0)) (s2 := (2 * u + 3, t3))
      (by clear * - u; decide +revert)
      (by clear * - u; decide +revert) ht1

include halt0 halt hcyc heq hpar
lemma det_d0_123 (x u t1 t2 t3 : Fin 5) :
    lam (2 * u + 1, t1) (2 * u + 2, t2) (2 * u + 3, t3)
      (x, x + u, x + u) = 0 := by
  by_cases ht1 : t1 = x + 2
  · subst ht1
    by_cases h3 : t3 = x + 1
    · exact rep_zero' halt0 halt hcyc hpar
        ((rep_d0_123 x u (x + 2) t2 t3).mpr ⟨rfl, h3⟩)
    · by_cases h3' : t3 = x + 2
      · subst h3'
        rw [comp_E heq x u (x + 2) (s := (2 * u + 2, t2))
          (by clear * - u; decide +revert)
          (fun h => absurd h (by clear * - u; decide +revert))]
        exact det_d2_ne_at_compE halt0 halt hcyc heq hpar x u
          (s1 := (2 * u + 2, t2)) (s2 := (2 * u + 3, x + 1))
          (by clear * - u; decide +revert)
          (by clear * - u; decide +revert)
      · refine dead_d0_kill3 heq x u
          (by clear * - u; decide +revert)
          (by clear * - u; decide +revert)
          (by clear * - u; decide +revert) ?_
        intro p hmem hrow
        rcases hmem with rfl | rfl | rfl
        · exact absurd hrow (by clear * - u; decide +revert)
        · exact absurd hrow (by clear * - u; decide +revert)
        · exact ⟨h3, h3'⟩
  · exact det_d0_one_ne halt0 halt hcyc heq hpar x u t1
      (s1 := (2 * u + 2, t2)) (s2 := (2 * u + 3, t3))
      (by clear * - u; decide +revert)
      (by clear * - u; decide +revert) ht1

include halt0 halt hcyc heq hpar
lemma det_d0_134 (x u t1 t3 t4 : Fin 5) :
    lam (2 * u + 1, t1) (2 * u + 3, t3) (2 * u + 4, t4)
      (x, x + u, x + u) = 0 := by
  by_cases ht1 : t1 = x + 2
  · subst ht1
    by_cases h3 : t3 = x + 1 ∨ t3 = x + 2
    · exact rep_zero' halt0 halt hcyc hpar
        ((rep_d0_134 x u (x + 2) t3 t4).mpr ⟨rfl, h3⟩)
    · push Not at h3
      rw [det_d0_alt heq x u (x + 2) t3 (s := (2 * u + 4, t4))
        (by clear * - u; decide +revert) h3.1 h3.2,
        det_d1_013_shift halt0 halt hcyc heq hpar x u (x + 1) t4,
        det_d1_013_shift halt0 halt hcyc heq hpar x u t3 t4,
        sub_zero]
  · exact det_d0_one_ne halt0 halt hcyc heq hpar x u t1
      (s1 := (2 * u + 3, t3)) (s2 := (2 * u + 4, t4))
      (by clear * - u; decide +revert)
      (by clear * - u; decide +revert) ht1

include halt0 halt hcyc heq hpar
lemma det_d2_033 (x u t0 t3a t3b : Fin 5) :
    lam (2 * u, t0) (2 * u + 3, t3a) (2 * u + 3, t3b)
      (x, x + u, x + u + 2) = 0 := by
  by_cases h0 : t0 = x + 1 ∨ t0 = x + 2
  · exact rep_zero' halt0 halt hcyc hpar
      ((rep_d2_033 x u t0 t3a t3b).mpr h0)
  · push Not at h0
    refine dead_d2_kill3 heq x u
        (by clear * - u; decide +revert)
        (by clear * - u; decide +revert)
        (by clear * - u; decide +revert) ?_
    intro p hmem hrow
    rcases hmem with rfl | rfl | rfl
    · exact ⟨h0.1, h0.2⟩
    · exact absurd hrow (by clear * - u; decide +revert)
    · exact absurd hrow (by clear * - u; decide +revert)

include halt0 halt hcyc heq hpar
lemma det_d2_003 (x u t0a t0b t3 : Fin 5) :
    lam (2 * u, t0a) (2 * u, t0b) (2 * u + 3, t3)
      (x, x + u, x + u + 2) = 0 := by
  by_cases ht3 : t3 = x + 1
  · subst ht3
    by_cases h2 : t0a = x + 2 ∨ t0b = x + 2
    · exact rep_zero' halt0 halt hcyc hpar
        ((rep_d2_003 x u t0a t0b (x + 1)).mpr ⟨rfl, h2⟩)
    · push Not at h2
      by_cases h1 : t0a = x + 1 ∨ t0b = x + 1
      · rcases h1 with rfl | rfl
        · by_cases hb : t0b = x + 1
          · subst hb
            exact halt0 _ _ _
          · rw [comp_F heq x u (s := (2 * u, t0b))
              (by clear * - u; decide +revert)
              (fun _ => ⟨hb, h2.2⟩)]
            exact det_d0_ne_at_compF halt0 halt hcyc heq hpar x u
              (s := (2 * u, t0b))
              (by clear * - u; decide +revert)
        · by_cases ha : t0a = x + 1
          · subst ha
            exact halt0 _ _ _
          · have hcomp := comp_F heq x u (s := (2 * u, t0a))
              (by clear * - u; decide +revert)
              (fun _ => ⟨ha, h2.1⟩)
            have hanti := halt (2 * u, x + 1) (2 * u, t0a)
              (2 * u + 3, x + 1) (x, x + u, x + u + 2)
            rw [hcomp, det_d0_ne_at_compF halt0 halt hcyc heq hpar
              x u (s := (2 * u, t0a))
              (by clear * - u; decide +revert)] at hanti
            simpa using hanti
      · push Not at h1
        refine dead_d2_kill3 heq x u
            (by clear * - u; decide +revert)
            (by clear * - u; decide +revert)
            (by clear * - u; decide +revert) ?_
        intro p hmem hrow
        rcases hmem with rfl | rfl | rfl
        · exact ⟨h1.1, h2.1⟩
        · exact ⟨h1.2, h2.2⟩
        · exact absurd hrow (by clear * - u; decide +revert)
  · exact det_d2_one_ne halt0 halt hcyc heq hpar x u t3
      (s1 := (2 * u, t0a)) (s2 := (2 * u, t0b))
      (by clear * - u; decide +revert)
      (by clear * - u; decide +revert) ht3

include halt0 halt hcyc heq hpar
lemma det_d2_013 (x u t0 t1 t3 : Fin 5) :
    lam (2 * u, t0) (2 * u + 1, t1) (2 * u + 3, t3)
      (x, x + u, x + u + 2) = 0 := by
  by_cases ht3 : t3 = x + 1
  · subst ht3
    by_cases h0 : t0 = x + 1 ∨ t0 = x + 2
    · exact rep_zero' halt0 halt hcyc hpar
        ((rep_d2_013 x u t0 t1 (x + 1)).mpr ⟨rfl, h0⟩)
    · push Not at h0
      rw [det_d2_alt heq x u t0 (s := (2 * u + 1, t1))
        (by clear * - u; decide +revert) h0.1 h0.2,
        det_d1_013 halt0 halt hcyc heq hpar x u (x + 2) t1 (x + 1),
        det_d1_013 halt0 halt hcyc heq hpar x u t0 t1 (x + 1),
        sub_zero]
  · exact det_d2_one_ne halt0 halt hcyc heq hpar x u t3
      (s1 := (2 * u, t0)) (s2 := (2 * u + 1, t1))
      (by clear * - u; decide +revert)
      (by clear * - u; decide +revert) ht3

include halt0 halt hcyc heq hpar
lemma det_d2_023 (x u t0 t2 t3 : Fin 5) :
    lam (2 * u, t0) (2 * u + 2, t2) (2 * u + 3, t3)
      (x, x + u, x + u + 2) = 0 := by
  by_cases ht3 : t3 = x + 1
  · subst ht3
    by_cases h0 : t0 = x + 2
    · exact rep_zero' halt0 halt hcyc hpar
        ((rep_d2_023 x u t0 t2 (x + 1)).mpr ⟨rfl, h0⟩)
    · by_cases h0' : t0 = x + 1
      · subst h0'
        rw [comp_F heq x u (s := (2 * u + 2, t2))
          (by clear * - u; decide +revert)
          (fun h => absurd h (by clear * - u; decide +revert))]
        exact det_d0_ne_at_compF halt0 halt hcyc heq hpar x u
          (s := (2 * u + 2, t2)) (by clear * - u; decide +revert)
      · refine dead_d2_kill3 heq x u
          (by clear * - u; decide +revert)
          (by clear * - u; decide +revert)
          (by clear * - u; decide +revert) ?_
        intro p hmem hrow
        rcases hmem with rfl | rfl | rfl
        · exact ⟨h0', h0⟩
        · exact absurd hrow (by clear * - u; decide +revert)
        · exact absurd hrow (by clear * - u; decide +revert)
  · exact det_d2_one_ne halt0 halt hcyc heq hpar x u t3
      (s1 := (2 * u, t0)) (s2 := (2 * u + 2, t2))
      (by clear * - u; decide +revert)
      (by clear * - u; decide +revert) ht3

include halt0 halt hcyc heq hpar
lemma det_d2_034 (x u t0 t4 t3 : Fin 5) :
    lam (2 * u, t0) (2 * u + 4, t4) (2 * u + 3, t3)
      (x, x + u, x + u + 2) = 0 := by
  by_cases ht3 : t3 = x + 1
  · subst ht3
    by_cases h0 : t0 = x + 2
    · exact rep_zero' halt0 halt hcyc hpar
        ((rep_d2_034 x u t0 t4 (x + 1)).mpr ⟨rfl, h0⟩)
    · by_cases h0' : t0 = x + 1
      · subst h0'
        rw [comp_F heq x u (s := (2 * u + 4, t4))
          (by clear * - u; decide +revert)
          (fun h => absurd h (by clear * - u; decide +revert))]
        exact det_d0_ne_at_compF halt0 halt hcyc heq hpar x u
          (s := (2 * u + 4, t4)) (by clear * - u; decide +revert)
      · refine dead_d2_kill3 heq x u
          (by clear * - u; decide +revert)
          (by clear * - u; decide +revert)
          (by clear * - u; decide +revert) ?_
        intro p hmem hrow
        rcases hmem with rfl | rfl | rfl
        · exact ⟨h0', h0⟩
        · exact absurd hrow (by clear * - u; decide +revert)
        · exact absurd hrow (by clear * - u; decide +revert)
  · exact det_d2_one_ne halt0 halt hcyc heq hpar x u t3
      (s1 := (2 * u, t0)) (s2 := (2 * u + 4, t4))
      (by clear * - u; decide +revert)
      (by clear * - u; decide +revert) ht3

end KernelDet120

/-! ### Kernel determination -/

set_option maxHeartbeats 0 in
lemma kernel_det {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F}
    (halt0 : ∀ a b bp, lam a a b bp = 0)
    (halt : ∀ a b c bp, lam b a c bp = -lam a b c bp)
    (hcyc : ∀ a b c bp, lam b c a bp = lam a b c bp)
    (heq : ∀ a1 a2 a3 a4 c,
      (∑ bp, lam a2 a3 a4 bp * Tval F bp a1 c) -
        (∑ bp, lam a1 a3 a4 bp * Tval F bp a2 c) +
        (∑ bp, lam a1 a2 a4 bp * Tval F bp a3 c) -
        (∑ bp, lam a1 a2 a3 bp * Tval F bp a4 c) = 0)
    (hpar : paramMap F lam = 0) :
    lam = 0 := by
  funext a b c bp
  simp only [Pi.zero_apply]
  obtain ⟨y1, t1⟩ := a
  obtain ⟨y2, t2⟩ := b
  obtain ⟨y3, t3⟩ := c
  obtain ⟨x, ax, bx⟩ := bp
  set u := ax - x with hu
  have hax : ax = x + u := by
    rw [hu]; clear * - x ax; decide +revert
  have hbx : bx = x + u + (bx - ax) := by
    rw [hu]; clear * - x ax bx; decide +revert
  rw [hax, hbx]
  have hdelta : bx - ax = 0 ∨ bx - ax = 1 ∨ bx - ax = 2 ∨
      bx - ax = 3 ∨ bx - ax = 4 := by
    clear * - bx ax; decide +revert
  rcases hdelta with hd | hd | hd | hd | hd <;> rw [hd]
  · -- δ = 0
    have e0 : x + u + (0 : Fin 5) = x + u := by simp
    rw [e0]
    have hpat :
        (y1 ≠ 2 * u + 1 ∧ y2 ≠ 2 * u + 1 ∧ y3 ≠ 2 * u + 1) ∨
        (y1 ≠ 2 * u + 3 ∧ y2 ≠ 2 * u + 3 ∧ y3 ≠ 2 * u + 3) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 2 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 2) ∨
        (y1 = 2 * u + 2 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 2 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 2) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 2 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 4) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 4 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 4) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 4 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 4 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 4 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 1) := by
      clear_value u
      clear * - y1 y2 y3 u
      have key : ∀ y u : Fin 5, y = 2 * u ∨ y = 2 * u + 1 ∨
            y = 2 * u + 2 ∨ y = 2 * u + 3 ∨ y = 2 * u + 4 := by
        decide +revert
      rcases key y1 u with rfl | rfl | rfl | rfl | rfl <;>
        rcases key y2 u with rfl | rfl | rfl | rfl | rfl <;>
        rcases key y3 u with rfl | rfl | rfl | rfl | rfl <;>
        decide +revert
    rcases hpat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (try simp only [add_zero])
    · exact dead_d0_kill2 heq x u h1 h2 h3
    · exact dead_d0_kill1 heq x u h1 h2 h3
    · -- rows [1, 1, 3]
      exact det_d0_113 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [1, 3, 1]
      have h := det_d0_113 halt0 halt hcyc heq hpar x u t1 t3 t2
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t1) (2 * u + 3, t2) (2 * u + 1, t3) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [3, 1, 1]
      rw [← hcyc (2 * u + 3, t1) (2 * u + 1, t2) (2 * u + 1, t3) (x, x + u, x + u)]
      exact det_d0_113 halt0 halt hcyc heq hpar x u t2 t3 t1
    · -- rows [1, 3, 3]
      exact det_d0_133 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [3, 1, 3]
      rw [← hcyc (2 * u + 3, t1) (2 * u + 1, t2) (2 * u + 3, t3) (x, x + u, x + u)]
      have h := det_d0_133 halt0 halt hcyc heq hpar x u t2 t1 t3
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t2) (2 * u + 3, t3) (2 * u + 3, t1) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [3, 3, 1]
      rw [hcyc (2 * u + 1, t3) (2 * u + 3, t1) (2 * u + 3, t2) (x, x + u, x + u)]
      exact det_d0_133 halt0 halt hcyc heq hpar x u t3 t1 t2
    · -- rows [0, 1, 3]
      rw [← hcyc (2 * u, t1) (2 * u + 1, t2) (2 * u + 3, t3) (x, x + u, x + u)]
      have h := det_d0_013 halt0 halt hcyc heq hpar x u t2 t1 t3
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t2) (2 * u + 3, t3) (2 * u, t1) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [0, 3, 1]
      rw [hcyc (2 * u + 1, t3) (2 * u, t1) (2 * u + 3, t2) (x, x + u, x + u)]
      exact det_d0_013 halt0 halt hcyc heq hpar x u t3 t1 t2
    · -- rows [1, 0, 3]
      exact det_d0_013 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [1, 3, 0]
      have h := det_d0_013 halt0 halt hcyc heq hpar x u t1 t3 t2
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t1) (2 * u + 3, t2) (2 * u, t3) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [3, 0, 1]
      rw [hcyc (2 * u + 1, t3) (2 * u + 3, t1) (2 * u, t2) (x, x + u, x + u)]
      have h := det_d0_013 halt0 halt hcyc heq hpar x u t3 t2 t1
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t3) (2 * u + 3, t1) (2 * u, t2) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [3, 1, 0]
      rw [← hcyc (2 * u + 3, t1) (2 * u + 1, t2) (2 * u, t3) (x, x + u, x + u)]
      exact det_d0_013 halt0 halt hcyc heq hpar x u t2 t3 t1
    · -- rows [1, 2, 3]
      exact det_d0_123 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [1, 3, 2]
      have h := det_d0_123 halt0 halt hcyc heq hpar x u t1 t3 t2
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t1) (2 * u + 3, t2) (2 * u + 2, t3) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [2, 1, 3]
      rw [← hcyc (2 * u + 2, t1) (2 * u + 1, t2) (2 * u + 3, t3) (x, x + u, x + u)]
      have h := det_d0_123 halt0 halt hcyc heq hpar x u t2 t1 t3
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t2) (2 * u + 3, t3) (2 * u + 2, t1) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [2, 3, 1]
      rw [hcyc (2 * u + 1, t3) (2 * u + 2, t1) (2 * u + 3, t2) (x, x + u, x + u)]
      exact det_d0_123 halt0 halt hcyc heq hpar x u t3 t1 t2
    · -- rows [3, 1, 2]
      rw [← hcyc (2 * u + 3, t1) (2 * u + 1, t2) (2 * u + 2, t3) (x, x + u, x + u)]
      exact det_d0_123 halt0 halt hcyc heq hpar x u t2 t3 t1
    · -- rows [3, 2, 1]
      rw [hcyc (2 * u + 1, t3) (2 * u + 3, t1) (2 * u + 2, t2) (x, x + u, x + u)]
      have h := det_d0_123 halt0 halt hcyc heq hpar x u t3 t2 t1
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t3) (2 * u + 3, t1) (2 * u + 2, t2) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 3, 4]
      exact det_d0_134 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [1, 4, 3]
      have h := det_d0_134 halt0 halt hcyc heq hpar x u t1 t3 t2
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t1) (2 * u + 4, t2) (2 * u + 3, t3) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [3, 1, 4]
      rw [← hcyc (2 * u + 3, t1) (2 * u + 1, t2) (2 * u + 4, t3) (x, x + u, x + u)]
      have h := det_d0_134 halt0 halt hcyc heq hpar x u t2 t1 t3
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t2) (2 * u + 4, t3) (2 * u + 3, t1) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [3, 4, 1]
      rw [hcyc (2 * u + 1, t3) (2 * u + 3, t1) (2 * u + 4, t2) (x, x + u, x + u)]
      exact det_d0_134 halt0 halt hcyc heq hpar x u t3 t1 t2
    · -- rows [4, 1, 3]
      rw [← hcyc (2 * u + 4, t1) (2 * u + 1, t2) (2 * u + 3, t3) (x, x + u, x + u)]
      exact det_d0_134 halt0 halt hcyc heq hpar x u t2 t3 t1
    · -- rows [4, 3, 1]
      rw [hcyc (2 * u + 1, t3) (2 * u + 4, t1) (2 * u + 3, t2) (x, x + u, x + u)]
      have h := det_d0_134 halt0 halt hcyc heq hpar x u t3 t2 t1
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t3) (2 * u + 4, t1) (2 * u + 3, t2) (x, x + u, x + u)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
  · -- δ = 1
    have hpat :
        ((y1 ≠ 2 * u + 0 ∧ y2 ≠ 2 * u + 0 ∧ y3 ≠ 2 * u + 0) ∨
          (y1 ≠ 2 * u + 1 ∧ y2 ≠ 2 * u + 1 ∧ y3 ≠ 2 * u + 1)) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 2) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 2 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 2) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 2 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 2 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 2 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 4) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 4 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 4) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 4 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 4 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 4 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 0) := by
      clear_value u
      clear * - y1 y2 y3 u
      have key : ∀ y u : Fin 5, y = 2 * u ∨ y = 2 * u + 1 ∨
            y = 2 * u + 2 ∨ y = 2 * u + 3 ∨ y = 2 * u + 4 := by
        decide +revert
      rcases key y1 u with rfl | rfl | rfl | rfl | rfl <;>
        rcases key y2 u with rfl | rfl | rfl | rfl | rfl <;>
        rcases key y3 u with rfl | rfl | rfl | rfl | rfl <;>
        decide +revert
    rcases hpat with hrow | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (try simp only [add_zero])
    · exact dead_d1 heq x u (by simpa using hrow)
    · -- rows [0, 0, 1]
      exact det_d1_001 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [0, 1, 0]
      have h := det_d1_001 halt0 halt hcyc heq hpar x u t1 t3 t2
      have hanti := lam_swap23 halt hcyc (2 * u, t1) (2 * u + 1, t2) (2 * u, t3) (x, x + u, x + u + 1)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 0, 0]
      rw [← hcyc (2 * u + 1, t1) (2 * u, t2) (2 * u, t3) (x, x + u, x + u + 1)]
      exact det_d1_001 halt0 halt hcyc heq hpar x u t2 t3 t1
    · -- rows [0, 1, 1]
      exact det_d1_011 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [1, 0, 1]
      have h := det_d1_011 halt0 halt hcyc heq hpar x u t2 t1 t3
      have hanti := halt (2 * u + 1, t1) (2 * u, t2) (2 * u + 1, t3) (x, x + u, x + u + 1)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 1, 0]
      rw [hcyc (2 * u, t3) (2 * u + 1, t1) (2 * u + 1, t2) (x, x + u, x + u + 1)]
      exact det_d1_011 halt0 halt hcyc heq hpar x u t3 t1 t2
    · -- rows [0, 1, 2]
      exact det_d1_0124 halt0 halt hcyc heq hpar x u t1 t2 (s := (2 * u + 2, t3)) (Or.inl rfl)
    · -- rows [0, 2, 1]
      have h := det_d1_0124 halt0 halt hcyc heq hpar x u t1 t3 (s := (2 * u + 2, t2)) (Or.inl rfl)
      have hanti := lam_swap23 halt hcyc (2 * u, t1) (2 * u + 2, t2) (2 * u + 1, t3) (x, x + u, x + u + 1)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 0, 2]
      have h := det_d1_0124 halt0 halt hcyc heq hpar x u t2 t1 (s := (2 * u + 2, t3)) (Or.inl rfl)
      have hanti := halt (2 * u + 1, t1) (2 * u, t2) (2 * u + 2, t3) (x, x + u, x + u + 1)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 2, 0]
      rw [hcyc (2 * u, t3) (2 * u + 1, t1) (2 * u + 2, t2) (x, x + u, x + u + 1)]
      exact det_d1_0124 halt0 halt hcyc heq hpar x u t3 t1 (s := (2 * u + 2, t2)) (Or.inl rfl)
    · -- rows [2, 0, 1]
      rw [← hcyc (2 * u + 2, t1) (2 * u, t2) (2 * u + 1, t3) (x, x + u, x + u + 1)]
      exact det_d1_0124 halt0 halt hcyc heq hpar x u t2 t3 (s := (2 * u + 2, t1)) (Or.inl rfl)
    · -- rows [2, 1, 0]
      have h := det_d1_0124 halt0 halt hcyc heq hpar x u t3 t2 (s := (2 * u + 2, t1)) (Or.inl rfl)
      rw [halt (2 * u + 1, t2) (2 * u, t3) (2 * u + 2, t1) (x, x + u, x + u + 1), hcyc (2 * u + 2, t1) (2 * u + 1, t2) (2 * u, t3) (x, x + u, x + u + 1)] at h
      exact neg_eq_zero.mp h
    · -- rows [0, 1, 3]
      exact det_d1_013 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [0, 3, 1]
      have h := det_d1_013 halt0 halt hcyc heq hpar x u t1 t3 t2
      have hanti := lam_swap23 halt hcyc (2 * u, t1) (2 * u + 3, t2) (2 * u + 1, t3) (x, x + u, x + u + 1)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 0, 3]
      have h := det_d1_013 halt0 halt hcyc heq hpar x u t2 t1 t3
      have hanti := halt (2 * u + 1, t1) (2 * u, t2) (2 * u + 3, t3) (x, x + u, x + u + 1)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 3, 0]
      rw [hcyc (2 * u, t3) (2 * u + 1, t1) (2 * u + 3, t2) (x, x + u, x + u + 1)]
      exact det_d1_013 halt0 halt hcyc heq hpar x u t3 t1 t2
    · -- rows [3, 0, 1]
      rw [← hcyc (2 * u + 3, t1) (2 * u, t2) (2 * u + 1, t3) (x, x + u, x + u + 1)]
      exact det_d1_013 halt0 halt hcyc heq hpar x u t2 t3 t1
    · -- rows [3, 1, 0]
      have h := det_d1_013 halt0 halt hcyc heq hpar x u t3 t2 t1
      rw [halt (2 * u + 1, t2) (2 * u, t3) (2 * u + 3, t1) (x, x + u, x + u + 1), hcyc (2 * u + 3, t1) (2 * u + 1, t2) (2 * u, t3) (x, x + u, x + u + 1)] at h
      exact neg_eq_zero.mp h
    · -- rows [0, 1, 4]
      exact det_d1_0124 halt0 halt hcyc heq hpar x u t1 t2 (s := (2 * u + 4, t3)) (Or.inr rfl)
    · -- rows [0, 4, 1]
      have h := det_d1_0124 halt0 halt hcyc heq hpar x u t1 t3 (s := (2 * u + 4, t2)) (Or.inr rfl)
      have hanti := lam_swap23 halt hcyc (2 * u, t1) (2 * u + 4, t2) (2 * u + 1, t3) (x, x + u, x + u + 1)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 0, 4]
      have h := det_d1_0124 halt0 halt hcyc heq hpar x u t2 t1 (s := (2 * u + 4, t3)) (Or.inr rfl)
      have hanti := halt (2 * u + 1, t1) (2 * u, t2) (2 * u + 4, t3) (x, x + u, x + u + 1)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 4, 0]
      rw [hcyc (2 * u, t3) (2 * u + 1, t1) (2 * u + 4, t2) (x, x + u, x + u + 1)]
      exact det_d1_0124 halt0 halt hcyc heq hpar x u t3 t1 (s := (2 * u + 4, t2)) (Or.inr rfl)
    · -- rows [4, 0, 1]
      rw [← hcyc (2 * u + 4, t1) (2 * u, t2) (2 * u + 1, t3) (x, x + u, x + u + 1)]
      exact det_d1_0124 halt0 halt hcyc heq hpar x u t2 t3 (s := (2 * u + 4, t1)) (Or.inr rfl)
    · -- rows [4, 1, 0]
      have h := det_d1_0124 halt0 halt hcyc heq hpar x u t3 t2 (s := (2 * u + 4, t1)) (Or.inr rfl)
      rw [halt (2 * u + 1, t2) (2 * u, t3) (2 * u + 4, t1) (x, x + u, x + u + 1), hcyc (2 * u + 4, t1) (2 * u + 1, t2) (2 * u, t3) (x, x + u, x + u + 1)] at h
      exact neg_eq_zero.mp h
  · -- δ = 2
    have hpat :
        (y1 ≠ 2 * u + 0 ∧ y2 ≠ 2 * u + 0 ∧ y3 ≠ 2 * u + 0) ∨
        (y1 ≠ 2 * u + 3 ∧ y2 ≠ 2 * u + 3 ∧ y3 ≠ 2 * u + 3) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 1) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 1 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 2 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 2) ∨
        (y1 = 2 * u + 2 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 2 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 2) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 2 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 4) ∨
        (y1 = 2 * u + 0 ∧ y2 = 2 * u + 4 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 4) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 4 ∧ y3 = 2 * u + 0) ∨
        (y1 = 2 * u + 4 ∧ y2 = 2 * u + 0 ∧ y3 = 2 * u + 3) ∨
        (y1 = 2 * u + 4 ∧ y2 = 2 * u + 3 ∧ y3 = 2 * u + 0) := by
      clear_value u
      clear * - y1 y2 y3 u
      have key : ∀ y u : Fin 5, y = 2 * u ∨ y = 2 * u + 1 ∨
            y = 2 * u + 2 ∨ y = 2 * u + 3 ∨ y = 2 * u + 4 := by
        decide +revert
      rcases key y1 u with rfl | rfl | rfl | rfl | rfl <;>
        rcases key y2 u with rfl | rfl | rfl | rfl | rfl <;>
        rcases key y3 u with rfl | rfl | rfl | rfl | rfl <;>
        decide +revert
    rcases hpat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (try simp only [add_zero])
    · exact dead_d2_kill1 heq x u (by simpa using h1) (by simpa using h2) (by simpa using h3)
    · exact dead_d2_kill2 heq x u h1 h2 h3
    · -- rows [0, 3, 3]
      exact det_d2_033 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [3, 0, 3]
      rw [← hcyc (2 * u + 3, t1) (2 * u, t2) (2 * u + 3, t3) (x, x + u, x + u + 2)]
      have h := det_d2_033 halt0 halt hcyc heq hpar x u t2 t1 t3
      have hanti := lam_swap23 halt hcyc (2 * u, t2) (2 * u + 3, t3) (2 * u + 3, t1) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [3, 3, 0]
      rw [hcyc (2 * u, t3) (2 * u + 3, t1) (2 * u + 3, t2) (x, x + u, x + u + 2)]
      exact det_d2_033 halt0 halt hcyc heq hpar x u t3 t1 t2
    · -- rows [0, 0, 3]
      exact det_d2_003 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [0, 3, 0]
      have h := det_d2_003 halt0 halt hcyc heq hpar x u t1 t3 t2
      have hanti := lam_swap23 halt hcyc (2 * u, t1) (2 * u + 3, t2) (2 * u, t3) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [3, 0, 0]
      rw [← hcyc (2 * u + 3, t1) (2 * u, t2) (2 * u, t3) (x, x + u, x + u + 2)]
      exact det_d2_003 halt0 halt hcyc heq hpar x u t2 t3 t1
    · -- rows [0, 1, 3]
      exact det_d2_013 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [0, 3, 1]
      have h := det_d2_013 halt0 halt hcyc heq hpar x u t1 t3 t2
      have hanti := lam_swap23 halt hcyc (2 * u, t1) (2 * u + 3, t2) (2 * u + 1, t3) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 0, 3]
      rw [← hcyc (2 * u + 1, t1) (2 * u, t2) (2 * u + 3, t3) (x, x + u, x + u + 2)]
      have h := det_d2_013 halt0 halt hcyc heq hpar x u t2 t1 t3
      have hanti := lam_swap23 halt hcyc (2 * u, t2) (2 * u + 3, t3) (2 * u + 1, t1) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [1, 3, 0]
      rw [hcyc (2 * u, t3) (2 * u + 1, t1) (2 * u + 3, t2) (x, x + u, x + u + 2)]
      exact det_d2_013 halt0 halt hcyc heq hpar x u t3 t1 t2
    · -- rows [3, 0, 1]
      rw [← hcyc (2 * u + 3, t1) (2 * u, t2) (2 * u + 1, t3) (x, x + u, x + u + 2)]
      exact det_d2_013 halt0 halt hcyc heq hpar x u t2 t3 t1
    · -- rows [3, 1, 0]
      rw [hcyc (2 * u, t3) (2 * u + 3, t1) (2 * u + 1, t2) (x, x + u, x + u + 2)]
      have h := det_d2_013 halt0 halt hcyc heq hpar x u t3 t2 t1
      have hanti := lam_swap23 halt hcyc (2 * u, t3) (2 * u + 3, t1) (2 * u + 1, t2) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [0, 2, 3]
      exact det_d2_023 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [0, 3, 2]
      have h := det_d2_023 halt0 halt hcyc heq hpar x u t1 t3 t2
      have hanti := lam_swap23 halt hcyc (2 * u, t1) (2 * u + 3, t2) (2 * u + 2, t3) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [2, 0, 3]
      rw [← hcyc (2 * u + 2, t1) (2 * u, t2) (2 * u + 3, t3) (x, x + u, x + u + 2)]
      have h := det_d2_023 halt0 halt hcyc heq hpar x u t2 t1 t3
      have hanti := lam_swap23 halt hcyc (2 * u, t2) (2 * u + 3, t3) (2 * u + 2, t1) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [2, 3, 0]
      rw [hcyc (2 * u, t3) (2 * u + 2, t1) (2 * u + 3, t2) (x, x + u, x + u + 2)]
      exact det_d2_023 halt0 halt hcyc heq hpar x u t3 t1 t2
    · -- rows [3, 0, 2]
      rw [← hcyc (2 * u + 3, t1) (2 * u, t2) (2 * u + 2, t3) (x, x + u, x + u + 2)]
      exact det_d2_023 halt0 halt hcyc heq hpar x u t2 t3 t1
    · -- rows [3, 2, 0]
      rw [hcyc (2 * u, t3) (2 * u + 3, t1) (2 * u + 2, t2) (x, x + u, x + u + 2)]
      have h := det_d2_023 halt0 halt hcyc heq hpar x u t3 t2 t1
      have hanti := lam_swap23 halt hcyc (2 * u, t3) (2 * u + 3, t1) (2 * u + 2, t2) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [0, 3, 4]
      have h := det_d2_034 halt0 halt hcyc heq hpar x u t1 t3 t2
      have hanti := lam_swap23 halt hcyc (2 * u, t1) (2 * u + 3, t2) (2 * u + 4, t3) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [0, 4, 3]
      exact det_d2_034 halt0 halt hcyc heq hpar x u t1 t2 t3
    · -- rows [3, 0, 4]
      rw [← hcyc (2 * u + 3, t1) (2 * u, t2) (2 * u + 4, t3) (x, x + u, x + u + 2)]
      exact det_d2_034 halt0 halt hcyc heq hpar x u t2 t3 t1
    · -- rows [3, 4, 0]
      rw [hcyc (2 * u, t3) (2 * u + 3, t1) (2 * u + 4, t2) (x, x + u, x + u + 2)]
      have h := det_d2_034 halt0 halt hcyc heq hpar x u t3 t2 t1
      have hanti := lam_swap23 halt hcyc (2 * u, t3) (2 * u + 3, t1) (2 * u + 4, t2) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [4, 0, 3]
      rw [← hcyc (2 * u + 4, t1) (2 * u, t2) (2 * u + 3, t3) (x, x + u, x + u + 2)]
      have h := det_d2_034 halt0 halt hcyc heq hpar x u t2 t1 t3
      have hanti := lam_swap23 halt hcyc (2 * u, t2) (2 * u + 3, t3) (2 * u + 4, t1) (x, x + u, x + u + 2)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- rows [4, 3, 0]
      rw [hcyc (2 * u, t3) (2 * u + 4, t1) (2 * u + 3, t2) (x, x + u, x + u + 2)]
      exact det_d2_034 halt0 halt hcyc heq hpar x u t3 t1 t2
  · -- δ = 3
    by_cases h1 : y1 = 2 * u <;> by_cases h2 : y2 = 2 * u <;> by_cases h3 : y3 = 2 * u
    · -- core rows (1, 1, 1)
      rw [h1, h2, h3]
      refine rep_zero' halt0 halt hcyc hpar ?_
      rw [repBool_d3]
      simp [repCnt, repEx, fin5_add_left_ne]
    · -- core rows (1, 1, 0)
      rw [h1, h2]
      exact det_d3_two halt0 halt hcyc heq hpar x u t1 t2 (s := (y3, t3)) h3
    · -- core rows (1, 0, 1)
      rw [h1, h3]
      have h := det_d3_two halt0 halt hcyc heq hpar x u t1 t3 (s := (y2, t2)) h2
      have hanti := lam_swap23 halt hcyc (2 * u, t1) (y2, t2) (2 * u, t3) (x, x + u, x + u + 3)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- core rows (1, 0, 0)
      rw [h1]
      exact det_d3_one halt0 halt hcyc heq hpar x u t1 (s1 := (y2, t2)) (s2 := (y3, t3)) h2 h3
    · -- core rows (0, 1, 1)
      rw [h2, h3]
      rw [← hcyc (y1, t1) (2 * u, t2) (2 * u, t3) (x, x + u, x + u + 3)]
      exact det_d3_two halt0 halt hcyc heq hpar x u t2 t3 (s := (y1, t1)) h1
    · -- core rows (0, 1, 0)
      rw [h2]
      have h := det_d3_one halt0 halt hcyc heq hpar x u t2 (s1 := (y1, t1)) (s2 := (y3, t3)) h1 h3
      have hanti := halt (y1, t1) (2 * u, t2) (y3, t3) (x, x + u, x + u + 3)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- core rows (0, 0, 1)
      rw [h3]
      rw [hcyc (2 * u, t3) (y1, t1) (y2, t2) (x, x + u, x + u + 3)]
      exact det_d3_one halt0 halt hcyc heq hpar x u t3 (s1 := (y1, t1)) (s2 := (y2, t2)) h1 h2
    · -- core rows (0, 0, 0)
      exact dead_d3 heq x u h1 h2 h3
  · -- δ = 4
    by_cases h1 : y1 = 2 * u + 1 <;> by_cases h2 : y2 = 2 * u + 1 <;> by_cases h3 : y3 = 2 * u + 1
    · -- core rows (1, 1, 1)
      rw [h1, h2, h3]
      refine rep_zero' halt0 halt hcyc hpar ?_
      rw [repBool_d4]
      simp [repCnt, repEx, fin5_add_left_ne]
    · -- core rows (1, 1, 0)
      rw [h1, h2]
      exact det_d4_two halt0 halt hcyc heq hpar x u t1 t2 (s := (y3, t3)) h3
    · -- core rows (1, 0, 1)
      rw [h1, h3]
      have h := det_d4_two halt0 halt hcyc heq hpar x u t1 t3 (s := (y2, t2)) h2
      have hanti := lam_swap23 halt hcyc (2 * u + 1, t1) (y2, t2) (2 * u + 1, t3) (x, x + u, x + u + 4)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- core rows (1, 0, 0)
      rw [h1]
      exact det_d4_one halt0 halt hcyc heq hpar x u t1 (s1 := (y2, t2)) (s2 := (y3, t3)) h2 h3
    · -- core rows (0, 1, 1)
      rw [h2, h3]
      rw [← hcyc (y1, t1) (2 * u + 1, t2) (2 * u + 1, t3) (x, x + u, x + u + 4)]
      exact det_d4_two halt0 halt hcyc heq hpar x u t2 t3 (s := (y1, t1)) h1
    · -- core rows (0, 1, 0)
      rw [h2]
      have h := det_d4_one halt0 halt hcyc heq hpar x u t2 (s1 := (y1, t1)) (s2 := (y3, t3)) h1 h3
      have hanti := halt (y1, t1) (2 * u + 1, t2) (y3, t3) (x, x + u, x + u + 4)
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · -- core rows (0, 0, 1)
      rw [h3]
      rw [hcyc (2 * u + 1, t3) (y1, t1) (y2, t2) (x, x + u, x + u + 4)]
      exact det_d4_one halt0 halt hcyc heq hpar x u t3 (s1 := (y1, t1)) (s2 := (y2, t2)) h1 h2
    · -- core rows (0, 0, 0)
      exact dead_d4 heq x u h1 h2 h3

/-! ### Dimension count -/

set_option maxHeartbeats 0 in
lemma altSub_finrank (F : Type*) [Field F] :
    Module.finrank F (altSub F) = 287500 := by
  classical
  let e1 : altSub F →ₗ[F]
      (TripleIdx × (Fin 5 × Fin 5 × Fin 5) → F) :=
    { toFun := fun lam p => lam.1 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e2 : (TripleIdx × (Fin 5 × Fin 5 × Fin 5) → F) →ₗ[F]
      altSub F :=
    { toFun := fun g => ⟨fun a b c bp =>
      if h : encPt a < encPt b ∧ encPt b < encPt c then
        g (⟨(a, b, c), h⟩, bp)
      else if h : encPt a < encPt c ∧ encPt c < encPt b then
        -g (⟨(a, c, b), h⟩, bp)
      else if h : encPt b < encPt a ∧ encPt a < encPt c then
        -g (⟨(b, a, c), h⟩, bp)
      else if h : encPt b < encPt c ∧ encPt c < encPt a then
        g (⟨(b, c, a), h⟩, bp)
      else if h : encPt c < encPt a ∧ encPt a < encPt b then
        g (⟨(c, a, b), h⟩, bp)
      else if h : encPt c < encPt b ∧ encPt b < encPt a then
        -g (⟨(c, b, a), h⟩, bp)
      else 0, by
      refine ⟨?_, ?_, ?_⟩
      · intro a b bp
        dsimp only
        split_ifs <;> (try simp_all) <;> (try omega)
      · intro a b c bp
        dsimp only
        split_ifs <;> (try simp_all) <;> (try omega)
      · intro a b c bp
        dsimp only
        split_ifs <;> (try simp_all) <;> (try omega)⟩
      map_add' := fun g₁ g₂ => by
        apply Subtype.ext
        funext a b c bp
        dsimp only
        split_ifs <;> simp_all [Submodule.coe_add, Pi.add_apply, neg_add]
          <;> split_ifs <;> (try simp_all) <;> first | omega | ring
      map_smul' := fun c g => by
        apply Subtype.ext
        funext a b c bp
        dsimp only
        split_ifs <;> simp_all [SetLike.val_smul, Pi.smul_apply,
              smul_eq_mul, mul_neg]
          <;> split_ifs <;> (try simp_all) <;> first | omega | ring }
  have hequiv : altSub F ≃ₗ[F]
      (TripleIdx × (Fin 5 × Fin 5 × Fin 5) → F) :=
    LinearEquiv.ofLinearMap e1 e2
      (by
        apply LinearMap.ext fun g => ?_
        funext p
        obtain ⟨⟨⟨a, b, c⟩, hab, hbc⟩, bp⟩ := p
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        show (if h : encPt a < encPt b ∧ encPt b < encPt c then
              g (⟨(a, b, c), h⟩, bp)
            else if h : encPt a < encPt c ∧ encPt c < encPt b then
              -g (⟨(a, c, b), h⟩, bp)
            else if h : encPt b < encPt a ∧ encPt a < encPt c then
              -g (⟨(b, a, c), h⟩, bp)
            else if h : encPt b < encPt c ∧ encPt c < encPt a then
              g (⟨(b, c, a), h⟩, bp)
            else if h : encPt c < encPt a ∧ encPt a < encPt b then
              g (⟨(c, a, b), h⟩, bp)
            else if h : encPt c < encPt b ∧ encPt b < encPt a then
              -g (⟨(c, b, a), h⟩, bp)
            else 0) = g (⟨(a, b, c), hab, hbc⟩, bp)
        rw [dite_eq_left ⟨hab, hbc⟩])
      (by
        apply LinearMap.ext fun lam => ?_
        apply Subtype.ext
        funext a b c bp
        obtain ⟨hdiag, hanti, hcyc⟩ := lam.2
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        show (if h : encPt a < encPt b ∧ encPt b < encPt c then
              lam.1 a b c bp
            else if h : encPt a < encPt c ∧ encPt c < encPt b then
              -lam.1 a c b bp
            else if h : encPt b < encPt a ∧ encPt a < encPt c then
              -lam.1 b a c bp
            else if h : encPt b < encPt c ∧ encPt c < encPt a then
              lam.1 b c a bp
            else if h : encPt c < encPt a ∧ encPt a < encPt b then
              lam.1 c a b bp
            else if h : encPt c < encPt b ∧ encPt b < encPt a then
              -lam.1 c b a bp
            else 0) = lam.1 a b c bp
        split_ifs with h h' h'' h''' h'''' h'''''
        · rfl
        · rw [lam_swap23 hanti hcyc a b c bp, neg_neg]
        · rw [hanti a b c bp, neg_neg]
        · exact hcyc a b c bp
        · rw [← hcyc c a b bp]
        · have h1 : lam.1 c b a bp = -lam.1 a b c bp := by
            rw [hanti b c a bp, hcyc a b c bp]
          rw [h1, neg_neg]
        · -- two points equal
          by_cases hab : a = b
          · subst hab; exact (hdiag a c bp).symm
          by_cases hbc : b = c
          · subst hbc
            exact (lam_diag23 hanti hcyc a b bp hdiag).symm
          by_cases hac : a = c
          · subst hac
            rw [← hcyc a b a bp]
            exact (lam_diag23 hanti hcyc b a bp hdiag).symm
          exfalso
          have eab : encPt a ≠ encPt b :=
            fun hh => hab (encPt_inj a b hh)
          have ebc : encPt b ≠ encPt c :=
            fun hh => hbc (encPt_inj b c hh)
          have eac : encPt a ≠ encPt c :=
            fun hh => hac (encPt_inj a c hh)
          omega)
  rw [hequiv.finrank_eq, Module.finrank_pi, Fintype.card_prod,
    tripleIdx_card]
  simp

lemma finrank_ker3_le (F : Type*) [Field F] :
    Module.finrank F
      (LinearMap.ker ((koszul3Map F).comp (altSub F).subtype)) ≤
      20275 := by
  have hinj : Function.Injective
      (((paramMap F).comp (altSub F).subtype).comp
        (LinearMap.ker
          ((koszul3Map F).comp (altSub F).subtype)).subtype) := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    have hdiff_param : paramMap F (u.1.1 - v.1.1) = 0 := by
      rw [map_sub]
      have h := huv
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
      rw [h, sub_self]
    have hdiff_alt : u.1.1 - v.1.1 ∈ altSub F :=
      Submodule.sub_mem _ u.1.2 v.1.2
    have hdiff_ker : u.1.1 - v.1.1 ∈
        LinearMap.ker (koszul3Map F) := by
      rw [LinearMap.mem_ker, map_sub]
      have hu : koszul3Map F u.1.1 = 0 := by
        have h := u.2
        simp only [LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.subtype_apply] at h
        exact h
      have hv : koszul3Map F v.1.1 = 0 := by
        have h := v.2
        simp only [LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.subtype_apply] at h
        exact h
      rw [hu, hv, sub_self]
    have hzero : u.1.1 - v.1.1 = 0 :=
      kernel_det hdiff_alt.1 hdiff_alt.2.1 hdiff_alt.2.2
        (ker3_equation hdiff_ker) hdiff_param
    exact sub_eq_zero.mp hzero
  calc Module.finrank F
        (LinearMap.ker ((koszul3Map F).comp (altSub F).subtype))
      ≤ Module.finrank F (ParamIdx → F) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = 20275 := by
        rw [Module.finrank_pi, paramIdx_card]

/-- Triples avoiding a distinguished slice point. -/
abbrev TripleIdxAvoid (a0 : Fin 5 × Fin 5) :=
  {q : TripleIdx // q.1.1 ≠ a0 ∧ q.1.2.1 ≠ a0 ∧ q.1.2.2 ≠ a0}

set_option maxHeartbeats 0 in
lemma tripleIdxAvoid_card : ∀ a0 : Fin 5 × Fin 5,
    Fintype.card (TripleIdxAvoid a0) = 2024 := by decide

set_option maxHeartbeats 0 in
lemma lower133_field {F : Type*} [Field F] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → F)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → F)
    (hcp : ∀ X Y Z, Wpair F X Y Z = ∑ t, f t X * g t Y * h t Z) :
    133 ≤ r := by
  classical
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
  set a0 : Fin r → (Fin 5 × Fin 5) := fun t =>
    if hex : ∃ a, G t a ≠ 0 then Classical.choose hex else (0, 0)
    with ha0
  have ha0_spec : ∀ t, G t (a0 t) ≠ 0 ∨ ∀ a, G t a = 0 := by
    intro t
    by_cases hex : ∃ a, G t a ≠ 0
    · left
      have : a0 t = Classical.choose hex := dite_eq_left hex
      rw [this]
      exact Classical.choose_spec hex
    · right
      intro a
      by_contra hne
      exact hex ⟨a, hne⟩
  set Mmap : Fin r → (altSub F →ₗ[F]
      ((Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
        (Fin 5 × Fin 5) → F)) := fun t =>
    { toFun := fun lam a b c => ∑ bp, lam.1 a b c bp * f t bp
      map_add' := fun lam mu => by
        funext a b c
        simp only [Submodule.coe_add, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun c lam => by
        funext a b c
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun bp _ => by ring }
    with hMmap
  set W : Fin r → altSub F → (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5) → F := fun t lam a b c =>
    Mmap t lam a b c * G t (a0 t) -
      Mmap t lam a b (a0 t) * G t c +
      Mmap t lam a c (a0 t) * G t b -
      Mmap t lam b c (a0 t) * G t a with hW
  set Theta : altSub F →ₗ[F]
      ((Σ t : Fin r, TripleIdxAvoid (a0 t)) → F) :=
    { toFun := fun lam p =>
      W p.1 lam p.2.1.1.1 p.2.1.1.2.1 p.2.1.1.2.2
      map_add' := fun lam mu => by
        funext p
        simp only [Pi.add_apply, hW, map_add]
        ring
      map_smul' := fun c lam => by
        funext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          hW, map_smul]
        ring }
  have hker_le : LinearMap.ker Theta ≤
      LinearMap.ker ((koszul3Map F).comp (altSub F).subtype) := by
    intro lam hlam
    rw [LinearMap.mem_ker] at hlam ⊢
    show koszul3Map F lam.1 = 0
    funext p
    obtain ⟨a1, a2, a3, a4, c⟩ := p
    have hL : ∀ (a b d a' : Fin 5 × Fin 5) (c : Fin 64 × Fin 64),
        (∑ bp, lam.1 a b d bp * Tval F bp a' c) =
          ∑ t, Mmap t lam a b d * G t a' * H t c := by
      intro a b d a' c
      simp only [hT, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Mmap, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun bp _ => by ring
    have hkos : koszul3Map F lam.1 (a1, a2, a3, a4, c) =
        ∑ t, H t c * (Mmap t lam a2 a3 a4 * G t a1 -
          Mmap t lam a1 a3 a4 * G t a2 +
          Mmap t lam a1 a2 a4 * G t a3 -
          Mmap t lam a1 a2 a3 * G t a4) := by
      simp only [koszul3Map, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hL a2 a3 a4 a1 c, hL a1 a3 a4 a2 c, hL a1 a2 a4 a3 c,
        hL a1 a2 a3 a4 c, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hkos]
    refine Finset.sum_eq_zero fun t _ => ?_
    -- alternating properties of `Mmap t lam`
    have hMdiag : ∀ a b : Fin 5 × Fin 5, Mmap t lam a a b = 0 := by
      intro a b
      simp only [Mmap, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun bp _ => by
        rw [lam.2.1 a b bp, zero_mul]
    have hManti : ∀ a b d : Fin 5 × Fin 5,
        Mmap t lam b a d = -Mmap t lam a b d := by
      intro a b d
      simp only [Mmap, LinearMap.coe_mk, AddHom.coe_mk,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun bp _ => by
        rw [lam.2.2.1 a b d bp, neg_mul]
    have hMcyc : ∀ a b d : Fin 5 × Fin 5,
        Mmap t lam b d a = Mmap t lam a b d := by
      intro a b d
      simp only [Mmap, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun bp _ => by
        rw [lam.2.2.2 a b d bp]
    have hMswap23 : ∀ a b d : Fin 5 × Fin 5,
        Mmap t lam a d b = -Mmap t lam a b d := by
      intro a b d
      rw [← hMcyc a d b, hManti b d a, hMcyc a b d]
    have hMdiag23 : ∀ a b : Fin 5 × Fin 5, Mmap t lam a b b = 0 := by
      intro a b
      rw [← hMcyc a b b]
      exact hMdiag b a
    have hWswap : ∀ a b d : Fin 5 × Fin 5,
        W t lam b a d = -W t lam a b d := by
      intro a b d
      simp only [hW]
      rw [hManti a b d, hManti a b (a0 t)]
      ring
    have hWcyc : ∀ a b d : Fin 5 × Fin 5,
        W t lam b d a = W t lam a b d := by
      intro a b d
      simp only [hW]
      rw [hMcyc a b d, hManti a b (a0 t), hManti a d (a0 t)]
      ring
    have hWswap23 : ∀ a b d : Fin 5 × Fin 5,
        W t lam a d b = -W t lam a b d := by
      intro a b d
      rw [← hWcyc a d b, hWswap b d a, hWcyc a b d]
    rcases ha0_spec t with hG0 | hGall
    · have hTheta : ∀ a b d : Fin 5 × Fin 5, a ≠ a0 t →
          b ≠ a0 t → d ≠ a0 t → W t lam a b d = 0 := by
        intro a b d ha hb hd
        by_cases hab : a = b
        · subst hab
          simp only [hW, hMdiag]
          ring
        by_cases hbd : b = d
        · subst hbd
          simp only [hW, hMdiag23, hMdiag]
          ring
        by_cases had : a = d
        · subst had
          have h1 : Mmap t lam a b a = 0 := by
            rw [hMcyc a a b]
            exact hMdiag a b
          simp only [hW, h1, hMdiag]
          rw [hManti a b (a0 t)]
          ring
        have eab : encPt a ≠ encPt b :=
          fun hh => hab (encPt_inj a b hh)
        have ebd : encPt b ≠ encPt d :=
          fun hh => hbd (encPt_inj b d hh)
        have ead : encPt a ≠ encPt d :=
          fun hh => had (encPt_inj a d hh)
        rcases lt_trichotomy (encPt a) (encPt b) with h1 | h1 | h1
        · rcases lt_trichotomy (encPt b) (encPt d) with h2 | h2 | h2
          · have h : W t lam a b d = 0 := congrFun hlam ⟨t, ⟨⟨(a, b, d), h1, h2⟩, ha, hb, hd⟩⟩
            exact h
          · exact absurd h2 ebd
          · rcases lt_trichotomy (encPt a) (encPt d) with h3 | h3 | h3
            · have h : W t lam a d b = 0 := congrFun hlam
                ⟨t, ⟨⟨(a, d, b), h3, h2⟩, ha, hd, hb⟩⟩
              rw [hWswap23 a b d] at h
              exact neg_eq_zero.mp h
            · exact absurd h3 ead
            · have h : W t lam d a b = 0 := congrFun hlam
                ⟨t, ⟨⟨(d, a, b), h3, h1⟩, hd, ha, hb⟩⟩
              exact (hWcyc d a b).trans h
        · exact absurd h1 eab
        · rcases lt_trichotomy (encPt a) (encPt d) with h2 | h2 | h2
          · have h : W t lam b a d = 0 := congrFun hlam
              ⟨t, ⟨⟨(b, a, d), h1, h2⟩, hb, ha, hd⟩⟩
            rw [hWswap a b d] at h
            exact neg_eq_zero.mp h
          · exact absurd h2 ead
          · rcases lt_trichotomy (encPt b) (encPt d) with h3 | h3 | h3
            · have h : W t lam b d a = 0 := congrFun hlam
                ⟨t, ⟨⟨(b, d, a), h3, h2⟩, hb, hd, ha⟩⟩
              rw [hWcyc a b d] at h
              exact h
            · exact absurd h3 ebd
            · have h : W t lam d b a = 0 := congrFun hlam
                ⟨t, ⟨⟨(d, b, a), h3, h1⟩, hd, hb, ha⟩⟩
              rw [hWswap b d a, hWcyc a b d] at h
              exact neg_eq_zero.mp h
      have hwedge : Mmap t lam a2 a3 a4 * G t a1 -
          Mmap t lam a1 a3 a4 * G t a2 +
          Mmap t lam a1 a2 a4 * G t a3 -
          Mmap t lam a1 a2 a3 * G t a4 = 0 := by
        by_cases h12 : a1 = a2
        · subst h12
          rw [hMdiag a1 a4, hMdiag a1 a3]
          ring
        by_cases h13 : a1 = a3
        · subst h13
          have h1 : Mmap t lam a1 a2 a1 = 0 := by
            rw [hMcyc a1 a1 a2]
            exact hMdiag a1 a2
          rw [h1, hMdiag a1 a4, hManti a2 a1 a4]
          ring
        by_cases h14 : a1 = a4
        · subst h14
          have h1 : Mmap t lam a2 a3 a1 = Mmap t lam a1 a2 a3 :=
            hMcyc a1 a2 a3
          have h2 : Mmap t lam a1 a3 a1 = 0 := by
            rw [hMcyc a1 a1 a3]
            exact hMdiag a1 a3
          have h3 : Mmap t lam a1 a2 a1 = 0 := by
            rw [hMcyc a1 a1 a2]
            exact hMdiag a1 a2
          rw [h1, h2, h3]
          ring
        by_cases h23 : a2 = a3
        · subst h23
          rw [hMdiag a2 a4, hMdiag23 a1 a2]
          ring
        by_cases h24 : a2 = a4
        · subst h24
          have h1 : Mmap t lam a1 a3 a2 = -Mmap t lam a1 a2 a3 :=
            hMswap23 a1 a2 a3
          have h2 : Mmap t lam a2 a3 a2 = 0 := by
            rw [hMcyc a2 a2 a3]
            exact hMdiag a2 a3
          rw [h1, h2, hMdiag23 a1 a2]
          ring
        by_cases h34 : a3 = a4
        · subst h34
          rw [hMdiag23 a2 a3, hMdiag23 a1 a3]
          ring
        by_cases h1 : a1 = a0 t
        · subst h1
          have h := hTheta a2 a3 a4
            (fun hcon => h12 hcon.symm)
            (fun hcon => h13 hcon.symm)
            (fun hcon => h14 hcon.symm)
          simp only [hW] at h
          rw [← hMcyc (a0 t) a3 a4, ← hMcyc (a0 t) a2 a4,
            ← hMcyc (a0 t) a2 a3]
          linear_combination h
        by_cases h2 : a2 = a0 t
        · subst h2
          have h := hTheta a1 a3 a4 h1
            (fun hcon => h23 hcon.symm)
            (fun hcon => h24 hcon.symm)
          simp only [hW] at h
          rw [hManti a3 (a0 t) a4, hMswap23 a3 a4 (a0 t),
            hMswap23 a1 a4 (a0 t), hMswap23 a1 a3 (a0 t)]
          linear_combination -h
        by_cases h3 : a3 = a0 t
        · subst h3
          have h := hTheta a1 a2 a4 h1 h2
            (fun hcon => h34 hcon.symm)
          simp only [hW] at h
          rw [hMswap23 a2 a4 (a0 t), hMswap23 a1 a4 (a0 t)]
          linear_combination h
        by_cases h4 : a4 = a0 t
        · subst h4
          have h := hTheta a1 a2 a3 h1 h2 h3
          simp only [hW] at h
          linear_combination -h
        · have e234 := hTheta a2 a3 a4 h2 h3 h4
          have e134 := hTheta a1 a3 a4 h1 h3 h4
          have e124 := hTheta a1 a2 a4 h1 h2 h4
          have e123 := hTheta a1 a2 a3 h1 h2 h3
          simp only [hW] at e234 e134 e124 e123
          have hmul : G t (a0 t) * (Mmap t lam a2 a3 a4 * G t a1 -
              Mmap t lam a1 a3 a4 * G t a2 +
              Mmap t lam a1 a2 a4 * G t a3 -
              Mmap t lam a1 a2 a3 * G t a4) = 0 := by
            linear_combination
              G t a1 * e234 - G t a2 * e134 + G t a3 * e124 -
                G t a4 * e123
          exact (mul_eq_zero.mp hmul).resolve_left hG0
      rw [hwedge, mul_zero]
    · rw [hGall a1, hGall a2, hGall a3, hGall a4]
      ring
  have hdim_alt := altSub_finrank F
  have hrn := LinearMap.finrank_range_add_finrank_ker Theta
  have hker_dim : Module.finrank F (LinearMap.ker Theta) ≤ 20275 :=
    le_trans (Submodule.finrank_mono hker_le) (finrank_ker3_le F)
  have hrange_dim : Module.finrank F (LinearMap.range Theta) ≤
      2024 * r := by
    calc Module.finrank F (LinearMap.range Theta)
        ≤ Module.finrank F
            ((Σ t : Fin r, TripleIdxAvoid (a0 t)) → F) :=
          Submodule.finrank_le _
      _ = 2024 * r := by
          rw [Module.finrank_pi, Fintype.card_sigma]
          simp [tripleIdxAvoid_card, Finset.sum_const,
            Finset.card_univ, mul_comm]
  omega

lemma lower133 {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → R)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → R)
    (hcp : ∀ X Y Z, Wpair R X Y Z = ∑ t, f t X * g t Y * h t Z) :
    133 ≤ r := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  letI := hM
  letI := Ideal.Quotient.field M
  set φ := Ideal.Quotient.mk M with hφ
  refine lower133_field (fun t X => φ (f t X)) (fun t Y => φ (g t Y))
    (fun t Z => φ (h t Z)) fun X Y Z => ?_
  have hW : Wpair (R ⧸ M) X Y Z = φ (Wpair R X Y Z) := by
    unfold Wpair
    cases lamBit (X.1 + 1) X.2.1 Y.1 Y.2.1 Z.1 Z.2.1 <;>
    cases lamBit (X.1 + 2) X.2.2 Y.1 Y.2.2 Z.1 Z.2.2 <;> simp
  rw [hW, hcp X Y Z, map_sum]
  refine Finset.sum_congr rfl fun t _ => by
    simp [map_mul]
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
    ∃ n, 133 ≤ n ∧ n ≤ 225 ∧ ∀ r,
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
    exact lower133 f g h hcp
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
`n` with `133 ≤ n ≤ 225`, and the same minimum governs the terminal
extension `K` that sums both input depths against two independent
weight vectors, the paired evaluator form used by Keccak GKR layer
reductions.  This sharpens the lower end of the previously merged
interval `[131, 225]`: restricting to the diagonal Y-slice
`ay = by`, a degree-three Koszul flattening has alternating domain
dimension 287500 and kernel injecting into 20275 explicit
parameters, while each separable term contributes at most 2024.
The exact minimum inside `[133, 225]` remains open. -/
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
      ∃ n, 133 ≤ n ∧ n ≤ 225 ∧ ∀ r, (cp W r ↔ n ≤ r) ∧ (cp K r ↔ n ≤ r)) := by
  refine ⟨fun s x y z => ?_, ?_⟩
  · have h := chi_lambda_identity (R := R) s x y z
    simpa [Wpair, mul_assoc] using h
  · intro _
    exact sandwich

end Contribution

#print axioms Contribution.result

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
