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

set_option maxRecDepth 16384

/-- Alternating coefficients on ordered pairs of slice points. -/
def altSub (F : Type*) [Field F] :
    Submodule F ((Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F) where
  carrier := {lam | (∀ a bp, lam a a bp = 0) ∧
    ∀ a b bp, lam b a bp = -lam a b bp}
  add_mem' := by
    rintro lam mu ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun a bp => by
        show lam a a bp + mu a a bp = 0
        rw [h1, h3, add_zero],
      fun a b bp => by
        show lam b a bp + mu b a bp = -(lam a b bp + mu a b bp)
        rw [h2, h4, neg_add]⟩
  zero_mem' := ⟨fun a bp => rfl, fun a b bp => by simp⟩
  smul_mem' := by
    rintro c lam ⟨h1, h2⟩
    exact ⟨fun a bp => by
        show c • lam a a bp = 0
        rw [h1, smul_zero],
      fun a b bp => by
        show c • lam b a bp = -(c • lam a b bp)
        rw [h2, smul_neg]⟩

/-- Degree-two Koszul map on alternating coefficients. -/
def koszul2Map (F : Type*) [Field F] :
    ((Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F) →ₗ[F]
      ((Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 5 × Fin 5) ×
        (Fin 64 × Fin 64) → F) where
  toFun lam := fun p =>
    (∑ bp, lam p.2.1 p.2.2.1 bp * Tval F bp p.1 p.2.2.2) -
      (∑ bp, lam p.1 p.2.2.1 bp * Tval F bp p.2.1 p.2.2.2) +
      (∑ bp, lam p.1 p.2.1 bp * Tval F bp p.2.2.1 p.2.2.2)
  map_add' lam mu := by
    funext p
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c lam := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · congr 1 <;> refine Finset.sum_congr rfl fun bp _ => by ring
    · refine Finset.sum_congr rfl fun bp _ => by ring

lemma ker2_equation {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F}
    (h : lam ∈ LinearMap.ker (koszul2Map F)) :
    ∀ a1 a2 a3 c,
      (∑ bp, lam a2 a3 bp * Tval F bp a1 c) -
        (∑ bp, lam a1 a3 bp * Tval F bp a2 c) +
        (∑ bp, lam a1 a2 bp * Tval F bp a3 c) = 0 := by
  intro a1 a2 a3 c
  have h0 := LinearMap.mem_ker.mp h
  have := congrFun h0 (a1, a2, a3, c)
  simpa [koszul2Map] using this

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
    {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F}
    {a b a' : Fin 5 × Fin 5} {c : Fin 64 × Fin 64}
    {bp0 : Fin 5 × Fin 5 × Fin 5}
    (hentry : Tbool bp0 a' c = true)
    (hzero : ∀ bp, bp ≠ bp0 → Tbool bp a' c = true →
      lam a b bp = 0) :
    (∑ bp, lam a b bp * Tval F bp a' c) = lam a b bp0 := by
  rw [Finset.sum_eq_single bp0]
  · simp [Tval, hentry]
  · intro bp _ hne
    by_cases hb : Tbool bp a' c = true
    · rw [hzero bp hne hb, zero_mul]
    · simp [Tval, Bool.not_eq_true] at hb ⊢
      rw [hb]; simp
  · intro hmem
    exact absurd (Finset.mem_univ bp0) hmem

/-- Empty support reduction for a Koszul sum. -/
lemma sum_Tval_zero {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F}
    {a b a' : Fin 5 × Fin 5} {c : Fin 64 × Fin 64}
    (hzero : ∀ bp, Tbool bp a' c = true → lam a b bp = 0) :
    (∑ bp, lam a b bp * Tval F bp a' c) = 0 := by
  refine Finset.sum_eq_zero fun bp _ => ?_
  by_cases hb : Tbool bp a' c = true
  · rw [hzero bp hb, zero_mul]
  · simp [Tval, Bool.not_eq_true] at hb ⊢
    rw [hb]; simp

/-- Two-point support reduction for a Koszul sum. -/
lemma sum_Tval_pair {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F}
    {a b a' : Fin 5 × Fin 5} {c : Fin 64 × Fin 64}
    {bp0 bp1 : Fin 5 × Fin 5 × Fin 5}
    (hne : bp0 ≠ bp1)
    (hentry0 : Tbool bp0 a' c = true)
    (hentry1 : Tbool bp1 a' c = true)
    (hzero : ∀ bp, bp ≠ bp0 → bp ≠ bp1 → Tbool bp a' c = true →
      lam a b bp = 0) :
    (∑ bp, lam a b bp * Tval F bp a' c) =
      lam a b bp0 + lam a b bp1 := by
  have hsub : (∑ bp ∈ ({bp0, bp1} : Finset (Fin 5 × Fin 5 × Fin 5)),
        lam a b bp * Tval F bp a' c) =
      ∑ bp, lam a b bp * Tval F bp a' c := by
    refine Finset.sum_subset (Finset.subset_univ _) fun bp _ hb => ?_
    by_cases htb : Tbool bp a' c = true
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

/-! ### Stage A: `δ = 3, 4, 1` non-alive coefficients vanish -/

section StageA
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (heq : ∀ a1 a2 a3 c,
    (∑ bp, lam a2 a3 bp * Tval F bp a1 c) -
      (∑ bp, lam a1 a3 bp * Tval F bp a2 c) +
      (∑ bp, lam a1 a2 bp * Tval F bp a3 c) = 0)

include heq
lemma dead_d3 (x u : Fin 5) {a b : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u) (hb : b.1 ≠ 2 * u) :
    lam a b (x, x + u, x + u + 3) = 0 := by
  have h := heq a b (2 * u, x) (d12Of x (2 * u) false true)
  rw [sum_Tval_zero (a := b) (b := (2 * u, x))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := (2 * u, x))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_single (entry_pivot_d3 x u x) (fun bp hne hbp => ?_)] at h
  · simpa using h
  · rcases supp_pivot_d3 x u x bp hbp with rfl | ⟨-, ht⟩
    · exact absurd rfl hne
    · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))

include heq
lemma dead_d4 (x u : Fin 5) {a b : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u + 1) (hb : b.1 ≠ 2 * u + 1) :
    lam a b (x, x + u, x + u + 4) = 0 := by
  have h := heq a b (2 * u + 1, x) (d12Of x (2 * u + 1) true false)
  rw [sum_Tval_zero (a := b) (b := (2 * u + 1, x))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := (2 * u + 1, x))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_single (entry_pivot_d4 x u x) (fun bp hne hbp => ?_)] at h
  · simpa using h
  · rcases supp_pivot_d4 x u x bp hbp with rfl | ⟨-, ht⟩
    · exact absurd rfl hne
    · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))

include heq
lemma dead_d1 (x u : Fin 5) {a b : Fin 5 × Fin 5}
    (hrow : (a.1 ≠ 2 * u ∧ b.1 ≠ 2 * u) ∨
      (a.1 ≠ 2 * u + 1 ∧ b.1 ≠ 2 * u + 1)) :
    lam a b (x, x + u, x + u + 1) = 0 := by
  rcases hrow with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h := heq a b (2 * u, x) (d12Of x (2 * u) false false)
    rw [sum_Tval_zero (a := b) (b := (2 * u, x))
        (fun bp hbp => absurd (Tbool_row hbp).2 ha),
      sum_Tval_zero (a := a) (b := (2 * u, x))
        (fun bp hbp => absurd (Tbool_row hbp).2 hb),
      sum_Tval_single (entry_pivot_d1a x u x) (fun bp hne hbp => ?_)] at h
    · simpa using h
    · rcases supp_pivot_d1a x u x bp hbp with rfl | ⟨-, ht⟩ |
        ⟨-, ht⟩ | ⟨-, ht, -⟩
      · exact absurd rfl hne
      · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
  · have h := heq a b (2 * u + 1, x) (d12Of x (2 * u + 1) true true)
    rw [sum_Tval_zero (a := b) (b := (2 * u + 1, x))
        (fun bp hbp => absurd (Tbool_row hbp).2 ha),
      sum_Tval_zero (a := a) (b := (2 * u + 1, x))
        (fun bp hbp => absurd (Tbool_row hbp).2 hb),
      sum_Tval_single (entry_pivot_d1b x u x) (fun bp hne hbp => ?_)] at h
    · simpa using h
    · exact absurd (supp_pivot_d1b x u x bp hbp) hne

end StageA

/-! ### Stage B: `δ = 0, 2` non-alive coefficients vanish -/

section StageB
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (heq : ∀ a1 a2 a3 c,
    (∑ bp, lam a2 a3 bp * Tval F bp a1 c) -
      (∑ bp, lam a1 a3 bp * Tval F bp a2 c) +
      (∑ bp, lam a1 a2 bp * Tval F bp a3 c) = 0)
  (halt : ∀ a b bp, lam b a bp = -lam a b bp)

include heq halt
lemma dead_d0_kill1 (x u : Fin 5) {a b : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u + 3) (hb : b.1 ≠ 2 * u + 3) :
    lam a b (x, x + u, x + u) = 0 := by
  have h := heq a b (2 * u + 3, x + 1)
    (d12Of x (2 * u + 3) false false)
  rw [sum_Tval_zero (a := b) (b := (2 * u + 3, x + 1))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := (2 * u + 3, x + 1))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_pair (bp0 := (x, x + u, x + u))
      (bp1 := (x, x + u - 1, x + u))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (entry_pivot_d0a x u)
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (fun bp h0 h1 hbp => ?_)] at h
  · have hcomp : lam a b (x, x + u - 1, x + u) = 0 := by
      have e : (2 : Fin 5) * (u - 1) = 2 * u + 3 := by
        clear * - u; revert u; decide
      have hkill := dead_d1 heq x (u - 1) (a := a) (b := b)
        (Or.inl ⟨fun hcon => ha (e ▸ hcon),
          fun hcon => hb (e ▸ hcon)⟩)
      rwa [fin5_add_sub_one_add x u, fin5_add_sub_one x u] at hkill
    rw [hcomp, add_zero] at h
    simpa using h
  · rcases supp_pivot_d0a x u (x + 1) bp hbp with rfl | ⟨rfl, -⟩ |
      ⟨-, ht⟩ | ⟨-, -, ht⟩
    · exact absurd rfl h1
    · exact absurd rfl h0
    · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
    · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))

include heq halt
lemma dead_d0_kill2 (x u : Fin 5) {a b : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u + 1) (hb : b.1 ≠ 2 * u + 1) :
    lam a b (x, x + u, x + u) = 0 := by
  have h := heq a b (2 * u + 1, x + 2)
    (d12Of x (2 * u + 1) true false)
  rw [sum_Tval_zero (a := b) (b := (2 * u + 1, x + 2))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := (2 * u + 1, x + 2))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_pair (bp0 := (x, x + u, x + u))
      (bp1 := (x, x + u, x + u + 4))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (entry_pivot_d0b x u)
      (entry_pivot_d4 x u (x + 2))
      (fun bp h0 h1 hbp => ?_)] at h
  · have hcomp : lam a b (x, x + u, x + u + 4) = 0 :=
      dead_d4 heq x u ha hb
    rw [hcomp, add_zero] at h
    simpa using h
  · rcases supp_pivot_d0b x u (x + 2) bp hbp with rfl | ⟨rfl, -⟩
    · exact absurd rfl h1
    · exact absurd rfl h0

include heq halt
lemma dead_d0_kill3 (x u t1 t2 : Fin 5)
    (ht1 : t2 ≠ x + 1) (ht2 : t2 ≠ x + 2) :
    lam (2 * u + 1, t1) (2 * u + 3, t2) (x, x + u, x + u) = 0 := by
  have h := heq (2 * u + 1, t1) (2 * u + 3, t2) (2 * u + 3, x + 1)
    (d12Of x (2 * u + 3) false false)
  have hrow : ∀ bp : Fin 5 × Fin 5 × Fin 5,
      Tbool bp (2 * u + 1, t1) (d12Of x (2 * u + 3) false false) =
        true → lam (2 * u + 3, t2) (2 * u + 3, x + 1) bp = 0 :=
    fun bp hbp => absurd (Tbool_row hbp).2
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
  rw [sum_Tval_zero hrow,
    sum_Tval_single (a := (2 * u + 1, t1)) (b := (2 * u + 3, x + 1))
      (bp0 := (x, x + u - 1, x + u))
      ((by decide : ∀ x u t : Fin 5,
        Tbool (x, x + u - 1, x + u) (2 * u + 3, t)
          (d12Of x (2 * u + 3) false false) = true) x u t2)
      (fun bp hne hbp => ?_),
    sum_Tval_pair (bp0 := (x, x + u, x + u))
      (bp1 := (x, x + u - 1, x + u))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (entry_pivot_d0a x u)
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (fun bp h0 h1 hbp => ?_)] at h
  · have hd1 : ∀ (p q : Fin 5 × Fin 5),
        p.1 ≠ 2 * u + 4 → q.1 ≠ 2 * u + 4 →
        lam p q (x, x + u - 1, x + u) = 0 := by
      intro p q hp hq
      have e : (2 : Fin 5) * (u - 1) + 1 = 2 * u + 4 := by
        clear * - u; revert u; decide
      have hkill := dead_d1 heq x (u - 1) (a := p) (b := q)
        (Or.inr ⟨fun hcon => hp (e ▸ hcon),
          fun hcon => hq (e ▸ hcon)⟩)
      rwa [fin5_add_sub_one_add x u, fin5_add_sub_one x u] at hkill
    have e1 : lam (2 * u + 1, t1) (2 * u + 3, x + 1)
        (x, x + u - 1, x + u) = 0 :=
      hd1 _ _ (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)) (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
    have e2 : lam (2 * u + 1, t1) (2 * u + 3, t2)
        (x, x + u - 1, x + u) = 0 :=
      hd1 _ _ (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)) (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
    rw [e1, e2, add_zero] at h
    simpa using h
  · rcases supp_pivot_d0a x u (x + 1) bp hbp with rfl | ⟨rfl, -⟩ |
      ⟨-, ht⟩ | ⟨-, -, ht⟩
    · exact absurd rfl h1
    · exact absurd rfl h0
    · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
    · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
  · rcases supp_pivot_d0a x u t2 bp hbp with rfl | ⟨-, ht⟩ |
      ⟨-, ht⟩ | ⟨-, ht, -⟩
    · exact absurd rfl hne
    · exact absurd ht ht1
    · exact absurd ht ht2
    · exact absurd ht ht1
include heq halt
lemma dead_d2_kill1 (x u : Fin 5) {a b : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u) (hb : b.1 ≠ 2 * u) :
    lam a b (x, x + u, x + u + 2) = 0 := by
  have h := heq a b (2 * u, x + 2) (d12Of x (2 * u) false false)
  rw [sum_Tval_zero (a := b) (b := (2 * u, x + 2))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := (2 * u, x + 2))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_single (bp0 := (x, x + u, x + u + 2))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (fun bp hne hbp => by
        rcases supp_pivot_d1a x u (x + 2) bp hbp with
          ⟨rfl, -⟩ | ⟨-, ht⟩ | ⟨rfl, -⟩ | ⟨-, ht, -⟩
        · have hd1 : lam a b (x, x + u, x + u + 1) = 0 :=
            dead_d1 heq x u (Or.inl ⟨ha, hb⟩)
          exact hd1
        · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
        · exact absurd rfl hne
        · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)))] at h
  simpa using h

include heq halt
lemma dead_d2_kill2 (x u : Fin 5) {a b : Fin 5 × Fin 5}
    (ha : a.1 ≠ 2 * u + 3) (hb : b.1 ≠ 2 * u + 3) :
    lam a b (x, x + u, x + u + 2) = 0 := by
  have h := heq a b (2 * u + 3, x + 1)
    (d12Of x (2 * u + 3) false true)
  rw [sum_Tval_zero (a := b) (b := (2 * u + 3, x + 1))
      (fun bp hbp => absurd (Tbool_row hbp).2 ha),
    sum_Tval_zero (a := a) (b := (2 * u + 3, x + 1))
      (fun bp hbp => absurd (Tbool_row hbp).2 hb),
    sum_Tval_pair (bp0 := (x, x + u, x + u + 2))
      (bp1 := (x, x + u - 1, x + u + 2))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (entry_pivot_d2b x u)
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (fun bp h0 h1 hbp => ?_)] at h
  · have hcomp : lam a b (x, x + u - 1, x + u + 2) = 0 := by
      have := dead_d3 heq x (u - 1) (a := a) (b := b) ?_ ?_
      · have hbp : (x, x + (u - 1), x + (u - 1) + 3) =
            (x, x + u - 1, x + u + 2) := by
          clear * - x u; revert x u; decide
        rwa [hbp] at this
      · intro hcon
        exact ha (by
          have : (2 : Fin 5) * (u - 1) = 2 * u + 3 := by
            clear * - u; revert u; decide
          rw [this] at hcon; exact hcon)
      · intro hcon
        exact hb (by
          have : (2 : Fin 5) * (u - 1) = 2 * u + 3 := by
            clear * - u; revert u; decide
          rw [this] at hcon; exact hcon)
    rw [hcomp, add_zero] at h
    simpa using h
  · rcases supp_pivot_d2b x u (x + 1) bp hbp with rfl | ⟨rfl, -⟩
    · exact absurd rfl h1
    · exact absurd rfl h0

include heq halt
lemma dead_d2_kill3 (x u t1 t2 : Fin 5)
    (ht1 : t2 ≠ x + 1) (ht2 : t2 ≠ x + 2) :
    lam (2 * u, t2) (2 * u + 3, t1) (x, x + u, x + u + 2) = 0 := by
  have h := heq (2 * u + 3, t1) (2 * u, t2) (2 * u, x + 2)
    (d12Of x (2 * u) false false)
  have hrow : ∀ bp : Fin 5 × Fin 5 × Fin 5,
      Tbool bp (2 * u + 3, t1) (d12Of x (2 * u) false false) =
        true → lam (2 * u, t2) (2 * u, x + 2) bp = 0 :=
    fun bp hbp => absurd (Tbool_row hbp).2
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
  rw [sum_Tval_zero hrow,
    sum_Tval_single (a := (2 * u + 3, t1)) (b := (2 * u, x + 2))
      (bp0 := (x, x + u, x + u + 1))
      (entry_pivot_d1a x u t2)
      (fun bp hne hbp => ?_),
    sum_Tval_pair (bp0 := (x, x + u, x + u + 1))
      (bp1 := (x, x + u, x + u + 2))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (entry_pivot_d1a x u (x + 2))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (fun bp h0 h1 hbp => ?_)] at h
  · have hd1 : ∀ (p q : Fin 5 × Fin 5),
        p.1 ≠ 2 * u + 1 → q.1 ≠ 2 * u + 1 →
        lam p q (x, x + u, x + u + 1) = 0 :=
      fun p q hp hq => dead_d1 heq x u (Or.inr ⟨hp, hq⟩)
    have e1 : lam (2 * u + 3, t1) (2 * u, x + 2)
        (x, x + u, x + u + 1) = 0 :=
      hd1 _ _ (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)) (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
    have e2 : lam (2 * u + 3, t1) (2 * u, t2)
        (x, x + u, x + u + 1) = 0 :=
      hd1 _ _ (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)) (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
    rw [e1, e2, zero_add] at h
    have htarget : lam (2 * u + 3, t1) (2 * u, t2)
        (x, x + u, x + u + 2) = 0 := by simpa using h
    have hanti := halt (2 * u, t2) (2 * u + 3, t1)
      (x, x + u, x + u + 2)
    rw [htarget] at hanti
    exact neg_eq_zero.mp hanti.symm
  · rcases supp_pivot_d1a x u (x + 2) bp hbp with rfl | ⟨-, ht⟩ |
      ⟨rfl, -⟩ | ⟨-, ht, -⟩
    · exact absurd rfl h0
    · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
    · exact absurd rfl h1
    · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
  · rcases supp_pivot_d1a x u t2 bp hbp with rfl | ⟨-, ht⟩ |
      ⟨-, ht⟩ | ⟨-, ht, -⟩
    · exact absurd rfl hne
    · exact absurd ht ht1
    · exact absurd ht ht2
    · exact absurd ht ht1
end StageB

/-! ### Stage C: component equalities -/

section StageC
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (heq : ∀ a1 a2 a3 c,
    (∑ bp, lam a2 a3 bp * Tval F bp a1 c) -
      (∑ bp, lam a1 a3 bp * Tval F bp a2 c) +
      (∑ bp, lam a1 a2 bp * Tval F bp a3 c) = 0)
  (halt : ∀ a b bp, lam b a bp = -lam a b bp)

include heq halt
lemma comp_d3 (x u tc r t2o : Fin 5) (hr : r ≠ 2 * u)
    (hA : ¬ (tc = x + 1 ∧ r = 2 * u + 2 ∧
      (t2o = x + 1 ∨ t2o = x + 2))) :
    lam (2 * u, tc) (r, t2o) (x, x + u, x + u + 3) =
      lam (2 * u, x) (r, t2o) (x, x + u, x + u + 3) := by
  have h := heq (2 * u, tc) (2 * u, x) (r, t2o)
    (d12Of x (2 * u) false true)
  have hsum2 : (∑ bp, lam (2 * u, tc) (r, t2o) bp *
        Tval F bp (2 * u, x) (d12Of x (2 * u) false true)) =
      lam (2 * u, tc) (r, t2o) (x, x + u, x + u + 3) :=
    sum_Tval_single (entry_pivot_d3 x u x) (fun bp hne hbp => by
      rcases supp_pivot_d3 x u x bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)))
  have hsum3 : (∑ bp, lam (2 * u, tc) (2 * u, x) bp *
        Tval F bp (r, t2o) (d12Of x (2 * u) false true)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 hr)
  by_cases htc : tc = x + 1
  · have hcomp : lam (2 * u, x) (r, t2o)
        (x, x + u + 1, x + u + 3) = 0 := by
      by_cases hr2 : r = 2 * u + 2
      · subst hr2
        by_cases hto : t2o = x + 1 ∨ t2o = x + 2
        · exact absurd ⟨htc, rfl, hto⟩ hA
        · push Not at hto
          have hkill := dead_d2_kill3 heq halt x (u + 1) x t2o
            hto.1 hto.2
          rw [fin5_two_add_one u] at hkill
          have e1 : (2 : Fin 5) * u + 2 + 3 = 2 * u := by
            clear * - u; revert u; decide
          rw [e1, fin5_add_add_one_add2 x u, fin5_add_add_one x u] at hkill
          have hanti := halt (2 * u, x) (2 * u + 2, t2o)
            (x, x + u + 1, x + u + 3)
          rw [hkill] at hanti
          exact neg_eq_zero.mp hanti.symm
      · have hkill := dead_d2_kill1 heq halt x (u + 1)
          (a := (2 * u, x)) (b := (r, t2o))
          (by
            rw [fin5_two_add_one u]
            exact (by decide :
              ∀ u : Fin 5, 2 * u ≠ 2 * u + 2) u)
          (by
            rw [fin5_two_add_one u]
            exact hr2)
        rwa [fin5_add_add_one_add2 x u, fin5_add_add_one x u] at hkill
    have hsum1 : (∑ bp, lam (2 * u, x) (r, t2o) bp *
          Tval F bp (2 * u, tc) (d12Of x (2 * u) false true)) =
        lam (2 * u, x) (r, t2o) (x, x + u, x + u + 3) := by
      rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 3))
        (bp1 := (x, x + u + 1, x + u + 3))
        (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
        (entry_pivot_d3 x u tc)
        (by
          rw [htc]
          exact (by decide : ∀ x u : Fin 5,
            Tbool (x, x + u + 1, x + u + 3) (2 * u, x + 1)
              (d12Of x (2 * u) false true) = true) x u)
        (fun bp h0 h1 hbp => by
          rcases supp_pivot_d3 x u tc bp hbp with rfl | ⟨rfl, -⟩
          · exact absurd rfl h0
          · exact absurd rfl h1), hcomp, add_zero]
    rw [hsum1, hsum2, hsum3] at h
    have : lam (2 * u, x) (r, t2o) (x, x + u, x + u + 3) -
        lam (2 * u, tc) (r, t2o) (x, x + u, x + u + 3) = 0 := by
      simpa using h
    exact (sub_eq_zero.mp this).symm
  · have hsum1 : (∑ bp, lam (2 * u, x) (r, t2o) bp *
          Tval F bp (2 * u, tc) (d12Of x (2 * u) false true)) =
        lam (2 * u, x) (r, t2o) (x, x + u, x + u + 3) :=
      sum_Tval_single (entry_pivot_d3 x u tc) (fun bp hne hbp => by
        rcases supp_pivot_d3 x u tc bp hbp with rfl | ⟨-, ht⟩
        · exact absurd rfl hne
        · exact absurd ht htc)
    rw [hsum1, hsum2, hsum3] at h
    have : lam (2 * u, x) (r, t2o) (x, x + u, x + u + 3) -
        lam (2 * u, tc) (r, t2o) (x, x + u, x + u + 3) = 0 := by
      simpa using h
    exact (sub_eq_zero.mp this).symm

include heq halt
lemma comp_d4 (x u tc r t2o : Fin 5) (hr : r ≠ 2 * u + 1)
    (hA : ¬ (tc = x + 2 ∧ r = 2 * u + 3 ∧
      (t2o = x + 1 ∨ t2o = x + 2))) :
    lam (2 * u + 1, tc) (r, t2o) (x, x + u, x + u + 4) =
      lam (2 * u + 1, x) (r, t2o) (x, x + u, x + u + 4) := by
  have h := heq (2 * u + 1, tc) (2 * u + 1, x) (r, t2o)
    (d12Of x (2 * u + 1) true false)
  have hsum2 : (∑ bp, lam (2 * u + 1, tc) (r, t2o) bp *
        Tval F bp (2 * u + 1, x) (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, tc) (r, t2o) (x, x + u, x + u + 4) :=
    sum_Tval_single (entry_pivot_d4 x u x) (fun bp hne hbp => by
      rcases supp_pivot_d4 x u x bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)))
  have hsum3 : (∑ bp, lam (2 * u + 1, tc) (2 * u + 1, x) bp *
        Tval F bp (r, t2o) (d12Of x (2 * u + 1) true false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2 hr)
  by_cases htc : tc = x + 2
  · have hcomp : lam (2 * u + 1, x) (r, t2o) (x, x + u, x + u) = 0 := by
      by_cases hr2 : r = 2 * u + 3
      · by_cases hto : t2o = x + 1 ∨ t2o = x + 2
        · exact absurd ⟨htc, hr2, hto⟩ hA
        · push Not at hto
          rw [hr2]
          exact dead_d0_kill3 heq halt x u x t2o hto.1 hto.2
      · exact dead_d0_kill1 heq halt x u
          (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
          hr2
    have hsum1 : (∑ bp, lam (2 * u + 1, x) (r, t2o) bp *
          Tval F bp (2 * u + 1, tc)
            (d12Of x (2 * u + 1) true false)) =
        lam (2 * u + 1, x) (r, t2o) (x, x + u, x + u + 4) := by
      rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 4))
        (bp1 := (x, x + u, x + u))
        (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
        (entry_pivot_d4 x u tc)
        (by
          rw [htc]
          exact entry_pivot_d0b x u)
        (fun bp h0 h1 hbp => by
          rcases supp_pivot_d4 x u tc bp hbp with rfl | ⟨rfl, -⟩
          · exact absurd rfl h0
          · exact absurd rfl h1), hcomp, add_zero]
    rw [hsum1, hsum2, hsum3] at h
    have : lam (2 * u + 1, x) (r, t2o) (x, x + u, x + u + 4) -
        lam (2 * u + 1, tc) (r, t2o) (x, x + u, x + u + 4) = 0 := by
      simpa using h
    exact (sub_eq_zero.mp this).symm
  · have hsum1 : (∑ bp, lam (2 * u + 1, x) (r, t2o) bp *
          Tval F bp (2 * u + 1, tc)
            (d12Of x (2 * u + 1) true false)) =
        lam (2 * u + 1, x) (r, t2o) (x, x + u, x + u + 4) :=
      sum_Tval_single (entry_pivot_d4 x u tc) (fun bp hne hbp => by
        rcases supp_pivot_d4 x u tc bp hbp with rfl | ⟨-, ht⟩
        · exact absurd rfl hne
        · exact absurd ht htc)
    rw [hsum1, hsum2, hsum3] at h
    have : lam (2 * u + 1, x) (r, t2o) (x, x + u, x + u + 4) -
        lam (2 * u + 1, tc) (r, t2o) (x, x + u, x + u + 4) = 0 := by
      simpa using h
    exact (sub_eq_zero.mp this).symm

include heq halt
lemma comp_d1 (x u t1 t2 : Fin 5) :
    lam (2 * u, t1) (2 * u + 1, t2) (x, x + u, x + u + 1) =
      lam (2 * u, x) (2 * u + 1, x) (x, x + u, x + u + 1) := by
  have hstep2 : lam (2 * u, t1) (2 * u + 1, t2)
        (x, x + u, x + u + 1) =
      lam (2 * u, t1) (2 * u + 1, x) (x, x + u, x + u + 1) := by
    have h := heq (2 * u, t1) (2 * u + 1, t2) (2 * u + 1, x)
      (d12Of x (2 * u + 1) true true)
    have hsum1 : (∑ bp, lam (2 * u + 1, t2) (2 * u + 1, x) bp *
          Tval F bp (2 * u, t1) (d12Of x (2 * u + 1) true true)) = 0 :=
      sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
        (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)))
    have hsum2 : (∑ bp, lam (2 * u, t1) (2 * u + 1, x) bp *
          Tval F bp (2 * u + 1, t2) (d12Of x (2 * u + 1) true true)) =
        lam (2 * u, t1) (2 * u + 1, x) (x, x + u, x + u + 1) :=
      sum_Tval_single (entry_pivot_d1b x u t2) (fun bp hne hbp =>
        absurd (supp_pivot_d1b x u t2 bp hbp) hne)
    have hsum3 : (∑ bp, lam (2 * u, t1) (2 * u + 1, t2) bp *
          Tval F bp (2 * u + 1, x) (d12Of x (2 * u + 1) true true)) =
        lam (2 * u, t1) (2 * u + 1, t2) (x, x + u, x + u + 1) :=
      sum_Tval_single (entry_pivot_d1b x u x) (fun bp hne hbp =>
        absurd (supp_pivot_d1b x u x bp hbp) hne)
    rw [hsum1, hsum2, hsum3] at h
    have : lam (2 * u, t1) (2 * u + 1, t2) (x, x + u, x + u + 1) -
        lam (2 * u, t1) (2 * u + 1, x) (x, x + u, x + u + 1) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp this
  have hstep1 : lam (2 * u, t1) (2 * u + 1, x)
        (x, x + u, x + u + 1) =
      lam (2 * u, x) (2 * u + 1, x) (x, x + u, x + u + 1) := by
    have h := heq (2 * u, t1) (2 * u, x) (2 * u + 1, x)
      (d12Of x (2 * u) false false)
    have hsum3 : (∑ bp, lam (2 * u, t1) (2 * u, x) bp *
          Tval F bp (2 * u + 1, x) (d12Of x (2 * u) false false)) = 0 :=
      sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
        (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)))
    have hsum2 : (∑ bp, lam (2 * u, t1) (2 * u + 1, x) bp *
          Tval F bp (2 * u, x) (d12Of x (2 * u) false false)) =
        lam (2 * u, t1) (2 * u + 1, x) (x, x + u, x + u + 1) :=
      sum_Tval_single (entry_pivot_d1a x u x) (fun bp hne hbp => by
        rcases supp_pivot_d1a x u x bp hbp with rfl | ⟨-, ht⟩ |
          ⟨-, ht⟩ | ⟨-, ht, -⟩
        · exact absurd rfl hne
        · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
        · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
        · exact absurd ht (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)))
    have hsum1 : (∑ bp, lam (2 * u, x) (2 * u + 1, x) bp *
          Tval F bp (2 * u, t1) (d12Of x (2 * u) false false)) =
        lam (2 * u, x) (2 * u + 1, x) (x, x + u, x + u + 1) :=
      sum_Tval_single (a := (2 * u, x)) (b := (2 * u + 1, x))
        (a' := (2 * u, t1)) (bp0 := (x, x + u, x + u + 1))
        (entry_pivot_d1a x u t1)
        (fun (bp : Fin 5 × Fin 5 × Fin 5)
          (hne : bp ≠ (x, x + u, x + u + 1))
          (hbp : Tbool bp (2 * u, t1)
            (d12Of x (2 * u) false false) = true) =>
          (by
            show lam (2 * u, x) (2 * u + 1, x) bp = 0
            rcases supp_pivot_d1a x u t1 bp hbp with rfl |
          ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, -⟩
            · exact absurd rfl hne
            · have hkill := dead_d0_kill2 heq halt x (u + 1) (a := (2 * u, x)) (b := (2 * u + 1, x))
                (by
                  rw [fin5_two_add_one u]
                  exact (by decide : ∀ u : Fin 5,
                    2 * u ≠ 2 * u + 2 + 1) u)
                (by
                  rw [fin5_two_add_one u]
                  exact (by decide : ∀ u : Fin 5,
                    2 * u + 1 ≠ 2 * u + 2 + 1) u)
              rwa [fin5_add_add_one x u] at hkill
            · exact dead_d2_kill2 heq halt x u
                (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
                (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
            · have hkill := dead_d1 heq x (u + 1) (a := (2 * u, x)) (b := (2 * u + 1, x))
                (Or.inr ⟨by
                  rw [fin5_two_add_one u]
                  exact (by decide : ∀ u : Fin 5,
                    2 * u ≠ 2 * u + 2 + 1) u,
                  by
                    rw [fin5_two_add_one u]
                    exact (by decide : ∀ u : Fin 5,
                      2 * u + 1 ≠ 2 * u + 2 + 1) u⟩)
              simpa [(by clear * - x u; revert x u; decide :
                ∀ x u : Fin 5, x + (u + 1) = x + u + 1) x u,
              (by clear * - x u; revert x u; decide :
                ∀ x u : Fin 5, x + (u + 1) + 1 = x + u + 2) x u,
              (by clear * - x u; revert x u; decide :
                ∀ x u : Fin 5, x + u + 1 + 1 = x + u + 2) x u]
              using hkill))
    rw [hsum1, hsum2, hsum3] at h
    have : lam (2 * u, x) (2 * u + 1, x) (x, x + u, x + u + 1) -
        lam (2 * u, t1) (2 * u + 1, x) (x, x + u, x + u + 1) = 0 := by
      simpa using h
    exact (sub_eq_zero.mp this).symm
  exact hstep2.trans hstep1

include heq halt
lemma comp_E (x u t1 : Fin 5) :
    lam (2 * u + 1, t1) (2 * u + 3, x + 2) (x, x + u, x + u) =
      lam (2 * u + 1, t1) (2 * u + 3, x + 1)
        (x, x + u - 1, x + u + 1) := by
  have h := heq (2 * u + 1, t1) (2 * u + 3, x + 2) (2 * u + 3, x + 1)
    (d12Of x (2 * u + 3) false false)
  have hsum1 : (∑ bp, lam (2 * u + 3, x + 2) (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u + 1, t1)
          (d12Of x (2 * u + 3) false false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)))
  have hd1 : ∀ (p q : Fin 5 × Fin 5),
      p.1 ≠ 2 * u + 4 → q.1 ≠ 2 * u + 4 →
      lam p q (x, x + u - 1, x + u) = 0 := by
    intro p q hp hq
    have e : (2 : Fin 5) * (u - 1) + 1 = 2 * u + 4 := by
      clear * - u; revert u; decide
    have hkill := dead_d1 heq x (u - 1) (a := p) (b := q)
      (Or.inr ⟨fun hcon => hp (e ▸ hcon),
        fun hcon => hq (e ▸ hcon)⟩)
    rwa [fin5_add_sub_one_add x u, fin5_add_sub_one x u] at hkill
  have hsum2 : (∑ bp, lam (2 * u + 1, t1) (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u + 3, x + 2)
          (d12Of x (2 * u + 3) false false)) =
      lam (2 * u + 1, t1) (2 * u + 3, x + 1)
        (x, x + u - 1, x + u + 1) := by
    rw [sum_Tval_pair (bp0 := (x, x + u - 1, x + u + 1))
      (bp1 := (x, x + u - 1, x + u))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      ((by decide : ∀ x u : Fin 5,
        Tbool (x, x + u - 1, x + u + 1) (2 * u + 3, x + 2)
          (d12Of x (2 * u + 3) false false) = true) x u)
      ((by decide : ∀ x u : Fin 5,
        Tbool (x, x + u - 1, x + u) (2 * u + 3, x + 2)
          (d12Of x (2 * u + 3) false false) = true) x u)
      (fun bp h0 h1 hbp => by
        rcases supp_pivot_d0a x u (x + 2) bp hbp with rfl |
          ⟨-, ht⟩ | ⟨rfl, -⟩ | ⟨-, ht, -⟩
        · exact absurd rfl h1
        · exact absurd ht
            (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
        · exact absurd rfl h0
        · exact absurd ht
            (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))),
      hd1 _ _ (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)) (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)), add_zero]
  have hsum3 : (∑ bp, lam (2 * u + 1, t1) (2 * u + 3, x + 2) bp *
        Tval F bp (2 * u + 3, x + 1)
          (d12Of x (2 * u + 3) false false)) =
      lam (2 * u + 1, t1) (2 * u + 3, x + 2) (x, x + u, x + u) := by
    rw [sum_Tval_pair (bp0 := (x, x + u, x + u))
      (bp1 := (x, x + u - 1, x + u))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (entry_pivot_d0a x u)
      ((by decide : ∀ x u : Fin 5,
        Tbool (x, x + u - 1, x + u) (2 * u + 3, x + 1)
          (d12Of x (2 * u + 3) false false) = true) x u)
      (fun bp h0 h1 hbp => by
        rcases supp_pivot_d0a x u (x + 1) bp hbp with rfl |
          ⟨rfl, -⟩ | ⟨-, ht⟩ | ⟨-, -, ht⟩
        · exact absurd rfl h1
        · exact absurd rfl h0
        · exact absurd ht
            (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
        · exact absurd ht
            (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))),
      hd1 _ _ (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)) (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)), add_zero]
  rw [hsum1, hsum2, hsum3] at h
  have : lam (2 * u + 1, t1) (2 * u + 3, x + 2) (x, x + u, x + u) -
      lam (2 * u + 1, t1) (2 * u + 3, x + 1)
        (x, x + u - 1, x + u + 1) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp this

end StageC

/-! ### Stage D: omitted components determined by one equation -/

section StageD
variable {F : Type*} [Field F]
  {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
    (Fin 5 × Fin 5 × Fin 5) → F}
  (heq : ∀ a1 a2 a3 c,
    (∑ bp, lam a2 a3 bp * Tval F bp a1 c) -
      (∑ bp, lam a1 a3 bp * Tval F bp a2 c) +
      (∑ bp, lam a1 a2 bp * Tval F bp a3 c) = 0)
  (halt : ∀ a b bp, lam b a bp = -lam a b bp)

include heq halt
lemma diag_d3 (x u tc t2o : Fin 5) (htc : tc ≠ x + 1)
    (hto : t2o ≠ x + 1) :
    lam (2 * u, tc) (2 * u, t2o) (x, x + u, x + u + 3) =
      lam (2 * u, x + 1) (2 * u, t2o) (x, x + u, x + u + 3) -
        lam (2 * u, x + 1) (2 * u, tc) (x, x + u, x + u + 3) := by
  have h := heq (2 * u, x + 1) (2 * u, tc) (2 * u, t2o)
    (d12Of x (2 * u) false true)
  have hsum1 : (∑ bp, lam (2 * u, tc) (2 * u, t2o) bp *
        Tval F bp (2 * u, x + 1) (d12Of x (2 * u) false true)) =
      lam (2 * u, tc) (2 * u, t2o) (x, x + u, x + u + 3) := by
    rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 3))
      (bp1 := (x, x + u + 1, x + u + 3))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (entry_pivot_d3 x u (x + 1))
      ((by decide : ∀ x u : Fin 5,
        Tbool (x, x + u + 1, x + u + 3) (2 * u, x + 1)
          (d12Of x (2 * u) false true) = true) x u)
      (fun bp h0 h1 hbp => by
        rcases supp_pivot_d3 x u (x + 1) bp hbp with rfl | ⟨rfl, -⟩
        · exact absurd rfl h0
        · exact absurd rfl h1)]
    have hcomp : lam (2 * u, tc) (2 * u, t2o)
        (x, x + u + 1, x + u + 3) = 0 := by
      have hkill := dead_d2_kill1 heq halt x (u + 1)
        (a := (2 * u, tc)) (b := (2 * u, t2o))
        (by
          rw [fin5_two_add_one u]
          exact (by decide : ∀ u : Fin 5, 2 * u ≠ 2 * u + 2) u)
        (by
          rw [fin5_two_add_one u]
          exact (by decide : ∀ u : Fin 5, 2 * u ≠ 2 * u + 2) u)
      rwa [fin5_add_add_one_add2 x u, fin5_add_add_one x u] at hkill
    rw [hcomp, add_zero]
  have hsum2 : (∑ bp, lam (2 * u, x + 1) (2 * u, t2o) bp *
        Tval F bp (2 * u, tc) (d12Of x (2 * u) false true)) =
      lam (2 * u, x + 1) (2 * u, t2o) (x, x + u, x + u + 3) :=
    sum_Tval_single (entry_pivot_d3 x u tc) (fun bp hne hbp => by
      rcases supp_pivot_d3 x u tc bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht htc)
  have hsum3 : (∑ bp, lam (2 * u, x + 1) (2 * u, tc) bp *
        Tval F bp (2 * u, t2o) (d12Of x (2 * u) false true)) =
      lam (2 * u, x + 1) (2 * u, tc) (x, x + u, x + u + 3) :=
    sum_Tval_single (entry_pivot_d3 x u t2o) (fun bp hne hbp => by
      rcases supp_pivot_d3 x u t2o bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht hto)
  rw [hsum1, hsum2, hsum3] at h
  have : lam (2 * u, tc) (2 * u, t2o) (x, x + u, x + u + 3) -
      lam (2 * u, x + 1) (2 * u, t2o) (x, x + u, x + u + 3) +
      lam (2 * u, x + 1) (2 * u, tc) (x, x + u, x + u + 3) = 0 := h
  linear_combination this

include heq halt
lemma diag_d4 (x u tc t2o : Fin 5) (htc : tc ≠ x + 2)
    (hto : t2o ≠ x + 2) :
    lam (2 * u + 1, tc) (2 * u + 1, t2o) (x, x + u, x + u + 4) =
      lam (2 * u + 1, x + 2) (2 * u + 1, t2o) (x, x + u, x + u + 4) -
        lam (2 * u + 1, x + 2) (2 * u + 1, tc)
          (x, x + u, x + u + 4) := by
  have h := heq (2 * u + 1, x + 2) (2 * u + 1, tc) (2 * u + 1, t2o)
    (d12Of x (2 * u + 1) true false)
  have hsum1 : (∑ bp, lam (2 * u + 1, tc) (2 * u + 1, t2o) bp *
        Tval F bp (2 * u + 1, x + 2)
          (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, tc) (2 * u + 1, t2o) (x, x + u, x + u + 4) := by
    rw [sum_Tval_pair (bp0 := (x, x + u, x + u + 4))
      (bp1 := (x, x + u, x + u))
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (entry_pivot_d4 x u (x + 2))
      (entry_pivot_d0b x u)
      (fun bp h0 h1 hbp => by
        rcases supp_pivot_d4 x u (x + 2) bp hbp with rfl | ⟨rfl, -⟩
        · exact absurd rfl h0
        · exact absurd rfl h1)]
    have hcomp : lam (2 * u + 1, tc) (2 * u + 1, t2o)
        (x, x + u, x + u) = 0 :=
      dead_d0_kill1 heq halt x u
        (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
        (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
    rw [hcomp, add_zero]
  have hsum2 : (∑ bp, lam (2 * u + 1, x + 2) (2 * u + 1, t2o) bp *
        Tval F bp (2 * u + 1, tc)
          (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, x + 2) (2 * u + 1, t2o) (x, x + u, x + u + 4) :=
    sum_Tval_single (entry_pivot_d4 x u tc) (fun bp hne hbp => by
      rcases supp_pivot_d4 x u tc bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht htc)
  have hsum3 : (∑ bp, lam (2 * u + 1, x + 2) (2 * u + 1, tc) bp *
        Tval F bp (2 * u + 1, t2o)
          (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, x + 2) (2 * u + 1, tc) (x, x + u, x + u + 4) :=
    sum_Tval_single (entry_pivot_d4 x u t2o) (fun bp hne hbp => by
      rcases supp_pivot_d4 x u t2o bp hbp with rfl | ⟨-, ht⟩
      · exact absurd rfl hne
      · exact absurd ht hto)
  rw [hsum1, hsum2, hsum3] at h
  linear_combination h

include heq halt
/-- E component via the `δ = 4` side, for `t1 ≠ x + 2`. -/
lemma E_det4 (x u t1 : Fin 5) (ht : t1 ≠ x + 2) :
    lam (2 * u + 1, t1) (2 * u + 3, x + 2) (x, x + u, x + u) =
      lam (2 * u + 1, x + 2) (2 * u + 3, x + 2)
          (x, x + u, x + u + 4) -
        lam (2 * u + 1, t1) (2 * u + 3, x + 2)
          (x, x + u, x + u + 4) := by
  have h := heq (2 * u + 1, x + 2) (2 * u + 1, t1) (2 * u + 3, x + 2)
    (d12Of x (2 * u + 1) true false)
  have hsum1 : (∑ bp, lam (2 * u + 1, t1) (2 * u + 3, x + 2) bp *
        Tval F bp (2 * u + 1, x + 2)
          (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, t1) (2 * u + 3, x + 2) (x, x + u, x + u + 4) +
        lam (2 * u + 1, t1) (2 * u + 3, x + 2) (x, x + u, x + u) :=
    sum_Tval_pair
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      (entry_pivot_d4 x u (x + 2))
      (entry_pivot_d0b x u)
      (fun bp h0 h1 hbp => by
        rcases supp_pivot_d4 x u (x + 2) bp hbp with rfl | ⟨rfl, -⟩
        · exact absurd rfl h0
        · exact absurd rfl h1)
  have hsum2 : (∑ bp, lam (2 * u + 1, x + 2) (2 * u + 3, x + 2) bp *
        Tval F bp (2 * u + 1, t1)
          (d12Of x (2 * u + 1) true false)) =
      lam (2 * u + 1, x + 2) (2 * u + 3, x + 2)
        (x, x + u, x + u + 4) :=
    sum_Tval_single (entry_pivot_d4 x u t1) (fun bp hne hbp => by
      rcases supp_pivot_d4 x u t1 bp hbp with rfl | ⟨-, ht'⟩
      · exact absurd rfl hne
      · exact absurd ht' ht)
  have hsum3 : (∑ bp, lam (2 * u + 1, x + 2) (2 * u + 1, t1) bp *
        Tval F bp (2 * u + 3, x + 2)
          (d12Of x (2 * u + 1) true false)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)))
  rw [hsum1, hsum2, hsum3] at h
  linear_combination h

include heq halt
/-- E component via the `δ = 3` side, for `t1 ≠ x + 1`.
Here the E coefficient is taken in its `δ = 2` form. -/
lemma E_det3 (x u t1 : Fin 5) (ht : t1 ≠ x + 1) :
    lam (2 * u + 1, t1) (2 * u + 3, x + 1)
        (x, x + u - 1, x + u + 1) =
      lam (2 * u + 1, x + 1) (2 * u + 3, x + 1)
          (x, x + u - 2, x + u + 1) -
        lam (2 * u + 1, t1) (2 * u + 3, x + 1)
          (x, x + u - 2, x + u + 1) := by
  have h := heq (2 * u + 1, x + 1) (2 * u + 1, t1) (2 * u + 3, x + 1)
    (d12Of x (2 * u + 1) false true)
  have hsupp : ∀ (t : Fin 5) (bp : Fin 5 × Fin 5 × Fin 5),
      Tbool bp (2 * u + 1, t) (d12Of x (2 * u + 1) false true) =
        true →
      bp = (x, x + u - 2, x + u + 1) ∨
        (bp = (x, x + u - 1, x + u + 1) ∧ t = x + 1) := by
    intro t bp hbp
    have := (by decide : ∀ x u t : Fin 5,
      ∀ bp : Fin 5 × Fin 5 × Fin 5,
      Tbool bp (2 * u + 1, t) (d12Of x (2 * u + 1) false true) =
        true →
      bp = (x, x + u - 2, x + u + 1) ∨
        (bp = (x, x + u - 1, x + u + 1) ∧ t = x + 1)) x u t bp hbp
    exact this
  have hsum1 : (∑ bp, lam (2 * u + 1, t1) (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u + 1, x + 1)
          (d12Of x (2 * u + 1) false true)) =
      lam (2 * u + 1, t1) (2 * u + 3, x + 1)
          (x, x + u - 2, x + u + 1) +
        lam (2 * u + 1, t1) (2 * u + 3, x + 1)
          (x, x + u - 1, x + u + 1) :=
    sum_Tval_pair
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide))
      ((by decide : ∀ x u : Fin 5,
        Tbool (x, x + u - 2, x + u + 1) (2 * u + 1, x + 1)
          (d12Of x (2 * u + 1) false true) = true) x u)
      ((by decide : ∀ x u : Fin 5,
        Tbool (x, x + u - 1, x + u + 1) (2 * u + 1, x + 1)
          (d12Of x (2 * u + 1) false true) = true) x u)
      (fun bp h0 h1 hbp => by
        rcases hsupp (x + 1) bp hbp with rfl | ⟨rfl, -⟩
        · exact absurd rfl h0
        · exact absurd rfl h1)
  have hsum2 : (∑ bp, lam (2 * u + 1, x + 1) (2 * u + 3, x + 1) bp *
        Tval F bp (2 * u + 1, t1)
          (d12Of x (2 * u + 1) false true)) =
      lam (2 * u + 1, x + 1) (2 * u + 3, x + 1)
        (x, x + u - 2, x + u + 1) :=
    sum_Tval_single
      ((by decide : ∀ x u t : Fin 5,
        Tbool (x, x + u - 2, x + u + 1) (2 * u + 1, t)
          (d12Of x (2 * u + 1) false true) = true) x u t1)
      (fun bp hne hbp => by
        rcases hsupp t1 bp hbp with rfl | ⟨-, ht'⟩
        · exact absurd rfl hne
        · exact absurd ht' ht)
  have hsum3 : (∑ bp, lam (2 * u + 1, x + 1) (2 * u + 1, t1) bp *
        Tval F bp (2 * u + 3, x + 1)
          (d12Of x (2 * u + 1) false true)) = 0 :=
    sum_Tval_zero (fun bp hbp => absurd (Tbool_row hbp).2
      (by first | (clear * - x u t1 t2 tc t2o r; revert x u t1 t2 tc t2o r; decide) | (clear * - x u t1 t2; revert x u t1 t2; decide) | (clear * - x u t1; revert x u t1; decide) | (clear * - x u tc t2o; revert x u tc t2o; decide) | (clear * - x u; revert x u; decide)))
  rw [hsum1, hsum2, hsum3] at h
  linear_combination h

end StageD

/-! ### The 1575 parameters and kernel determination -/

/-- Offset `1, 2, 3, 4` in `Fin 5`, indexed by `Fin 4`. -/
def off4 (k : Fin 4) : Fin 5 := ⟨k.val + 1, by have := k.isLt; omega⟩

/-- Parameter index type: 1000 component representatives for
`δ = 3, 4`, 300 star/A' singletons, 25 for `δ = 1`, 125 F-class
(`δ = 2`), 125 G-class (`δ = 0`).  Total 1575. -/
abbrev ParamIdx :=
  (Bool × Fin 5 × Fin 5 × Fin 4 × Fin 5) ⊕
  (Bool × Fin 5 × Fin 5 × Fin 6) ⊕
  (Fin 5 × Fin 5) ⊕
  (Fin 5 × Fin 5 × Fin 5) ⊕
  (Fin 5 × Fin 5 × Fin 5)

/-- Representative coefficient for each parameter.  `side = false`
is the `δ = 3` class (core row `2u`), `side = true` is `δ = 4`
(core row `2u + 1`). -/
def repVar : ParamIdx →
    (Fin 5 × Fin 5) × (Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)
  | Sum.inl (side, x, u, k, t2o) =>
      let yc := if side then 2 * u + 1 else 2 * u
      ((yc, x), (yc + off4 k, t2o),
        (x, x + u, x + u + (if side then 4 else 3)))
  | Sum.inr (Sum.inl (side, x, u, k)) =>
      let yc := if side then 2 * u + 1 else 2 * u
      let s := if side then x + 2 else x + 1
      if h : k.val < 4 then
        ((yc, s), (yc, s + off4 ⟨k.val, h⟩),
          (x, x + u, x + u + (if side then 4 else 3)))
      else
        ((yc, s), (yc + 2, x + ⟨k.val - 3, by
            have := k.isLt; omega⟩),
          (x, x + u, x + u + (if side then 4 else 3)))
  | Sum.inr (Sum.inr (Sum.inl (x, u))) =>
      ((2 * u, x), (2 * u + 1, x), (x, x + u, x + u + 1))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (x, u, t2o)))) =>
      ((2 * u, x + 2), (2 * u + 3, t2o), (x, x + u, x + u + 2))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (x, u, t1)))) =>
      ((2 * u + 1, t1), (2 * u + 3, x + 1), (x, x + u, x + u))

lemma paramIdx_card : Fintype.card ParamIdx = 1575 := by
  simp [ParamIdx, Fintype.card_sum, Fintype.card_prod]

/-- Restriction of coefficients t2o the 1575 parameters. -/
def paramMap (F : Type*) [Field F] :
    ((Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F) →ₗ[F] (ParamIdx → F) where
  toFun lam idx :=
    lam (repVar idx).1 (repVar idx).2.1 (repVar idx).2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma off4_exists : ∀ (y u : Fin 5), y ≠ 2 * u →
    ∃ k : Fin 4, 2 * u + off4 k = y := by decide

lemma off4_exists' : ∀ (y u : Fin 5), y ≠ 2 * u + 1 →
    ∃ k : Fin 4, 2 * u + 1 + off4 k = y := by decide

/-- Kernel determination: an alternating kernel coefficient whose
1575 parameters all vanish is identically zero. -/
lemma kernel_det {F : Type*} [Field F]
    {lam : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) →
      (Fin 5 × Fin 5 × Fin 5) → F}
    (halt0 : ∀ a bp, lam a a bp = 0)
    (halt : ∀ a b bp, lam b a bp = -lam a b bp)
    (heq : ∀ a1 a2 a3 c,
      (∑ bp, lam a2 a3 bp * Tval F bp a1 c) -
        (∑ bp, lam a1 a3 bp * Tval F bp a2 c) +
        (∑ bp, lam a1 a2 bp * Tval F bp a3 c) = 0)
    (hpar : paramMap F lam = 0) :
    lam = 0 := by
  have hpar' : ∀ idx : ParamIdx,
      lam (repVar idx).1 (repVar idx).2.1 (repVar idx).2.2 = 0 := by
    intro idx
    have h := congrFun hpar idx
    simpa [paramMap] using h
  funext a b bp
  obtain ⟨y1, t1⟩ := a
  obtain ⟨y2, t2⟩ := b
  obtain ⟨x, ax, bx⟩ := bp
  set u := ax - x with hu
  have hax : ax = x + u := by
    rw [hu]; clear * - x ax; revert x ax; decide
  have hbx : bx = x + u + (bx - ax) := by
    rw [hu]; clear * - x ax bx; revert x ax bx; decide
  rw [hax, hbx]
  show lam (y1, t1) (y2, t2) (x, x + u, x + u + (bx - ax)) = 0
  -- star parameters, δ = 3 and δ = 4
  have star3 : ∀ (uu t2o : Fin 5), t2o ≠ x + 1 →
      lam (2 * uu, x + 1) (2 * uu, t2o) (x, x + uu, x + uu + 3) = 0 := by
    intro uu t2o hto
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, x + 1 + off4 k = t2o := by
      clear * - x t2o hto; revert x t2o hto; decide
    have h := hpar' (Sum.inr (Sum.inl
      (false, x, uu, ⟨k.val, by have := k.isLt; omega⟩)))
    rw [← hk]
    simpa [repVar, k.isLt] using h
  have star4 : ∀ (uu t2o : Fin 5), t2o ≠ x + 2 →
      lam (2 * uu + 1, x + 2) (2 * uu + 1, t2o)
        (x, x + uu, x + uu + 4) = 0 := by
    intro uu t2o hto
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, x + 2 + off4 k = t2o := by
      clear * - x t2o hto; revert x t2o hto; decide
    have h := hpar' (Sum.inr (Sum.inl
      (true, x, uu, ⟨k.val, by have := k.isLt; omega⟩)))
    rw [← hk]
    simpa [repVar, k.isLt] using h
  -- δ = 3, core row first, other row different
  have det3 : ∀ (uu tc r t2o : Fin 5), r ≠ 2 * uu →
      lam (2 * uu, tc) (r, t2o) (x, x + uu, x + uu + 3) = 0 := by
    intro uu tc r t2o hr
    by_cases hA : tc = x + 1 ∧ r = 2 * uu + 2 ∧
        (t2o = x + 1 ∨ t2o = x + 2)
    · obtain ⟨htc, hr2, hto⟩ := hA
      rcases hto with rfl | rfl
      · have h := hpar' (Sum.inr (Sum.inl
          (false, x, uu, ⟨4, by omega⟩)))
        rw [htc, hr2]
        simpa [repVar, fin5_two_add_one_add2] using h
      · have h := hpar' (Sum.inr (Sum.inl
          (false, x, uu, ⟨5, by omega⟩)))
        rw [htc, hr2]
        simpa [repVar, fin5_two_add_one_add2] using h
    · rw [comp_d3 heq halt x uu tc r t2o hr hA]
      obtain ⟨k, hk⟩ := off4_exists r uu hr
      have h := hpar' (Sum.inl (false, x, uu, k, t2o))
      simpa [repVar, fin5_two_add_one_add2, hk] using h
  have det3diag : ∀ (uu tc t2o : Fin 5),
      lam (2 * uu, tc) (2 * uu, t2o) (x, x + uu, x + uu + 3) = 0 := by
    intro uu tc t2o
    by_cases htc : tc = x + 1
    · by_cases hto : t2o = x + 1
      · rw [htc, hto]; exact halt0 _ _
      · rw [htc]; exact star3 uu t2o hto
    · by_cases hto : t2o = x + 1
      · have hanti := halt (2 * uu, tc) (2 * uu, t2o)
          (x, x + uu, x + uu + 3)
        rw [hto, star3 uu tc htc] at hanti
        exact hto ▸ neg_eq_zero.mp hanti.symm
      · rw [diag_d3 heq halt x uu tc t2o htc hto,
          star3 uu t2o hto, star3 uu tc htc, sub_zero]
  -- δ = 4, core row first, other row different
  have det4 : ∀ (uu tc r t2o : Fin 5), r ≠ 2 * uu + 1 →
      lam (2 * uu + 1, tc) (r, t2o) (x, x + uu, x + uu + 4) = 0 := by
    intro uu tc r t2o hr
    by_cases hA : tc = x + 2 ∧ r = 2 * uu + 3 ∧
        (t2o = x + 1 ∨ t2o = x + 2)
    · obtain ⟨htc, hr2, hto⟩ := hA
      rcases hto with rfl | rfl
      · have h := hpar' (Sum.inr (Sum.inl
          (true, x, uu, ⟨4, by omega⟩)))
        rw [htc, hr2]
        simpa [repVar, fin5_two_add_one_add2] using h
      · have h := hpar' (Sum.inr (Sum.inl
          (true, x, uu, ⟨5, by omega⟩)))
        rw [htc, hr2]
        simpa [repVar, fin5_two_add_one_add2] using h
    · rw [comp_d4 heq halt x uu tc r t2o hr hA]
      obtain ⟨k, hk⟩ := off4_exists' r uu hr
      have h := hpar' (Sum.inl (true, x, uu, k, t2o))
      simpa [repVar, fin5_two_add_one_add2, hk] using h
  have det4diag : ∀ (uu tc t2o : Fin 5),
      lam (2 * uu + 1, tc) (2 * uu + 1, t2o)
        (x, x + uu, x + uu + 4) = 0 := by
    intro uu tc t2o
    by_cases htc : tc = x + 2
    · by_cases hto : t2o = x + 2
      · rw [htc, hto]; exact halt0 _ _
      · rw [htc]; exact star4 uu t2o hto
    · by_cases hto : t2o = x + 2
      · have hanti := halt (2 * uu + 1, tc) (2 * uu + 1, t2o)
          (x, x + uu, x + uu + 4)
        rw [hto, star4 uu tc htc] at hanti
        exact hto ▸ neg_eq_zero.mp hanti.symm
      · rw [diag_d4 heq halt x uu tc t2o htc hto,
          star4 uu t2o hto, star4 uu tc htc, sub_zero]
  -- δ = 0 ordered alive pattern
  have det0 : ∀ (uu t1 t2 : Fin 5),
      lam (2 * uu + 1, t1) (2 * uu + 3, t2) (x, x + uu, x + uu) = 0 := by
    intro uu t1 t2
    by_cases ht2 : t2 = x + 1
    · rw [ht2]
      have h := hpar' (Sum.inr (Sum.inr (Sum.inr (Sum.inr (x, uu, t1)))))
      simpa [repVar, fin5_two_add_one_add2] using h
    · by_cases ht2' : t2 = x + 2
      · rw [ht2']
        by_cases ht1 : t1 = x + 2
        · -- E via δ = 3 side
          rw [ht1, comp_E heq halt x uu (x + 2),
            E_det3 heq halt x uu (x + 2)
              ((by decide : ∀ x : Fin 5, x + 2 ≠ x + 1) x)]
          have hA : lam (2 * uu + 1, x + 1) (2 * uu + 3, x + 1)
              (x, x + uu - 2, x + uu + 1) = 0 := by
            have h := hpar' (Sum.inr (Sum.inl
              (false, x, uu - 2, ⟨4, by omega⟩)))
            simp [repVar] at h
            have e1 : (2 : Fin 5) * (uu - 2) = 2 * uu + 1 := by
              clear * - uu; revert uu; decide
            have e2 : (2 : Fin 5) * (uu - 2) + 2 = 2 * uu + 3 := by
              clear * - uu; revert uu; decide
            have e3 : x + (uu - 2) = x + uu - 2 := by
              clear * - x uu; revert x uu; decide
            have e4 : x + uu - 2 + 3 = x + uu + 1 := by
              clear * - x uu; revert x uu; decide
            simpa [e1, e3, e4, fin5_two_add_one_add2] using h
          have hC : lam (2 * uu + 1, x + 2) (2 * uu + 3, x + 1)
              (x, x + uu - 2, x + uu + 1) = 0 := by
            have hcomp := comp_d3 heq halt x (uu - 2) (x + 2)
              (2 * uu + 3) (x + 1)
              (by
                intro hcon
                have e1 : (2 : Fin 5) * (uu - 2) = 2 * uu + 1 := by
                  clear * - uu; revert uu; decide
                rw [e1] at hcon
                exact (by decide : ∀ uu : Fin 5, 2 * uu + 3 ≠ 2 * uu + 1) uu hcon)
              (by
                intro hcon
                exact (by decide : ∀ x : Fin 5, x + 2 ≠ x + 1) x
                  hcon.1)
            have e1 : (2 : Fin 5) * (uu - 2) = 2 * uu + 1 := by
              clear * - uu; revert uu; decide
            have e3 : x + (uu - 2) = x + uu - 2 := by
              clear * - x uu; revert x uu; decide
            have e4 : x + uu - 2 + 3 = x + uu + 1 := by
              clear * - x uu; revert x uu; decide
            rw [e1, e3, e4] at hcomp
            rw [hcomp]
            have h := hpar' (Sum.inl (false, x, uu - 2, ⟨1, by omega⟩,
              x + 1))
            simp [repVar] at h
            have e2 : (2 : Fin 5) * (uu - 2) + 2 = 2 * uu + 3 := by
              clear * - uu; revert uu; decide
            simpa [e1, e3, off4, fin5_two_add_one_add2,
              (by clear * - x uu; revert x uu; decide :
                ∀ x uu : Fin 5, x + (uu - 2) + 3 = x + uu + 1) x uu,
              (by clear * - x uu; revert x uu; decide :
                ∀ x uu : Fin 5, x + uu - 2 + 3 = x + uu + 1) x uu]
              using h
          rw [hA, hC, sub_zero]
        · rw [E_det4 heq halt x uu t1 ht1]
          have hA : lam (2 * uu + 1, x + 2) (2 * uu + 3, x + 2)
              (x, x + uu, x + uu + 4) = 0 := by
            have h := hpar' (Sum.inr (Sum.inl
              (true, x, uu, ⟨5, by omega⟩)))
            simp [repVar] at h
            simpa [fin5_two_add_one_add2] using h
          have hC : lam (2 * uu + 1, t1) (2 * uu + 3, x + 2)
              (x, x + uu, x + uu + 4) = 0 :=
            det4 uu t1 (2 * uu + 3) (x + 2)
              (by clear * - uu; revert uu; decide)
          rw [hA, hC, sub_zero]
      · exact dead_d0_kill3 heq halt x uu t1 t2 ht2 ht2'
  -- δ = 2 ordered alive pattern
  have det2 : ∀ (uu t2 t1 : Fin 5),
      lam (2 * uu, t2) (2 * uu + 3, t1) (x, x + uu, x + uu + 2) = 0 := by
    intro uu t2 t1
    by_cases ht2 : t2 = x + 2
    · rw [ht2]
      have h := hpar' (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (x, uu, t1)))))
      simpa [repVar, fin5_two_add_one_add2] using h
    · by_cases ht2' : t2 = x + 1
      · rw [ht2']
        have hanti := halt (2 * uu, x + 1) (2 * uu + 3, t1)
          (x, x + uu, x + uu + 2)
        have hE : lam (2 * uu + 3, t1) (2 * uu, x + 1)
            (x, x + uu, x + uu + 2) = 0 := by
          have hcomp := comp_E heq halt x (uu + 1) t1
          have e1 : (2 : Fin 5) * (uu + 1) + 1 = 2 * uu + 3 := by
            clear * - uu; revert uu; decide
          have e2 : (2 : Fin 5) * (uu + 1) + 3 = 2 * uu := by
            clear * - uu; revert uu; decide
          have e3 : x + (uu + 1) - 1 = x + uu := by
            clear * - x uu; revert x uu; decide
          have e4 : x + (uu + 1) + 1 = x + uu + 2 := by
            clear * - x uu; revert x uu; decide
          rw [e1, e2, e3, e4] at hcomp
          rw [← hcomp]
          have hdet := det0 (uu + 1) t1 (x + 2)
          rw [e1, e2] at hdet
          have e5 : x + (uu + 1) = x + uu + 1 := by
            clear * - x uu; revert x uu; decide
          simpa [e5] using hdet
        rw [hE] at hanti
        exact neg_eq_zero.mp hanti.symm
      · exact dead_d2_kill3 heq halt x uu t1 t2 ht2' ht2
  -- main dispatch on δ = bx - ax
  have hdelta : bx - ax = 0 ∨ bx - ax = 1 ∨ bx - ax = 2 ∨
      bx - ax = 3 ∨ bx - ax = 4 := by
    clear * - bx ax; revert bx ax; decide
  rcases hdelta with hd | hd | hd | hd | hd <;> rw [hd]
  · -- δ = 0
    have hpat : (y1 ≠ 2 * u + 3 ∧ y2 ≠ 2 * u + 3) ∨
        (y1 ≠ 2 * u + 1 ∧ y2 ≠ 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u + 3) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u + 1) := by
      generalize u = u'; clear * - y1 y2 u'; revert y1 y2 u'; decide
    rcases hpat with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e : x + u + (0 : Fin 5) = x + u := by simp
      rw [e]; exact dead_d0_kill1 heq halt x u h1 h2
    · have e : x + u + (0 : Fin 5) = x + u := by simp
      rw [e]; exact dead_d0_kill2 heq halt x u h1 h2
    · have e : x + u + (0 : Fin 5) = x + u := by simp
      rw [e]; exact det0 u t1 t2
    · have e : x + u + (0 : Fin 5) = x + u := by simp
      rw [e]
      have hanti := halt (2 * u + 3, t1) (2 * u + 1, t2)
        (x, x + u, x + u)
      rw [det0 u t2 t1] at hanti
      exact neg_eq_zero.mp hanti.symm
  · -- δ = 1
    have hpat : (y1 = 2 * u ∧ y2 = 2 * u + 1) ∨
        (y1 = 2 * u + 1 ∧ y2 = 2 * u) ∨
        ((y1 ≠ 2 * u ∧ y2 ≠ 2 * u) ∨
          (y1 ≠ 2 * u + 1 ∧ y2 ≠ 2 * u + 1)) := by
      generalize u = u'; clear * - y1 y2 u'; revert y1 y2 u'; decide
    rcases hpat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hrow
    · rw [comp_d1 heq halt x u t1 t2]
      have h := hpar' (Sum.inr (Sum.inr (Sum.inl (x, u))))
      simpa [repVar, fin5_two_add_one_add2] using h
    · have hanti := halt (2 * u + 1, t1) (2 * u, t2)
        (x, x + u, x + u + 1)
      rw [comp_d1 heq halt x u t2 t1] at hanti
      have h := hpar' (Sum.inr (Sum.inr (Sum.inl (x, u))))
      simp [repVar] at h
      rw [h] at hanti
      exact neg_eq_zero.mp hanti.symm
    · exact dead_d1 heq x u hrow
  · -- δ = 2
    have hpat : (y1 ≠ 2 * u ∧ y2 ≠ 2 * u) ∨
        (y1 ≠ 2 * u + 3 ∧ y2 ≠ 2 * u + 3) ∨
        (y1 = 2 * u ∧ y2 = 2 * u + 3) ∨
        (y1 = 2 * u + 3 ∧ y2 = 2 * u) := by
      generalize u = u'; clear * - y1 y2 u'; revert y1 y2 u'; decide
    rcases hpat with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact dead_d2_kill1 heq halt x u h1 h2
    · exact dead_d2_kill2 heq halt x u h1 h2
    · exact det2 u t1 t2
    · have hanti := halt (2 * u + 3, t1) (2 * u, t2)
        (x, x + u, x + u + 2)
      rw [det2 u t2 t1] at hanti
      exact neg_eq_zero.mp hanti.symm
  · -- δ = 3
    by_cases h1 : y1 = 2 * u
    · by_cases h2 : y2 = 2 * u
      · rw [h1, h2]; exact det3diag u t1 t2
      · rw [h1]; exact det3 u t1 y2 t2 h2
    · by_cases h2 : y2 = 2 * u
      · rw [h2]
        have hanti := halt (y1, t1) (2 * u, t2) (x, x + u, x + u + 3)
        rw [det3 u t2 y1 t1 h1] at hanti
        exact neg_eq_zero.mp hanti.symm
      · exact dead_d3 heq x u h1 h2
  · -- δ = 4
    by_cases h1 : y1 = 2 * u + 1
    · by_cases h2 : y2 = 2 * u + 1
      · rw [h1, h2]; exact det4diag u t1 t2
      · rw [h1]; exact det4 u t1 y2 t2 h2
    · by_cases h2 : y2 = 2 * u + 1
      · rw [h2]
        have hanti := halt (y1, t1) (2 * u + 1, t2)
          (x, x + u, x + u + 4)
        rw [det4 u t2 y1 t1 h1] at hanti
        exact neg_eq_zero.mp hanti.symm
      · exact dead_d4 heq x u h1 h2

/-! ### Dimension count -/

/-- Encoding of slice points as `Fin 25`. -/
def encPt (a : Fin 5 × Fin 5) : Fin 25 :=
  ⟨5 * a.1.val + a.2.val, by
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    omega⟩

lemma encPt_inj : ∀ a b : Fin 5 × Fin 5, encPt a = encPt b → a = b := by
  decide

/-- Unordered pairs of slice points. -/
abbrev PairIdx := {q : (Fin 5 × Fin 5) × (Fin 5 × Fin 5) //
  encPt q.1 < encPt q.2}

lemma pairIdx_card : Fintype.card PairIdx = 300 := by decide

lemma altSub_finrank (F : Type*) [Field F] :
    Module.finrank F (altSub F) = 37500 := by
  classical
  let e1 : altSub F →ₗ[F] (PairIdx × (Fin 5 × Fin 5 × Fin 5) → F) :=
    { toFun := fun lam p => lam.1 p.1.1.1 p.1.1.2 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e2 : (PairIdx × (Fin 5 × Fin 5 × Fin 5) → F) →ₗ[F] altSub F :=
    { toFun := fun g => ⟨fun a b bp =>
      if h : encPt a < encPt b then g (⟨(a, b), h⟩, bp)
      else if h2 : encPt b < encPt a then -g (⟨(b, a), h2⟩, bp)
      else 0, by
      constructor
      · intro a bp
        simp
      · intro a b bp
        show (if h : encPt b < encPt a then g (⟨(b, a), h⟩, bp)
            else if h2 : encPt a < encPt b then
              -g (⟨(a, b), h2⟩, bp) else 0) =
          -(if h : encPt a < encPt b then g (⟨(a, b), h⟩, bp)
            else if h2 : encPt b < encPt a then
              -g (⟨(b, a), h2⟩, bp) else 0)
        by_cases h : encPt a < encPt b
        · rw [dite_eq_right (by omega : ¬ encPt b < encPt a), dite_eq_left h,
            dite_eq_left h]
        · by_cases h2 : encPt b < encPt a
          · rw [dite_eq_left h2, dite_eq_right h, dite_eq_left h2, neg_neg]
          · rw [dite_eq_right h2, dite_eq_right h, dite_eq_right h, dite_eq_right h2,
              neg_zero]⟩
      map_add' := fun g₁ g₂ => by
        apply Subtype.ext
        funext a b bp
        show (if h : encPt a < encPt b then
              (g₁ + g₂) (⟨(a, b), h⟩, bp)
            else if h2 : encPt b < encPt a then
              -(g₁ + g₂) (⟨(b, a), h2⟩, bp) else 0) =
          (if h : encPt a < encPt b then g₁ (⟨(a, b), h⟩, bp)
            else if h2 : encPt b < encPt a then
              -g₁ (⟨(b, a), h2⟩, bp) else 0) +
          (if h : encPt a < encPt b then g₂ (⟨(a, b), h⟩, bp)
            else if h2 : encPt b < encPt a then
              -g₂ (⟨(b, a), h2⟩, bp) else 0)
        by_cases h : encPt a < encPt b
        · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
          rfl
        · by_cases h2 : encPt b < encPt a
          · rw [dite_eq_right h, dite_eq_left h2, dite_eq_right h, dite_eq_left h2,
              dite_eq_right h, dite_eq_left h2]
            simp only [Pi.add_apply, neg_add]
          · rw [dite_eq_right h, dite_eq_right h2, dite_eq_right h, dite_eq_right h2,
              dite_eq_right h, dite_eq_right h2, add_zero]
      map_smul' := fun c g => by
        apply Subtype.ext
        funext a b bp
        show (if h : encPt a < encPt b then (c • g) (⟨(a, b), h⟩, bp)
            else if h2 : encPt b < encPt a then
              -(c • g) (⟨(b, a), h2⟩, bp) else 0) =
          c • (if h : encPt a < encPt b then g (⟨(a, b), h⟩, bp)
            else if h2 : encPt b < encPt a then
              -g (⟨(b, a), h2⟩, bp) else 0)
        by_cases h : encPt a < encPt b
        · rw [dite_eq_left h, dite_eq_left h]
          rfl
        · by_cases h2 : encPt b < encPt a
          · rw [dite_eq_right h, dite_eq_left h2, dite_eq_right h, dite_eq_left h2]
            simp only [Pi.smul_apply, smul_eq_mul, mul_neg]
          · rw [dite_eq_right h, dite_eq_right h2, dite_eq_right h, dite_eq_right h2,
              smul_zero] }
  have hequiv : altSub F ≃ₗ[F]
      (PairIdx × (Fin 5 × Fin 5 × Fin 5) → F) :=
    LinearEquiv.ofLinearMap e1 e2
      (by
        apply LinearMap.ext fun g => ?_
        funext p
        obtain ⟨⟨⟨a, b⟩, hab⟩, bp⟩ := p
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        show (if h : encPt a < encPt b then g (⟨(a, b), h⟩, bp)
            else if h2 : encPt b < encPt a then
              -g (⟨(b, a), h2⟩, bp) else 0) =
          g (⟨(a, b), hab⟩, bp)
        rw [dite_eq_left hab])
      (by
        apply LinearMap.ext fun lam => ?_
        apply Subtype.ext
        funext a b bp
        obtain ⟨hdiag, hanti⟩ := lam.2
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        show (if h : encPt a < encPt b then lam.1 a b bp
            else if h2 : encPt b < encPt a then -lam.1 b a bp
            else 0) = lam.1 a b bp
        by_cases h : encPt a < encPt b
        · rw [dite_eq_left h]
        · by_cases h2 : encPt b < encPt a
          · rw [dite_eq_right h, dite_eq_left h2, hanti a b bp, neg_neg]
          · have hab : a = b := by
              apply encPt_inj
              omega
            rw [dite_eq_right h, dite_eq_right h2, hab]
            exact (hdiag b bp).symm)
  rw [hequiv.finrank_eq, Module.finrank_pi, Fintype.card_prod,
    pairIdx_card]
  simp

lemma finrank_ker2_le (F : Type*) [Field F] :
    Module.finrank F
      (LinearMap.ker ((koszul2Map F).comp (altSub F).subtype)) ≤
      1575 := by
  have hinj : Function.Injective
      (((paramMap F).comp (altSub F).subtype).comp
        (LinearMap.ker
          ((koszul2Map F).comp (altSub F).subtype)).subtype) := by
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
        LinearMap.ker (koszul2Map F) := by
      rw [LinearMap.mem_ker, map_sub]
      have hu : koszul2Map F u.1.1 = 0 := by
        have h := u.2
        simp only [LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.subtype_apply] at h
        exact h
      have hv : koszul2Map F v.1.1 = 0 := by
        have h := v.2
        simp only [LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.subtype_apply] at h
        exact h
      rw [hu, hv, sub_self]
    have hzero : u.1.1 - v.1.1 = 0 :=
      kernel_det hdiff_alt.1 hdiff_alt.2
        (ker2_equation hdiff_ker) hdiff_param
    exact sub_eq_zero.mp hzero
  calc Module.finrank F
        (LinearMap.ker ((koszul2Map F).comp (altSub F).subtype))
      ≤ Module.finrank F (ParamIdx → F) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = 1575 := by
        rw [Module.finrank_pi, paramIdx_card]

/-- Pairs avoiding a distinguished slice point. -/
abbrev PairIdxAvoid (a0 : Fin 5 × Fin 5) :=
  {q : (Fin 5 × Fin 5) × (Fin 5 × Fin 5) //
    q.1 ≠ a0 ∧ q.2 ≠ a0 ∧ encPt q.1 < encPt q.2}

lemma pairIdxAvoid_card : ∀ a0 : Fin 5 × Fin 5,
    Fintype.card (PairIdxAvoid a0) = 276 := by decide

lemma lower131_field {F : Type*} [Field F] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → F)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → F)
    (hcp : ∀ X Y Z, Wpair F X Y Z = ∑ t, f t X * g t Y * h t Z) :
    131 ≤ r := by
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
  -- M_t a b = ∑ bp, lam a b bp * f t bp, as a linear map in lam
  set Mmap : Fin r → (altSub F →ₗ[F]
      ((Fin 5 × Fin 5) → (Fin 5 × Fin 5) → F)) := fun t =>
    { toFun := fun lam a b => ∑ bp, lam.1 a b bp * f t bp
      map_add' := fun lam mu => by
        funext a b
        simp only [Submodule.coe_add, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun c lam => by
        funext a b
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun bp _ => by ring }
    with hMmap
  -- Theta: lam ↦ (t, pair avoiding a0 t) ↦ wedge evaluation at a0
  set Theta : altSub F →ₗ[F]
      ((Σ t : Fin r, PairIdxAvoid (a0 t)) → F) :=
    { toFun := fun lam p =>
      Mmap p.1 lam p.2.1.1 p.2.1.2 * G p.1 (a0 p.1) -
        Mmap p.1 lam p.2.1.1 (a0 p.1) * G p.1 p.2.1.2 +
        Mmap p.1 lam p.2.1.2 (a0 p.1) * G p.1 p.2.1.1
      map_add' := fun lam mu => by
        funext p
        simp only [Pi.add_apply, map_add]
        ring
      map_smul' := fun c lam => by
        funext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          map_smul]
        ring }
  have hker_le : LinearMap.ker Theta ≤
      LinearMap.ker ((koszul2Map F).comp (altSub F).subtype) := by
    intro lam hlam
    rw [LinearMap.mem_ker] at hlam ⊢
    show koszul2Map F lam.1 = 0
    funext p
    obtain ⟨a1, a2, a3, c⟩ := p
    -- expand koszul2 in terms of M, G, H
    have hL : ∀ (a b a' : Fin 5 × Fin 5) (c : Fin 64 × Fin 64),
        (∑ bp, lam.1 a b bp * Tval F bp a' c) =
          ∑ t, Mmap t lam a b * G t a' * H t c := by
      intro a b a' c
      simp only [hT, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Mmap, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun bp _ => by ring
    have hkos : koszul2Map F lam.1 (a1, a2, a3, c) =
        ∑ t, H t c * (Mmap t lam a2 a3 * G t a1 -
          Mmap t lam a1 a3 * G t a2 +
          Mmap t lam a1 a2 * G t a3) := by
      simp only [koszul2Map, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hL a2 a3 a1 c, hL a1 a3 a2 c, hL a1 a2 a3 c,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hkos]
    refine Finset.sum_eq_zero fun t _ => ?_
    rcases ha0_spec t with hG0 | hGall
    · -- Theta equations for ordered pairs avoiding a0 t
      have hTheta : ∀ a b : Fin 5 × Fin 5, a ≠ a0 t → b ≠ a0 t →
          Mmap t lam a b * G t (a0 t) -
            Mmap t lam a (a0 t) * G t b +
            Mmap t lam b (a0 t) * G t a = 0 := by
        intro a b ha hb
        by_cases hab : a = b
        · subst hab
          have hdiag : Mmap t lam a a = 0 := by
            simp only [Mmap, LinearMap.coe_mk, AddHom.coe_mk]
            refine Finset.sum_eq_zero fun bp _ => by
              rw [lam.2.1 a bp, zero_mul]
          rw [hdiag]
          ring
        · have hanti : ∀ p q : Fin 5 × Fin 5,
              Mmap t lam q p = -Mmap t lam p q := by
            intro p q
            simp only [Mmap, LinearMap.coe_mk, AddHom.coe_mk,
              ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun bp _ => by
              rw [lam.2.2 p q bp, neg_mul]
          by_cases henc : encPt a < encPt b
          · have h := congrFun hlam ⟨t, ⟨(a, b), ha, hb, henc⟩⟩
            exact h
          · have henc2 : encPt b < encPt a := by
              have hne : encPt a ≠ encPt b := by
                intro hcon
                exact hab (encPt_inj a b hcon)
              omega
            have h : Mmap t lam b a * G t (a0 t) -
                Mmap t lam b (a0 t) * G t a +
                Mmap t lam a (a0 t) * G t b = 0 :=
              congrFun hlam ⟨t, ⟨(b, a), hb, ha, henc2⟩⟩
            rw [hanti a b, hanti (a0 t) a, hanti (a0 t) b] at h
            rw [hanti (a0 t) a, hanti (a0 t) b]
            linear_combination -h
      -- wedge expression vanishes
      have hwedge : Mmap t lam a2 a3 * G t a1 -
          Mmap t lam a1 a3 * G t a2 +
          Mmap t lam a1 a2 * G t a3 = 0 := by
        have hanti : ∀ p q : Fin 5 × Fin 5,
            Mmap t lam q p = -Mmap t lam p q := by
          intro p q
          simp only [Mmap, LinearMap.coe_mk, AddHom.coe_mk,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun bp _ => by
            rw [lam.2.2 p q bp, neg_mul]
        have hdiag : ∀ p : Fin 5 × Fin 5, Mmap t lam p p = 0 := by
          intro p
          simp only [Mmap, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_eq_zero fun bp _ => by
            rw [lam.2.1 p bp, zero_mul]
        by_cases h12 : a1 = a2
        · subst h12
          rw [hdiag a1]
          ring
        by_cases h13 : a1 = a3
        · subst h13
          rw [hdiag a1, hanti a2 a1]
          ring
        by_cases h23 : a2 = a3
        · subst h23
          rw [hdiag a2]
          ring
        by_cases h1 : a1 = a0 t
        · subst h1
          have h := hTheta a2 a3
            (fun hcon => h12 hcon.symm)
            (fun hcon => h13 hcon.symm)
          rw [hanti a2 (a0 t), hanti a3 (a0 t)]
          linear_combination h
        by_cases h2 : a2 = a0 t
        · subst h2
          have h := hTheta a1 a3 h1
            (fun hcon => h23 hcon.symm)
          rw [hanti a3 (a0 t)]
          linear_combination -h
        by_cases h3 : a3 = a0 t
        · subst h3
          have h := hTheta a1 a2 h1 h2
          linear_combination h
        · have e12 := hTheta a1 a2 h1 h2
          have e13 := hTheta a1 a3 h1 h3
          have e23 := hTheta a2 a3 h2 h3
          have hmul : G t (a0 t) * (Mmap t lam a2 a3 * G t a1 -
              Mmap t lam a1 a3 * G t a2 +
              Mmap t lam a1 a2 * G t a3) = 0 := by
            linear_combination
              G t a1 * e23 - G t a2 * e13 + G t a3 * e12
          exact (mul_eq_zero.mp hmul).resolve_left hG0
      rw [hwedge, mul_zero]
    · rw [hGall a1, hGall a2, hGall a3]
      ring
  have hdim_alt := altSub_finrank F
  have hrn := LinearMap.finrank_range_add_finrank_ker Theta
  have hker_dim : Module.finrank F (LinearMap.ker Theta) ≤ 1575 :=
    le_trans (Submodule.finrank_mono hker_le) (finrank_ker2_le F)
  have hrange_dim : Module.finrank F (LinearMap.range Theta) ≤
      276 * r := by
    calc Module.finrank F (LinearMap.range Theta)
        ≤ Module.finrank F ((Σ t : Fin r, PairIdxAvoid (a0 t)) → F) :=
          Submodule.finrank_le _
      _ = 276 * r := by
          rw [Module.finrank_pi, Fintype.card_sigma]
          simp [pairIdxAvoid_card, Finset.sum_const, Finset.card_univ,
            mul_comm]
  omega

lemma lower131 {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → R)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → R)
    (hcp : ∀ X Y Z, Wpair R X Y Z = ∑ t, f t X * g t Y * h t Z) :
    131 ≤ r := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  letI := hM
  letI := Ideal.Quotient.field M
  set φ := Ideal.Quotient.mk M with hφ
  refine lower131_field (fun t X => φ (f t X)) (fun t Y => φ (g t Y))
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
    ∃ n, 131 ≤ n ∧ n ≤ 225 ∧ ∀ r,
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
    exact lower131 f g h hcp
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
`n` with `131 ≤ n ≤ 225`, and the same minimum governs the terminal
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
      ∃ n, 131 ≤ n ∧ n ≤ 225 ∧ ∀ r, (cp W r ↔ n ≤ r) ∧ (cp K r ↔ n ≤ r)) := by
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
