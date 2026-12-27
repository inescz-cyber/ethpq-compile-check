-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import EthLib.Cryptography.Proofs.Models.KeccakBits
import EthLib.Cryptography.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.Linear
import EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace Contribution

open EthLib.Cryptography.Models.KeccakBits (xy zcoord column theta rho pi chi
  rhoOffset rhoOffset_eq rhoOffset_lt ofLanes theta_ofLanes rho_ofLanes
  pi_ofLanes chi_ofLanes stateBit_ofLanes stateBit_index)
open EthLib.Cryptography.Hash.Keccak (State bitIndex lambda RHO LANES bit_chi)

/-! ## The lambda wiring tensor in closed form -/

def rhoOff (x y : Fin 5) : Fin 64 :=
  ⟨(RHO[x.val + 5 * y.val]'(by simp only [LANES]; omega)).toNat, by
    rw [← rhoOffset_eq]; exact rhoOffset_lt x y⟩

lemma rhoOff_val (x y : Fin 5) : (rhoOff x y).val = rhoOffset x y := by
  simp [rhoOff, rhoOffset_eq]

lemma xy_3mul (x y : Fin 5) : xy (x.val + 3 * y.val) = x + 3 * y := by
  revert x y; decide
lemma xy_4 (x : Fin 5) : xy (x.val + 4) = x - 1 := by revert x; decide
lemma xy_1 (x : Fin 5) : xy (x.val + 1) = x + 1 := by revert x; decide

lemma zcoord_sub (z r : Fin 64) : zcoord (z.val + 64 - r.val) = z - r := by
  apply Fin.ext
  simp only [zcoord, Fin.val_sub]
  have hr : r.val < 64 := r.isLt
  omega

lemma zcoord_pred (w : Fin 64) : zcoord (w.val + 63) = w - 1 := by
  apply Fin.ext
  simp only [zcoord, Fin.val_sub]
  change (w.val + 63) % 64 = (64 - 1 + w.val) % 64
  omega

lemma fin5_triple_ne (u : Fin 5) :
    u ≠ u - 1 ∧ u ≠ u + 1 ∧ u - 1 ≠ u + 1 := by
  revert u; decide

/-- Singleton wiring bit of `lambda = pi ∘ rho ∘ theta`. -/
def lamBit (x ax y ay : Fin 5) (z az : Fin 64) : Bool :=
  pi (rho (theta (fun x' y' z' ↦
    Nat.beq x'.val ax.val && Nat.beq y'.val ay.val && Nat.beq z'.val az.val))) x y z

/-- Closed form: only the depth offset `d = z - az` matters. -/
def lamBool (x ax y ay : Fin 5) (d : Fin 64) : Bool :=
  let u : Fin 5 := x + 3 * y
  let r : Fin 64 := rhoOff u x
  (ax == u && ay == x && d == r) ||
  (ax == u - 1 && d == r) ||
  (ax == u + 1 && d == r + 1)

lemma xor5_single (ay : Fin 5) (p : Bool) :
    (((((p && (0 == ay)) ^^ (p && (1 == ay))) ^^ (p && (2 == ay))) ^^
      (p && (3 == ay))) ^^ (p && (4 == ay))) = p := by
  cases p <;> revert ay <;> decide

lemma beq_sub_iff (z r az : Fin 64) :
    ((z - r) == az) = ((z - az) == r) := by
  by_cases h : z - r = az
  · have h' : z - az = r := by rw [← h, sub_sub_cancel]
    simp [h, h']
  · have h' : z - az ≠ r := fun heq ↦ h (by rw [← heq, sub_sub_cancel])
    simp [h, h']

lemma lamBit_eq_lamBool (x ax y ay : Fin 5) (z az : Fin 64) :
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


lemma cond_and_mul {R : Type*} [CommRing R] (a b : Bool) :
    cond (a && b) (1 : R) 0 = cond a 1 0 * cond b 1 0 := by
  cases a <;> cases b <;> simp

lemma xy_2 (x : Fin 5) : xy (x.val + 2) = x + 2 := by
  revert x; decide

/-! ## The paired chi-lambda wiring tensor -/

/-- Paired wiring bit: product of the lambda singleton bits at output
lanes `x + 1` and `x + 2`, grouped as `X = (x, ax, bx)`,
`Y = (y, ay, by)`, `Z = (z, az, bz)`. -/
def Wpair (R : Type*) [CommRing R]
    (X Y : Fin 5 × Fin 5 × Fin 5) (Z : Fin 64 × Fin 64 × Fin 64) : R :=
  cond (lamBit (X.1 + 1) X.2.1 Y.1 Y.2.1 Z.1 Z.2.1) 1 0 *
  cond (lamBit (X.1 + 2) X.2.2 Y.1 Y.2.2 Z.1 Z.2.2) 1 0

def wBool (x ax bx y ay by_ : Fin 5) (d1 d2 : Fin 64) : Bool :=
  lamBool (x + 1) ax y ay d1 && lamBool (x + 2) bx y by_ d2

lemma Wpair_eq {R : Type*} [CommRing R]
    (X Y : Fin 5 × Fin 5 × Fin 5) (Z : Fin 64 × Fin 64 × Fin 64) :
    Wpair R X Y Z =
      cond (wBool X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2
        (Z.1 - Z.2.1) (Z.1 - Z.2.2)) 1 0 := by
  unfold Wpair wBool
  rw [← cond_and_mul, lamBit_eq_lamBool, lamBit_eq_lamBool]


lemma cond_or_disj {R : Type*} [CommRing R] {b1 b2 : Bool}
    (h : ¬ (b1 = true ∧ b2 = true)) :
    cond (b1 || b2) (1 : R) 0 = cond b1 1 0 + cond b2 1 0 := by
  cases b1 <;> cases b2 <;> simp_all

lemma cond_lamBool {R : Type*} [CommRing R]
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

lemma cond_xor_char2 {R : Type*} [CommRing R] [CharP R 2]
    (a b : Bool) :
    cond (a ^^ b) (1 : R) 0 = cond a 1 0 + cond b 1 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  cases a <;> cases b <;> simp [← two_mul, h2]

lemma ofLanes_eq_bit (A : State) (x y : Fin 5) (z : Fin 64) :
    ofLanes A x y z = A.bit (bitIndex x y z) := by
  have h1 := stateBit_ofLanes A (bitIndex x y z)
  have h2 := stateBit_index (ofLanes A) x y z
  have hidx : (bitIndex x y z).val =
      EthLib.Cryptography.Models.KeccakBits.index x y z := by
    simp [bitIndex, EthLib.Cryptography.Hash.Keccak.laneIndex,
      EthLib.Cryptography.Models.KeccakBits.index]
  rw [← hidx] at h2
  exact h2.symm.trans h1

lemma lambda_bit_ofLanes (A : State) (x y : Fin 5) (z : Fin 64) :
    (lambda A).bit (bitIndex x y z) = pi (rho (theta (ofLanes A))) x y z := by
  rw [← ofLanes_eq_bit, lambda, pi_ofLanes, rho_ofLanes, theta_ofLanes]

lemma sum_cond_beq_fin {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n) (f : Fin n → R) :
    (∑ a : Fin n, cond (a == c) (1 : R) 0 * f a) = f c := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro a _ ha; simp [ha]
  · intro hc; exact absurd (Finset.mem_univ c) hc

lemma sum_cond_sub_beq_fin64 {R : Type*} [CommRing R]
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
lemma lambda_kernel_identity {R : Type*} [CommRing R] [CharP R 2]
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

lemma cond_chi_char2 {R : Type*} [CommRing R] [CharP R 2]
    (a b c : Bool) :
    cond (a ^^ ((!b) && c)) (1 : R) 0 =
      cond a 1 0 + cond c 1 0 + cond b 1 0 * cond c 1 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  cases a <;> cases b <;> cases c <;> simp [← two_mul, h2]

/-- In characteristic two the EthLib `chi ∘ lambda` bit is the two
linear lambda bits plus the paired tensor contracted against ordered
input bit products. -/
lemma chi_lambda_identity {R : Type*} [CommRing R] [CharP R 2]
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

def tapAx (x y : Fin 5) (k : Fin 3) : Fin 5 :=
  if k = 0 then (x + 3 * y) - 1
  else if k = 1 then x + 3 * y
  else (x + 3 * y) + 1

def tapD (x y : Fin 5) (k : Fin 3) : Fin 64 :=
  if k = 2 then rhoOff (x + 3 * y) x + 1 else rhoOff (x + 3 * y) x

def tapAy {R : Type*} [CommRing R] (x : Fin 5) (k : Fin 3)
    (ay : Fin 5) : R :=
  if k = 1 then (if ay = x then 1 else 0) else 1

lemma lamBool_taps {R : Type*} [CommRing R]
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

def e225 : Fin 225 ≃ (Fin 5 × Fin 5) × (Fin 3 × Fin 3) :=
  ((finProdFinEquiv (m := 25) (n := 9)).symm).trans
    (Equiv.prodCongr (finProdFinEquiv (m := 5) (n := 5)).symm
      (finProdFinEquiv (m := 3) (n := 3)).symm)

lemma upper225 {R : Type*} [CommRing R] :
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

def d12Of (x y : Fin 5) (b1 b2 : Bool) : Fin 64 × Fin 64 :=
  (if b1 then rhoOff ((x + 1) + 3 * y) (x + 1) + 1
   else rhoOff ((x + 1) + 3 * y) (x + 1),
   if b2 then rhoOff ((x + 2) + 3 * y) (x + 2) + 1
   else rhoOff ((x + 2) + 3 * y) (x + 2))

lemma d12Of_inj :
    ∀ (x y x' y' : Fin 5) (b1 b2 b1' b2' : Bool),
      d12Of x y b1 b2 = d12Of x' y' b1' b2' →
      x = x' ∧ y = y' ∧ b1 = b1' ∧ b2 = b2' := by decide

lemma lamBool_forces {x ax y ay : Fin 5} {d : Fin 64}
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



/-!
# Keccak196 core lemma: restricted Koszul-Z kernel has dimension at most 119

Formalisation of the core linear-algebra lemma of
`research/keccak-196-uniform-2026-12-27-malam/LAPORAN.md` §1, §3, §4, §6.

Setup (LAPORAN §1): slices `C = Fin 5 × Fin 5`, parameters `mu nu : C → C → F`
arbitrary, and a pair `w = (alpha, beta)` of functions `C → C → F` with
`alpha P P = 0`, `beta P P = 0`.  The kernel hypothesis is taken directly in
the form of Lemma 1 of the report: for every sector `s` and `P ≠ Q`, the
functions

  `x ↦ U_x(P,Q) - U_x(Q,P)` and `x ↦ V_x(P,Q) - V_x(Q,P)`

are constant, where

  `U_x(P,Q) = beta P (x, s+2) * mu (x,s) Q + [Q = (x,s)] * alpha P Q`,
  `V_x(P,Q) = alpha P (x, s+2) * nu (x,s) Q + [Q = (x,s)] * beta P Q`.

Conclusion: the kernel submodule `K mu nu` has `finrank ≤ 119`, for every
field `F` and every `mu, nu`.

Proof (LAPORAN §3–§4): constancy gives propagation `beta^(s+2) = 0 →
alpha^s = 0` and `alpha^(s+2) = 0 → beta^s = 0`; these form a 10-node cycle,
so projection of the kernel to the level `beta^2` (120 coordinates) is
injective and `finrank ≤ 120`.  If equality held, the projection would be
surjective; realising basis vectors then forces `mu` diagonal in sector `0`
(step 1), and one further basis vector forces `alpha^0 = 0`, contradicting
injectivity of the `alpha^0` projection via the cycle (step 2).

Out of scope / UNVERIFIED here: the bridge from the T3 tensor and its Koszul
complex to the Lemma-1 constancy hypothesis, the elimination of 150, and the
per-term bound `CP ≤ 24`.  This file is the isolated core lemma only.
-/

namespace Keccak196Core

/-- Slice index set `C = F₅²`, modelled with `Fin 5` so that concrete index
arithmetic is closed by `decide`. -/
abbrev C : Type := Fin 5 × Fin 5

variable {F : Type*} [Field F]

/-- Ambient space of pairs `(alpha, beta)`. -/
abbrev W (F : Type*) : Type _ := (C → C → F) × (C → C → F)

/-- `U_x(P,Q)` of LAPORAN §1 (sector `s`): the `beta`/`mu` term plus the
spike `[Q = (x,s)] * alpha P Q`, written with an indicator factor so that
linearity in `w` is plain ring arithmetic. -/
def U (mu : C → C → F) (w : W F) (s : Fin 5) (P Q : C) (x : Fin 5) : F :=
  w.2 P (x, s + 2) * mu (x, s) Q + (if Q = (x, s) then 1 else 0) * w.1 P Q

/-- `V_x(P,Q)` of LAPORAN §1: the `alpha`/`nu` term plus the spike
`[Q = (x,s)] * beta P Q`. -/
def V (nu : C → C → F) (w : W F) (s : Fin 5) (P Q : C) (x : Fin 5) : F :=
  w.1 P (x, s + 2) * nu (x, s) Q + (if Q = (x, s) then 1 else 0) * w.2 P Q

/-- The difference whose constancy in `x` is the `U`-half of Lemma 1. -/
def DU (mu : C → C → F) (w : W F) (s : Fin 5) (P Q : C) (x : Fin 5) : F :=
  U mu w s P Q x - U mu w s Q P x

/-- The difference whose constancy in `x` is the `V`-half of Lemma 1. -/
def DV (nu : C → C → F) (w : W F) (s : Fin 5) (P Q : C) (x : Fin 5) : F :=
  V nu w s P Q x - V nu w s Q P x

/-- Kernel predicate: vanishing diagonal plus Lemma-1 constancy of `U`/`V`
differences in every sector. -/
def IsKer (mu nu : C → C → F) (w : W F) : Prop :=
  (∀ P, w.1 P P = 0 ∧ w.2 P P = 0) ∧
    ∀ s P Q, P ≠ Q →
      (∀ x x', DU mu w s P Q x = DU mu w s P Q x') ∧
      (∀ x x', DV nu w s P Q x = DV nu w s P Q x')

/-- The restricted kernel as a submodule of the ambient pair space. -/
def K (mu nu : C → C → F) : Submodule F (W F) where
  carrier := {w | IsKer mu nu w}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun P => ⟨?_, ?_⟩, fun s P Q hPQ => ⟨?_, ?_⟩⟩
    · simp [Prod.fst_add, Pi.add_apply, (ha1 P).1, (hb1 P).1]
    · simp [Prod.snd_add, Pi.add_apply, (ha1 P).2, (hb1 P).2]
    · intro x x'
      have h1 := (ha2 s P Q hPQ).1 x x'
      have h2 := (hb2 s P Q hPQ).1 x x'
      simp only [DU, U, Prod.fst_add, Prod.snd_add, Pi.add_apply] at h1 h2 ⊢
      linear_combination h1 + h2
    · intro x x'
      have h1 := (ha2 s P Q hPQ).2 x x'
      have h2 := (hb2 s P Q hPQ).2 x x'
      simp only [DV, V, Prod.fst_add, Prod.snd_add, Pi.add_apply] at h1 h2 ⊢
      linear_combination h1 + h2
  zero_mem' := by
    refine ⟨fun P => ⟨?_, ?_⟩, fun s P Q _ => ⟨?_, ?_⟩⟩ <;>
      simp [DU, DV, U, V]
  smul_mem' := by
    rintro r a ⟨ha1, ha2⟩
    refine ⟨fun P => ⟨?_, ?_⟩, fun s P Q hPQ => ⟨?_, ?_⟩⟩
    · simp [(ha1 P).1]
    · simp [(ha1 P).2]
    · intro x x'
      have h1 := (ha2 s P Q hPQ).1 x x'
      simp only [DU, U, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] at h1 ⊢
      linear_combination r * h1
    · intro x x'
      have h1 := (ha2 s P Q hPQ).2 x x'
      simp only [DV, V, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] at h1 ⊢
      linear_combination r * h1

lemma mem_K_iff {mu nu : C → C → F} {w : W F} :
    w ∈ K mu nu ↔ IsKer mu nu w :=
  Iff.rfl

/-- There is an index in `Fin 5` distinct from two given indices; used to
pick the auxiliary point `x₀` of Lemma 2 (LAPORAN §3). -/
lemma exists_ne_ne (a b : Fin 5) : ∃ x : Fin 5, x ≠ a ∧ x ≠ b := by
  have h : ∀ a b : Fin 5, ∃ x : Fin 5, x ≠ a ∧ x ≠ b := by decide
  exact h a b

/-- The level `alpha^s` vanishes: `alpha P (x,s) = 0` for all `P, x`. -/
def Alev (w : W F) (s : Fin 5) : Prop :=
  ∀ P x, w.1 P (x, s) = 0

/-- The level `beta^s` vanishes: `beta P (x,s) = 0` for all `P, x`. -/
def Blev (w : W F) (s : Fin 5) : Prop :=
  ∀ P x, w.2 P (x, s) = 0

/-- Propagation, `U`-half (LAPORAN §3, Lemma 2, zero form): if the level
`beta^(s+2)` vanishes then so does `alpha^s`.  Only the constancy equation
at `x = x_Q` versus an auxiliary `x₀` is needed; no explicit formula for
the constant is required. -/
lemma A_of_B {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu) {s : Fin 5}
    (hB : Blev w (s + 2)) : Alev w s := by
  obtain ⟨hdiag, hconst⟩ := mem_K_iff.mp hw
  intro P x
  by_cases hP : P = (x, s)
  · subst hP
    exact (hdiag (x, s)).1
  · obtain ⟨x0, hx0P, hx0x⟩ := exists_ne_ne P.1 x
    have hP0 : P ≠ (x0, s) :=
      fun h => hx0P (congrArg Prod.fst h).symm
    have h := (hconst s P (x, s) hP).1 x x0
    simp only [DU, U] at h
    rw [hB P x, hB (x, s) x, hB P x0, hB (x, s) x0] at h
    simp [hP, hP0, Ne.symm hx0x] at h
    exact h

/-- Propagation, `V`-half: if the level `alpha^(s+2)` vanishes then so does
`beta^s`. -/
lemma B_of_A {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu) {s : Fin 5}
    (hA : Alev w (s + 2)) : Blev w s := by
  obtain ⟨hdiag, hconst⟩ := mem_K_iff.mp hw
  intro P x
  by_cases hP : P = (x, s)
  · subst hP
    exact (hdiag (x, s)).2
  · obtain ⟨x0, hx0P, hx0x⟩ := exists_ne_ne P.1 x
    have hP0 : P ≠ (x0, s) :=
      fun h => hx0P (congrArg Prod.fst h).symm
    have h := (hconst s P (x, s) hP).2 x x0
    simp only [DV, V] at h
    rw [hA P x, hA (x, s) x, hA P x0, hA (x, s) x0] at h
    simp [hP, hP0, Ne.symm hx0x] at h
    exact h

/-- Propagation with the target level named explicitly, so concrete levels
can be chained by `decide`-checked index arithmetic. -/
lemma A_of_B' {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu)
    {s t : Fin 5} (ht : t = s + 2) (hB : Blev w t) : Alev w s := by
  subst ht
  exact A_of_B hw hB

/-- Explicit-level form of `B_of_A`. -/
lemma B_of_A' {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu)
    {s t : Fin 5} (ht : t = s + 2) (hA : Alev w t) : Blev w s := by
  subst ht
  exact B_of_A hw hA

/-- The 10-node cycle (LAPORAN §3): vanishing of `beta^2` propagates
`beta^2 → alpha^0 → beta^3 → alpha^1 → beta^4 → alpha^2 → beta^0 →
alpha^3 → beta^1 → alpha^4` (and back to `beta^2`), hence `w = 0`. -/
lemma eq_zero_of_B2 {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu)
    (hB2 : Blev w 2) : w = 0 := by
  have hA0 : Alev w 0 := A_of_B' hw (by decide) hB2
  have hB3 : Blev w 3 := B_of_A' hw (by decide) hA0
  have hA1 : Alev w 1 := A_of_B' hw (by decide) hB3
  have hB4 : Blev w 4 := B_of_A' hw (by decide) hA1
  have hA2 : Alev w 2 := A_of_B' hw (by decide) hB4
  have hB0 : Blev w 0 := B_of_A' hw (by decide) hA2
  have hA3 : Alev w 3 := A_of_B' hw (by decide) hB0
  have hB1 : Blev w 1 := B_of_A' hw (by decide) hA3
  have hA4 : Alev w 4 := A_of_B' hw (by decide) hB1
  have hA : ∀ s : Fin 5, Alev w s := by
    intro s
    fin_cases s
    · exact hA0
    · exact hA1
    · exact hA2
    · exact hA3
    · exact hA4
  have hB : ∀ s : Fin 5, Blev w s := by
    intro s
    fin_cases s
    · exact hB0
    · exact hB1
    · exact hB2
    · exact hB3
    · exact hB4
  apply Prod.ext <;> funext P Q
  · simpa using hA Q.2 P Q.1
  · simpa using hB Q.2 P Q.1

/-- Vanishing of `alpha^0` also forces `w = 0`: the cycle
`alpha^0 → beta^3 → alpha^1 → beta^4 → alpha^2 → beta^0 → alpha^3 →
beta^1 → alpha^4 → beta^2` reaches `beta^2`. -/
lemma eq_zero_of_A0 {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu)
    (hA0 : Alev w 0) : w = 0 := by
  have hB3 : Blev w 3 := B_of_A' hw (by decide) hA0
  have hA1 : Alev w 1 := A_of_B' hw (by decide) hB3
  have hB4 : Blev w 4 := B_of_A' hw (by decide) hA1
  have hA2 : Alev w 2 := A_of_B' hw (by decide) hB4
  have hB0 : Blev w 0 := B_of_A' hw (by decide) hA2
  have hA3 : Alev w 3 := A_of_B' hw (by decide) hB0
  have hB1 : Blev w 1 := B_of_A' hw (by decide) hA3
  have hA4 : Alev w 4 := A_of_B' hw (by decide) hB1
  have hB2 : Blev w 2 := B_of_A' hw (by decide) hA4
  exact eq_zero_of_B2 hw hB2

/-- Coordinates of the level `beta^2`: pairs `(P, x)` with `(x, 2) ≠ P`.
There are `125 - 5 = 120` of them. -/
abbrev LevelIdx : Type :=
  {q : C × Fin 5 // (q.2, (2 : Fin 5)) ≠ q.1}

/-- Projection of the kernel to the level `beta^2`. -/
def proj (mu nu : C → C → F) : K mu nu →ₗ[F] (LevelIdx → F) where
  toFun w q := w.1.2 q.1.1 (q.1.2, 2)
  map_add' w w' := by
    funext q
    simp
  map_smul' r w := by
    funext q
    simp [smul_eq_mul]

lemma proj_apply {mu nu : C → C → F} (w : K mu nu) (q : LevelIdx) :
    proj mu nu w q = w.1.2 q.1.1 (q.1.2, 2) :=
  rfl

/-- The level `beta^2` has dimension 120. -/
lemma finrank_level : Module.finrank F (LevelIdx → F) = 120 := by
  rw [Module.finrank_fintype_fun_eq_card]
  decide

/-- The projection to `beta^2` is injective, by the 10-node cycle. -/
lemma proj_injective (mu nu : C → C → F) :
    Function.Injective (proj mu nu) := by
  intro w w' h
  have hsub : proj mu nu (w - w') = 0 := by
    rw [map_sub, h, sub_self]
  have hdiag := (mem_K_iff.mp (w - w').2).1
  have hB2 : Blev (w - w').1 2 := by
    intro P x
    by_cases hPx : (x, (2 : Fin 5)) = P
    · rw [← hPx]
      exact (hdiag (x, 2)).2
    · have hcoord := congrFun hsub ⟨(P, x), hPx⟩
      rw [proj_apply] at hcoord
      simpa using hcoord
  have hzero : (w - w').1 = 0 := eq_zero_of_B2 (w - w').2 hB2
  have : w - w' = 0 := Subtype.ext hzero
  exact sub_eq_zero.mp this

/-- Coordinate value of a kernel element realising a basis vector of the
level `beta^2`: `beta P (x,2)` is `1` at the centre `(P₀, x₀)` and `0`
at every other coordinate (the diagonal case `(x,2) = P` is covered by
`beta P P = 0`). -/
lemma beta_single {mu nu : C → C → F} {w : K mu nu} {P0 : C} {x0 : Fin 5}
    (hcoord : (x0, (2 : Fin 5)) ≠ P0)
    (hw : proj mu nu w = Pi.single ⟨(P0, x0), hcoord⟩ 1)
    {P : C} {x : Fin 5} :
    w.1.2 P (x, 2) = if (P, x) = (P0, x0) then 1 else 0 := by
  by_cases hPx : (x, (2 : Fin 5)) = P
  · have hne : (P, x) ≠ (P0, x0) := by
      intro hh
      apply hcoord
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      change P = P0 at h1
      change x = x0 at h2
      calc (x0, (2 : Fin 5)) = (x, 2) := by rw [h2]
        _ = P := hPx
        _ = P0 := h1
    rw [ite_eq_right hne, ← hPx]
    exact ((mem_K_iff.mp w.2).1 (x, 2)).2
  · have hcoord' := congrFun hw ⟨(P, x), hPx⟩
    rw [proj_apply, Pi.single_apply] at hcoord'
    by_cases hh : (P, x) = (P0, x0)
    · rw [ite_eq_left hh]
      rw [ite_eq_left (Subtype.ext hh)] at hcoord'
      exact hcoord'
    · rw [ite_eq_right hh]
      rw [ite_eq_right (fun hsub => hh (congrArg Subtype.val hsub))] at hcoord'
      exact hcoord'

/-- **Core lemma (LAPORAN §4).** For every field `F` and all parameters
`mu, nu`, the restricted kernel has dimension at most 119. -/
theorem finrank_kernel_le_119 (mu nu : C → C → F) :
    Module.finrank F (K mu nu) ≤ 119 := by
  have hle : Module.finrank F (K mu nu) ≤ 120 := by
    have h := LinearMap.finrank_le_finrank_of_injective (f := proj mu nu)
      (proj_injective mu nu)
    rwa [finrank_level] at h
  by_contra hnot
  have heq : Module.finrank F (K mu nu) = 120 := by omega
  -- Equality of dimensions makes the injective projection surjective.
  have hsurj : Function.Surjective (proj mu nu) := by
    have hiff := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := proj mu nu) (by rw [heq, finrank_level])
    exact hiff.mp (proj_injective mu nu)
  have h02 : (0 : Fin 5) + 2 = 2 := by decide
  -- Step 1 (LAPORAN §4): surjectivity forces `mu` diagonal in sector 0.
  have hmu : ∀ x Q, Q ≠ (x, 0) → mu (x, 0) Q = 0 := by
    intro x Q hQ
    obtain ⟨P, hP2, hPQ⟩ : ∃ P : C, P.2 = 1 ∧ P ≠ Q := by
      by_cases h : Q = (0, 1)
      · exact ⟨(1, 1), rfl, by rw [h]; decide⟩
      · exact ⟨(0, 1), rfl, fun hh => h hh.symm⟩
    obtain ⟨x', hx'x, hx'Q⟩ := exists_ne_ne x Q.1
    have hcoord : (x, (2 : Fin 5)) ≠ P := by
      intro h
      have h2 := congrArg Prod.snd h
      rw [hP2] at h2
      exact (by decide : (2 : Fin 5) ≠ 1) h2
    obtain ⟨w, hw⟩ := hsurj (Pi.single ⟨(P, x), hcoord⟩ 1)
    have hbeta : ∀ P' x', w.1.2 P' (x', 2) =
        if (P', x') = (P, x) then 1 else 0 :=
      fun P' x' => beta_single hcoord hw
    obtain ⟨hdiag, hconst⟩ := mem_K_iff.mp w.2
    have hP0 : P ≠ (x, 0) := by
      intro h
      have h2 := congrArg Prod.snd h
      rw [hP2] at h2
      exact (by decide : (1 : Fin 5) ≠ 0) h2
    have hP0' : P ≠ (x', 0) := by
      intro h
      have h2 := congrArg Prod.snd h
      rw [hP2] at h2
      exact (by decide : (1 : Fin 5) ≠ 0) h2
    have hQ0' : Q ≠ (x', 0) :=
      fun h => hx'Q (congrArg Prod.fst h).symm
    have h := (hconst 0 P Q hPQ).1 x x'
    simp only [DU, U] at h
    rw [h02, hbeta P x, hbeta Q x, hbeta P x', hbeta Q x'] at h
    simp [hQ, hP0, hP0', hQ0', Ne.symm hPQ, hx'x] at h
    exact h
  -- Step 2 (LAPORAN §4): the basis vector at `((0,0), 0)` forces
  -- `alpha^0 = 0`, contradicting the cycle.
  have hcoord : ((0 : Fin 5), (2 : Fin 5)) ≠ (0, 0) := by decide
  obtain ⟨w, hw⟩ := hsurj (Pi.single ⟨((0, 0), 0), hcoord⟩ 1)
  have hbeta : ∀ P' x', w.1.2 P' (x', 2) =
      if (P', x') = ((0, 0), 0) then 1 else 0 :=
    fun P' x' => beta_single hcoord hw
  have hbeta1 : w.1.2 (0, 0) (0, 2) = 1 := by
    rw [hbeta (0, 0) 0, ite_eq_left rfl]
  obtain ⟨hdiag, hconst⟩ := mem_K_iff.mp w.2
  have hA0 : Alev w.1 0 := by
    intro P x
    by_cases hP : P = (x, 0)
    · subst hP
      exact (hdiag (x, 0)).1
    · obtain ⟨x0, hx0P, hx0x⟩ := exists_ne_ne P.1 x
      have hP0 : P ≠ (x0, 0) :=
        fun h => hx0P (congrArg Prod.fst h).symm
      have hQ0 : (x, (0 : Fin 5)) ≠ (x0, 0) := by
        intro h
        exact hx0x (congrArg Prod.fst h).symm
      have h := (hconst 0 P (x, 0) hP).1 x x0
      simp only [DU, U] at h
      rw [h02, hmu x P hP, hmu x0 (x, 0) hQ0, hmu x0 P hP0] at h
      simp [hP, hP0, hQ0] at h
      -- `h : beta P (x,2) * mu (x,0) (x,0) + alpha P (x,0) = 0`, and the
      -- `beta` factor vanishes: its only possible nonzero coordinate
      -- `((0,0), 0)` would give `P = (x, 0)`, excluded by `hP`.
      have hbeta0 : w.1.2 P (x, 2) = 0 := by
        rw [hbeta P x, ite_eq_right]
        intro hh
        apply hP
        have h1 := congrArg Prod.fst hh
        have h2 := congrArg Prod.snd hh
        change P = (0, 0) at h1
        change x = 0 at h2
        rw [h1, h2]
      rw [hbeta0] at h
      simpa using h
  have hw0 : w.1 = 0 := eq_zero_of_A0 w.2 hA0
  rw [hw0] at hbeta1
  simp at hbeta1

end Keccak196Core

/-!
# Keccak196 bridge: residual tensor `T3(mu,nu,lambda)` has CP rank at least 46

Bridge stage (28 Dec 2026) on top of the core lemma above
(`Keccak196Core.finrank_kernel_le_119`, kernel `≤ 119`).

## The residual tensor, exactly as in `a_common.py`

Indices: `X75 = Fin 3 × C` (`delta ∈ {0,1,2}`, slice `C ∈ F₅²`),
`Z25 = C`, and `Y95` = sector `s ∈ F₅` times the 19 non-base cells
`(ay,by)`, `by ≠ ay+1`, `(ay,by) ≠ (0,0)`.  A `Y95` index is the basis
vector `phi = e_(ay,by) - e_(0,0)` of the sum-zero space of its sector
(the `phis` basis of `a_common.py`, whose base cell `coords[0]` is
`(s,0,0)`).

For a cell `(ay,by)` in sector `s` and slice `Q`, the cell entries are
read off `build_T` in `a_common.py`:

* `delta=0` (`d_C`): spike `[C=Q, s=y_Q, ay=x_Q+1]`, plus
  `nu_(by-2,s),Q` on the row `C=(by-2,s+2)`;
* `delta=2` (`b_C`): spike `[C=Q, s=y_Q, by=x_Q+2]`, plus
  `mu_(ay-1,s),Q` on the row `C=(ay-1,s+2)`;
* `delta=1` (`e_C`): in `a_common.py` the only `delta=1` entry is the
  constant spike `[C=Q, s=y_Q]`, which the `phi` contraction
  `e_(ay,by) - e_(0,0)` kills, and `lam` is ignored (zero).  Here we
  allow an arbitrary perturbation `lambda C phi Q` on `delta=1` rows
  only — a superset of the `a_common.py` family (`lambda = 0`), so the
  bound below is uniform over a strictly larger family.  The
  restricted Koszul complex never sees `delta=1`.

`T3 x phi Q = cell(x, phi) - cell(x, base cell of the sector)
              + (lambda term if delta=1)`.

## Proof that `CP(T3) ≥ 46` for all `mu, nu, lambda`

Theta pattern (bridge-LAPORAN §5): given a CP decomposition with `r`
terms `a_t ⊗ b_t ⊗ c_t`, choose `p0 t` with `c_t (p0 t) ≠ 0` unless
`c_t = 0`.  On the restricted row space `D` (rows `(P,delta,C)`,
`delta ∈ {0,2}`, `P ≠ C`; `dim D = 1200`), with
`A_t(P) = Σ_C alpha_{P,C} a_t(0,C) + beta_{P,C} a_t(2,C)`, define

  `Theta(w)_{t,p} = c_t(p0 t) A_t(p) - c_t(p) A_t(p0 t)`,  `p ≠ p0 t`,

24 coordinates per term.  `Theta(w) = 0` forces the wedge
`A_t(P) c_t(Q) - A_t(Q) c_t(P) = 0` for every term, hence the
restricted Koszul-Z equations `H_P(Q,phi) = H_Q(P,phi)`, where
`H_P(Q,phi) = Σ_C alpha_{P,C} T3(0,C,phi,Q) + beta_{P,C} T3(2,C,phi,Q)`.
The entry formula gives
`H_P(Q,phi) = [U_{ay-1}(P,Q) + V_{by-2}(P,Q)]
             - [U_{-1}(P,Q) + V_{-2}(P,Q)]`
(LAPORAN malam §1, Lemma 1), so the Koszul equations say exactly that
`U_x(P,Q)-U_x(Q,P)` and `V_x(P,Q)-V_x(Q,P)` are constant in `x`:
`ker Theta ⊆ ker Koszul-Z restricted ⊆ K mu nu`, and the core lemma
gives `dim ker Theta ≤ 119`.  Rank-nullity:
`1200 ≤ 119 + 24 r`, so `r ≥ 46`.

Out of scope / UNVERIFIED here: the elimination of 150 landing in this
family, and any sign/submit/claim.  This file is the bridge
`T3 → CP ≥ 46` only, self-contained with the core lemma above.
-/

namespace Keccak196Bridge

open Keccak196Core

variable {F : Type*} [Field F]

/-- `X75`: `delta ∈ {0,1,2}` times slice `C`. -/
abbrev XIdx : Type := Fin 3 × C

/-- `Y95`: sector `s` times non-base allowed cell `(ay,by)`,
`by ≠ ay+1`; the basis vector `e_(ay,by) - e_(0,0)`. -/
abbrev YIdx : Type :=
  {y : Fin 5 × Fin 5 × Fin 5 // y.2.2 ≠ y.2.1 + 1 ∧ ¬(y.2.1 = 0 ∧ y.2.2 = 0)}

theorem card_XIdx : Fintype.card XIdx = 75 := by decide

theorem card_YIdx : Fintype.card YIdx = 95 := by decide

theorem card_C : Fintype.card C = 25 := by decide

/-- Cell entry of `a_common.py` `build_T`, before the `phi` contraction
`e_(ay,by) - e_(0,0)`.  `delta=1` cell entries are constant in the cell
and are killed by the contraction, hence `0` here; the arbitrary
`lambda` perturbation is added at the `T3` level. -/
def cell (mu nu : C → C → F) (delta : Fin 3) (Cq : C)
    (s ay byv : Fin 5) (Q : C) : F :=
  if delta = 0 then
    (if Cq = Q ∧ s = Q.2 ∧ ay = Q.1 + 1 then 1 else 0) +
      (if Cq = (byv - 2, s + 2) then nu (byv - 2, s) Q else 0)
  else if delta = 2 then
    (if Cq = Q ∧ s = Q.2 ∧ byv = Q.1 + 2 then 1 else 0) +
      (if Cq = (ay - 1, s + 2) then mu (ay - 1, s) Q else 0)
  else 0

/-- The residual tensor `T3(mu,nu,lambda) : X75 × Y95 × Z25 → F`. -/
def T3 (mu nu : C → C → F) (lam : C → YIdx → C → F)
    (x : XIdx) (y : YIdx) (Q : C) : F :=
  cell mu nu x.1 x.2 y.1.1 y.1.2.1 y.1.2.2 Q -
    cell mu nu x.1 x.2 y.1.1 0 0 Q +
    (if x.1 = 1 then lam x.2 y Q else 0)

/-- CP rank at most `r`, as an explicit decomposition. -/
def CPRankLE (mu nu : C → C → F) (lam : C → YIdx → C → F) (r : ℕ) : Prop :=
  ∃ a : Fin r → XIdx → F, ∃ b : Fin r → YIdx → F, ∃ c : Fin r → C → F,
    ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q

/-- Restricted Koszul row index: `(P, C)`, `P ≠ C`, and `delta ∈ {0,2}`
encoded by `Bool` (`false` = `delta 0`/`alpha`, `true` = `delta 2`/`beta`).
There are `25 * 24 * 2 = 1200` rows. -/
abbrev RowIdx : Type := (Σ P : C, {Cq : C // Cq ≠ P}) × Bool

/-- `alpha_{P,C}` of a restricted row vector, extended by `0` on the
diagonal `P = C`. -/
def alphaOf (w : RowIdx → F) (P Cq : C) : F :=
  if h : P ≠ Cq then w (⟨P, ⟨Cq, fun hh => h hh.symm⟩⟩, false) else 0

/-- `beta_{P,C}` of a restricted row vector, extended by `0` on the
diagonal. -/
def betaOf (w : RowIdx → F) (P Cq : C) : F :=
  if h : P ≠ Cq then w (⟨P, ⟨Cq, fun hh => h hh.symm⟩⟩, true) else 0

/-- A restricted row vector as an ambient pair `(alpha, beta)`. -/
def toW (w : RowIdx → F) : W F := (alphaOf w, betaOf w)

lemma alphaOf_add_apply (w w' : RowIdx → F) (P Cq : C) :
    alphaOf (w + w') P Cq = alphaOf w P Cq + alphaOf w' P Cq := by
  unfold alphaOf
  split_ifs <;> simp

lemma betaOf_add_apply (w w' : RowIdx → F) (P Cq : C) :
    betaOf (w + w') P Cq = betaOf w P Cq + betaOf w' P Cq := by
  unfold betaOf
  split_ifs <;> simp

lemma alphaOf_smul_apply (r : F) (w : RowIdx → F) (P Cq : C) :
    alphaOf (r • w) P Cq = r * alphaOf w P Cq := by
  unfold alphaOf
  split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]

lemma betaOf_smul_apply (r : F) (w : RowIdx → F) (P Cq : C) :
    betaOf (r • w) P Cq = r * betaOf w P Cq := by
  unfold betaOf
  split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]

lemma toW_add (w w' : RowIdx → F) : toW (w + w') = toW w + toW w' := by
  apply Prod.ext <;> funext P Cq
  · simp [toW, alphaOf_add_apply]
  · simp [toW, betaOf_add_apply]

lemma toW_smul (r : F) (w : RowIdx → F) : toW (r • w) = r • toW w := by
  apply Prod.ext <;> funext P Cq
  · simp [toW, alphaOf_smul_apply, smul_eq_mul]
  · simp [toW, betaOf_smul_apply, smul_eq_mul]

lemma toW_injective : Function.Injective (toW (F := F)) := by
  intro w w' h
  funext ⟨⟨P, ⟨Cq, hPC⟩⟩, delta⟩
  cases delta
  · have h1 := congrFun (congrArg Prod.fst h) P
    have h2 := congrFun h1 Cq
    simpa [toW, alphaOf, Ne.symm hPC] using h2
  · have h1 := congrFun (congrArg Prod.snd h) P
    have h2 := congrFun h1 Cq
    simpa [toW, betaOf, Ne.symm hPC] using h2

/-- `A_t(P) = Σ_C alpha_{P,C} a_t(0,C) + beta_{P,C} a_t(2,C)`: the
contraction of the restricted rows at `P` with term `t`'s `X`-factor. -/
def Acoef {r : ℕ} (a : Fin r → XIdx → F) (w : RowIdx → F)
    (t : Fin r) (P : C) : F :=
  ∑ Cq, (alphaOf w P Cq * a t (0, Cq) + betaOf w P Cq * a t (2, Cq))

lemma Acoef_add {r : ℕ} (a : Fin r → XIdx → F) (w w' : RowIdx → F)
    (t : Fin r) (P : C) :
    Acoef a (w + w') t P = Acoef a w t P + Acoef a w' t P := by
  unfold Acoef
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Cq _
  rw [alphaOf_add_apply, betaOf_add_apply]
  ring

lemma Acoef_smul {r : ℕ} (a : Fin r → XIdx → F) (s : F) (w : RowIdx → F)
    (t : Fin r) (P : C) :
    Acoef a (s • w) t P = s * Acoef a w t P := by
  unfold Acoef
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Cq _
  rw [alphaOf_smul_apply, betaOf_smul_apply]
  ring

/-- The Theta map: 24 coordinates per term, `p ≠ p0 t`. -/
def theta {r : ℕ} (a : Fin r → XIdx → F) (c : Fin r → C → F)
    (p0 : Fin r → C) :
    (RowIdx → F) →ₗ[F] ((Σ t : Fin r, {p : C // p ≠ p0 t}) → F) where
  toFun w coord :=
    c coord.1 (p0 coord.1) * Acoef a w coord.1 coord.2.1 -
      c coord.1 coord.2.1 * Acoef a w coord.1 (p0 coord.1)
  map_add' w w' := by
    funext ⟨t, ⟨p, hp⟩⟩
    show c t (p0 t) * Acoef a (w + w') t p - c t p * Acoef a (w + w') t (p0 t) =
      (c t (p0 t) * Acoef a w t p - c t p * Acoef a w t (p0 t)) +
        (c t (p0 t) * Acoef a w' t p - c t p * Acoef a w' t (p0 t))
    rw [Acoef_add, Acoef_add]
    ring
  map_smul' s w := by
    funext ⟨t, ⟨p, hp⟩⟩
    show c t (p0 t) * Acoef a (s • w) t p - c t p * Acoef a (s • w) t (p0 t) =
      s * (c t (p0 t) * Acoef a w t p - c t p * Acoef a w t (p0 t))
    rw [Acoef_smul, Acoef_smul]
    ring

/-- `H_P(Q,phi)`: contraction of the restricted rows at `P` with the
`Q`-slice of `T3` at `phi` (LAPORAN malam §1). -/
def H (mu nu : C → C → F) (lam : C → YIdx → C → F) (w : RowIdx → F)
    (P Q : C) (y : YIdx) : F :=
  ∑ Cq, (alphaOf w P Cq * T3 mu nu lam (0, Cq) y Q +
    betaOf w P Cq * T3 mu nu lam (2, Cq) y Q)

lemma fin5_add_one_sub_one (x : Fin 5) : x + 1 - 1 = x := by
  revert x; decide

lemma fin5_add_two_sub_two (x : Fin 5) : x + 2 - 2 = x := by
  revert x; decide

lemma fin5_sub_one_add_one (x : Fin 5) : x - 1 + 1 = x := by
  revert x; decide

lemma fin5_sub_two_add_two (x : Fin 5) : x - 2 + 2 = x := by
  revert x; decide

lemma fin5_ne_of_ne_sub_one {ay byv : Fin 5} (h : ay ≠ byv - 1) :
    byv ≠ ay + 1 := by
  revert ay byv; decide

lemma fin5_ne_of_ne_sub_two {byv ay : Fin 5} (h : byv ≠ ay - 2) :
    ay ≠ byv + 2 := by
  revert byv ay; decide

lemma sum_mul_ite_eq (f : C → F) (b : C) (v : F) :
    (∑ i, f i * (if i = b then v else 0)) = f b * v := by
  simp [mul_ite, Finset.sum_ite_eq']

lemma sum_spike (f : C → F) (Q : C) (cond : Prop) [Decidable cond] :
    (∑ i, f i * (if i = Q ∧ cond then (1 : F) else 0)) =
      if cond then f Q else 0 := by
  by_cases h : cond <;> simp [h, mul_ite, Finset.sum_ite_eq']

/-- The cell-level identity behind Lemma 1: contracting the restricted
rows at `P` with one cell `(ay,by)` of sector `s` gives
`U_{ay-1}(P,Q) + V_{by-2}(P,Q)`. -/
lemma cellSum (mu nu : C → C → F) (w : RowIdx → F) (P Q : C)
    (s ay byv : Fin 5) :
    (∑ Cq, (alphaOf w P Cq * cell mu nu 0 Cq s ay byv Q +
        betaOf w P Cq * cell mu nu 2 Cq s ay byv Q)) =
      U mu (toW w) s P Q (ay - 1) + V nu (toW w) s P Q (byv - 2) := by
  have hsplit :
      (∑ Cq, (alphaOf w P Cq * cell mu nu 0 Cq s ay byv Q +
          betaOf w P Cq * cell mu nu 2 Cq s ay byv Q)) =
        (∑ Cq, alphaOf w P Cq *
            (if Cq = Q ∧ (s = Q.2 ∧ ay = Q.1 + 1) then (1 : F) else 0)) +
        (∑ Cq, alphaOf w P Cq *
            (if Cq = (byv - 2, s + 2) then nu (byv - 2, s) Q else 0)) +
        (∑ Cq, betaOf w P Cq *
            (if Cq = Q ∧ (s = Q.2 ∧ byv = Q.1 + 2) then (1 : F) else 0)) +
        (∑ Cq, betaOf w P Cq *
            (if Cq = (ay - 1, s + 2) then mu (ay - 1, s) Q else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Cq _
    unfold cell
    simp only [show ¬((0 : Fin 3) = 2) by decide,
      show ¬((2 : Fin 3) = 0) by decide, ite_true, ite_false]
    ring
  rw [hsplit, sum_spike, sum_mul_ite_eq, sum_spike, sum_mul_ite_eq]
  have hU : (Q = (ay - 1, s)) ↔ (s = Q.2 ∧ ay = Q.1 + 1) := by
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine ⟨h2.symm, ?_⟩
      calc ay = ay - 1 + 1 := (fin5_sub_one_add_one ay).symm
        _ = Q.1 + 1 := congrArg (· + 1) h1.symm
    · rintro ⟨h2, h1⟩
      apply Prod.ext
      · show Q.1 = ay - 1
        rw [h1, fin5_add_one_sub_one]
      · exact h2.symm
  have hV : (Q = (byv - 2, s)) ↔ (s = Q.2 ∧ byv = Q.1 + 2) := by
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine ⟨h2.symm, ?_⟩
      calc byv = byv - 2 + 2 := (fin5_sub_two_add_two byv).symm
        _ = Q.1 + 2 := congrArg (· + 2) h1.symm
    · rintro ⟨h2, h1⟩
      apply Prod.ext
      · show Q.1 = byv - 2
        rw [h1, fin5_add_two_sub_two]
      · exact h2.symm
  unfold U V toW
  simp only [hU, hV]
  by_cases h1 : s = Q.2 ∧ ay = Q.1 + 1 <;>
    by_cases h2 : s = Q.2 ∧ byv = Q.1 + 2 <;>
    simp [h1, h2] <;> ring

/-- `H_P(Q,phi)` in closed form (LAPORAN malam §1): the `phi`
contraction is the difference of the cell values at `(ay,by)` and at
the base cell `(0,0)`. -/
lemma H_eq (mu nu : C → C → F) (lam : C → YIdx → C → F) (w : RowIdx → F)
    (P Q : C) (y : YIdx) :
    H mu nu lam w P Q y =
      (U mu (toW w) y.1.1 P Q (y.1.2.1 - 1) +
        V nu (toW w) y.1.1 P Q (y.1.2.2 - 2)) -
      (U mu (toW w) y.1.1 P Q (0 - 1) +
        V nu (toW w) y.1.1 P Q (0 - 2)) := by
  have hH : H mu nu lam w P Q y =
      (∑ Cq, (alphaOf w P Cq * cell mu nu 0 Cq y.1.1 y.1.2.1 y.1.2.2 Q +
          betaOf w P Cq * cell mu nu 2 Cq y.1.1 y.1.2.1 y.1.2.2 Q)) -
      (∑ Cq, (alphaOf w P Cq * cell mu nu 0 Cq y.1.1 0 0 Q +
          betaOf w P Cq * cell mu nu 2 Cq y.1.1 0 0 Q)) := by
    unfold H
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro Cq _
    unfold T3
    dsimp only
    simp only [show ¬((0 : Fin 3) = 1) by decide, show ¬((2 : Fin 3) = 1) by decide,
      ite_false, add_zero]
    ring
  rw [hH, cellSum, cellSum]

/-- Under a CP decomposition, `H_P(Q,phi) = Σ_t A_t(P) b_t(phi) c_t(Q)`. -/
lemma H_decomp {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q)
    (w : RowIdx → F) (P Q : C) (y : YIdx) :
    H mu nu lam w P Q y = ∑ t, Acoef a w t P * b t y * c t Q := by
  unfold H
  have h1 : ∀ Cq : C,
      alphaOf w P Cq * T3 mu nu lam (0, Cq) y Q +
          betaOf w P Cq * T3 mu nu lam (2, Cq) y Q =
        ∑ t, (alphaOf w P Cq * (a t (0, Cq) * b t y * c t Q) +
          betaOf w P Cq * (a t (2, Cq) * b t y * c t Q)) := by
    intro Cq
    rw [hT (0, Cq) y Q, hT (2, Cq) y Q, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun Cq _ => h1 Cq), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold Acoef
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro Cq _
  ring

/-- `Theta(w) = 0` forces every term's wedge to vanish. -/
lemma wedge_of_ker {r : ℕ} {a : Fin r → XIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    {w : RowIdx → F} (hw : w ∈ LinearMap.ker (theta a c p0))
    (t : Fin r) (P Q : C) :
    Acoef a w t P * c t Q - Acoef a w t Q * c t P = 0 := by
  rcases hp0 t with hc0 | hcz
  · have hrel : ∀ p : C,
        c t (p0 t) * Acoef a w t p = c t p * Acoef a w t (p0 t) := by
      intro p
      by_cases hp : p = p0 t
      · rw [hp]
      · have hcoord := congrFun (LinearMap.mem_ker.mp hw) ⟨t, ⟨p, hp⟩⟩
        simp only [theta, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hcoord
        exact sub_eq_zero.mp hcoord
    have hmul : c t (p0 t) * (Acoef a w t P * c t Q - Acoef a w t Q * c t P) = 0 := by
      linear_combination c t Q * hrel P - c t P * hrel Q
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hc0
    · exact h
  · rw [hcz P, hcz Q]
    ring

/-- `ker Theta ⊆ ker Koszul-Z restricted`: the Koszul equations
`H_P(Q,phi) = H_Q(P,phi)` hold for every `phi`. -/
lemma koszul_of_ker {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q)
    {w : RowIdx → F} (hw : w ∈ LinearMap.ker (theta a c p0))
    (P Q : C) (y : YIdx) :
    H mu nu lam w P Q y = H mu nu lam w Q P y := by
  rw [H_decomp hT, H_decomp hT, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro t _
  have hwedge := wedge_of_ker hp0 hw t P Q
  linear_combination b t y * hwedge

/-- `ker Theta ⊆ K mu nu`: Koszul equations plus the `H` closed form
give Lemma-1 constancy of the `U`/`V` differences (bridge
residual → `U`/`V`). -/
lemma isKer_of_ker {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q)
    {w : RowIdx → F} (hw : w ∈ LinearMap.ker (theta a c p0)) :
    IsKer mu nu (toW w) := by
  refine ⟨fun P => ⟨?_, ?_⟩, fun s P Q hPQ => ?_⟩
  · simp [toW, alphaOf]
  · simp [toW, betaOf]
  · -- Lemma-1 equation in sector `s`, from the Koszul equations and `H_eq`.
    have heq : ∀ ay byv : Fin 5, byv ≠ ay + 1 →
        (U mu (toW w) s P Q (ay - 1) - U mu (toW w) s Q P (ay - 1)) +
          (V nu (toW w) s P Q (byv - 2) - V nu (toW w) s Q P (byv - 2)) =
        (U mu (toW w) s P Q (0 - 1) - U mu (toW w) s Q P (0 - 1)) +
          (V nu (toW w) s P Q (0 - 2) - V nu (toW w) s Q P (0 - 2)) := by
      intro ay byv hby
      by_cases hbase : ay = 0 ∧ byv = 0
      · rw [hbase.1, hbase.2]
      · have hkos := koszul_of_ker hp0 hT hw P Q ⟨(s, ay, byv), hby, hbase⟩
        rw [H_eq, H_eq] at hkos
        dsimp only at hkos
        linear_combination hkos
    have hfconst : ∀ ay ay' : Fin 5,
        U mu (toW w) s P Q (ay - 1) - U mu (toW w) s Q P (ay - 1) =
          U mu (toW w) s P Q (ay' - 1) - U mu (toW w) s Q P (ay' - 1) := by
      intro ay ay'
      obtain ⟨byv, hby, hby'⟩ := exists_ne_ne (ay + 1) (ay' + 1)
      have h1 := heq ay byv hby
      have h2 := heq ay' byv hby'
      linear_combination h1 - h2
    have hgconst : ∀ byv byv' : Fin 5,
        V nu (toW w) s P Q (byv - 2) - V nu (toW w) s Q P (byv - 2) =
          V nu (toW w) s P Q (byv' - 2) - V nu (toW w) s Q P (byv' - 2) := by
      intro byv byv'
      obtain ⟨ay, hay, hay'⟩ := exists_ne_ne (byv - 1) (byv' - 1)
      have h1 := heq ay byv (fin5_ne_of_ne_sub_one hay)
      have h2 := heq ay byv' (fin5_ne_of_ne_sub_one hay')
      linear_combination h1 - h2
    refine ⟨fun x x' => ?_, fun x x' => ?_⟩
    · have h := hfconst (x + 1) (x' + 1)
      rw [fin5_add_one_sub_one, fin5_add_one_sub_one] at h
      exact h
    · have h := hgconst (x + 2) (x' + 2)
      rw [fin5_add_two_sub_two, fin5_add_two_sub_two] at h
      exact h

/-- The inclusion `ker Theta → K mu nu`, injective via `toW`. -/
def kerToK {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q) :
    (LinearMap.ker (theta a c p0)) →ₗ[F] K mu nu where
  toFun w := ⟨toW w.1, isKer_of_ker hp0 hT w.2⟩
  map_add' w w' := by
    apply Subtype.ext
    show toW (w.1 + w'.1) = toW w.1 + toW w'.1
    exact toW_add w.1 w'.1
  map_smul' s w := by
    apply Subtype.ext
    show toW (s • w.1) = s • toW w.1
    exact toW_smul s w.1

lemma kerToK_injective {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q) :
    Function.Injective (kerToK hp0 hT) := by
  intro w w' h
  apply Subtype.ext
  apply toW_injective
  have h2 := congrArg Subtype.val h
  exact h2

/-- **Bridge theorem.** For every field `F` and all parameters
`mu, nu, lambda`, the residual tensor `T3(mu,nu,lambda)` has CP rank
at least 46: any decomposition with `r` terms has `46 ≤ r`. -/
theorem cp_ge_46 (mu nu : C → C → F) (lam : C → YIdx → C → F)
    {r : ℕ} (h : CPRankLE mu nu lam r) : 46 ≤ r := by
  obtain ⟨a, b, c, hT⟩ := h
  have hchoice : ∀ t : Fin r, ∃ p : C, c t p ≠ 0 ∨ ∀ P, c t P = 0 := by
    intro t
    by_cases hex : ∃ p, c t p ≠ 0
    · obtain ⟨p, hp⟩ := hex
      exact ⟨p, Or.inl hp⟩
    · push Not at hex
      exact ⟨(0, 0), Or.inr hex⟩
  choose p0 hp0 using hchoice
  have hker : Module.finrank F (LinearMap.ker (theta a c p0)) ≤ 119 :=
    le_trans
      (LinearMap.finrank_le_finrank_of_injective (f := kerToK hp0 hT)
        (kerToK_injective hp0 hT))
      (finrank_kernel_le_119 mu nu)
  have hdom : Module.finrank F (RowIdx → F) = 1200 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_sigma, Fintype.card_bool]
    have hcard : ∀ P : C, Fintype.card {Cq : C // Cq ≠ P} = 24 := by
      intro P
      have hall : ∀ q : C, Fintype.card {p : C // p ≠ q} = 24 := by decide
      exact hall P
    simp [hcard, Finset.sum_const, Finset.card_univ]
  have hcod : Module.finrank F ((Σ t : Fin r, {p : C // p ≠ p0 t}) → F) =
      24 * r := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    have hcard : ∀ t : Fin r, Fintype.card {p : C // p ≠ p0 t} = 24 := by
      intro t
      have hall : ∀ q : C, Fintype.card {p : C // p ≠ q} = 24 := by decide
      exact hall (p0 t)
    simp [hcard, Finset.sum_const, Finset.card_univ, mul_comm]
  have hrange : Module.finrank F (LinearMap.range (theta a c p0)) ≤ 24 * r :=
    le_trans (Submodule.finrank_le (LinearMap.range (theta a c p0))) (le_of_eq hcod)
  have hnull := LinearMap.finrank_range_add_finrank_ker (theta a c p0)
  omega

end Keccak196Bridge


/-!
# Keccak196 elimination: `tCore` (125×125×100) eliminates 150 to `T3(mu,nu,lambda)`

Stage 3 (28 Dec 2026).  `tCore` is the restriction of the paired
chi-lambda wiring tensor `Wpair` to the 100 depth-offset pairs
`d12Of x0 y0 b1 b2` (lemma `tCore_eq_Wpair`).  Elimination is by a
narrow pivot substitution lemma, applied in batches per mode:

* X50: rows `delta = bx - ax ∈ {3,4}`, pivot slices `p1p2`/`p2p1`;
* Y25: second-difference functionals `Phi` isolating the diagonal
  `p1p1` entries;
* Z25: slices `p2p2`;
* then Y is contracted to the sum-zero `phi` basis (95), and
* Z50: slices `p1p2`/`p2p1`, now rank-one via `ay`/`by` difference.

The residual lands exactly in the bridge family
`Keccak196Bridge.T3 mu nu lam` (75×95×25), so `cp_ge_46` gives
`CP(tCore) ≥ 150 + 46 = 196` over every field.
-/

namespace Keccak196Elim

open Keccak196Core Keccak196Bridge

variable {F : Type*} [Field F]

/-- CP rank at most `s`, explicit decomposition (any index types). -/
def CPle {X Y Z : Type*} (T : X → Y → Z → F) (s : ℕ) : Prop :=
  ∃ a : Fin s → X → F, ∃ b : Fin s → Y → F, ∃ c : Fin s → Z → F,
    ∀ x y z, T x y z = ∑ t, a t x * b t y * c t z

lemma CPle.congr {X Y Z : Type*} {T T' : X → Y → Z → F} {s : ℕ}
    (h : ∀ x y z, T x y z = T' x y z) (hT : CPle T s) : CPle T' s := by
  obtain ⟨a, b, c, hT⟩ := hT
  exact ⟨a, b, c, fun x y z => by rw [← h x y z]; exact hT x y z⟩

lemma CPle.restrict {X Y Z X' Y' Z' : Type*} {T : X → Y → Z → F} {s : ℕ}
    (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z) (hT : CPle T s) :
    CPle (fun x y z => T (fx x) (fy y) (fz z)) s := by
  obtain ⟨a, b, c, hT⟩ := hT
  exact ⟨fun t x => a t (fx x), fun t y => b t (fy y),
    fun t z => c t (fz z), fun x y z => hT (fx x) (fy y) (fz z)⟩

/-- Permute modes `(x,y,z) ↦ (z,x,y)`; CP rank is unchanged. -/
lemma CPle.perm_zxy {X Y Z : Type*} {T : X → Y → Z → F} {s : ℕ}
    (hT : CPle T s) : CPle (fun z x y => T x y z) s := by
  obtain ⟨a, b, c, hT⟩ := hT
  refine ⟨c, a, b, fun z x y => ?_⟩
  show T x y z = ∑ t, c t z * a t x * b t y
  rw [hT x y z]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- **Narrow pivot substitution, third mode.**  If the slice at `z0`
has a nonzero entry, subtracting a multiple `ψ(z)` of that slice
(`ψ z0 = 1`, `ψ` depending on the decomposition) drops the CP rank
by one.  No rank-one hypothesis is needed for the drop itself; the
rank-one form of the slice is what describes the perturbation. -/
lemma cp_elim_z {X Y Z : Type*} {T : X → Y → Z → F} {s : ℕ}
    (hT : CPle T s) {x0 : X} {y0 : Y} {z0 : Z}
    (hp : T x0 y0 z0 ≠ 0) :
    ∃ ψ : Z → F, ψ z0 = 1 ∧ 1 ≤ s ∧
      CPle (fun x y z => T x y z - ψ z * T x y z0) (s - 1) := by
  obtain ⟨a, b, c, hT⟩ := hT
  have hex : ∃ t, c t z0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hp
    rw [hT x0 y0 z0]
    apply Finset.sum_eq_zero
    intro t _
    rw [hcon t, mul_zero]
  obtain ⟨t0, ht0⟩ := hex
  have hs : 1 ≤ s := by
    rcases s with _ | n
    · exact Fin.elim0 t0
    · omega
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  refine ⟨fun z => c t0 z / c t0 z0, div_self ht0, hs, ?_⟩
  refine ⟨fun t => a (Fin.succAbove t0 t), fun t => b (Fin.succAbove t0 t),
    fun t z => c (Fin.succAbove t0 t) z -
      c (Fin.succAbove t0 t) z0 * (c t0 z / c t0 z0), fun x y z => ?_⟩
  have hψ : c t0 z0 * (c t0 z / c t0 z0) = c t0 z := by field_simp
  have hsum : ∀ f : Fin (n + 1) → F,
      (∑ t : Fin n, f (Fin.succAbove t0 t)) = (∑ t, f t) - f t0 := by
    intro f
    rw [Fin.sum_univ_succAbove f t0]
    abel
  show T x y z - (c t0 z / c t0 z0) * T x y z0 =
    ∑ t : Fin n, a (Fin.succAbove t0 t) x * b (Fin.succAbove t0 t) y *
      (c (Fin.succAbove t0 t) z -
        c (Fin.succAbove t0 t) z0 * (c t0 z / c t0 z0))
  rw [hsum (fun t => a t x * b t y *
    (c t z - c t z0 * (c t0 z / c t0 z0)))]
  have hterm : ∀ t : Fin (n + 1),
      a t x * b t y * (c t z - c t z0 * (c t0 z / c t0 z0)) =
        a t x * b t y * c t z -
          (c t0 z / c t0 z0) * (a t x * b t y * c t z0) := by
    intro t; ring
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← hT x y z, ← hT x y z0]
  have ht0term : a t0 x * b t0 y *
      (c t0 z - c t0 z0 * (c t0 z / c t0 z0)) = 0 := by
    rw [hψ, sub_self, mul_zero]
  rw [ht0term, sub_zero]

/-- **Batch pivot substitution, third mode.**  Eliminate all slices
`i ∈ I` at once (induction on `I`): if each slice has a nonzero
pivot entry and the other slices vanish at that pivot, the result
is `T` minus a combination of the original slices with arbitrary
coefficients `η i z`, at CP rank `s' ` with `s' + |I| ≤ s`. -/
lemma cp_batch_z {X Y Z : Type*} [DecidableEq Z] {T : X → Y → Z → F}
    {s : ℕ} (hT : CPle T s) {I : Finset Z} {px : Z → X} {py : Z → Y}
    (hpiv : ∀ i ∈ I, T (px i) (py i) i ≠ 0)
    (horth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → T (px j) (py j) i = 0) :
    ∃ η : Z → Z → F, ∃ s', s' + I.card ≤ s ∧
      CPle (fun x y z => T x y z - ∑ i ∈ I, η i z * T x y i) s' := by
  induction I using Finset.induction generalizing s T with
  | empty =>
      exact ⟨fun _ _ => 0, s, by simp, by simpa using hT⟩
  | insert j I hjI ih =>
      have hpivI : ∀ i ∈ I, T (px i) (py i) i ≠ 0 :=
        fun i hi => hpiv i (Finset.mem_insert_of_mem hi)
      have horthI : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → T (px k) (py k) i = 0 :=
        fun i hi k hk hik =>
          horth i (Finset.mem_insert_of_mem hi) k
            (Finset.mem_insert_of_mem hk) hik
      obtain ⟨η, s', hs', hT'⟩ := ih hT hpivI horthI
      -- Pivot entry of the current tensor at slice `j` is untouched.
      have hpj : (fun x y z => T x y z - ∑ i ∈ I, η i z * T x y i)
          (px j) (py j) j ≠ 0 := by
        show T (px j) (py j) j - ∑ i ∈ I, η i j * T (px j) (py j) i ≠ 0
        rw [Finset.sum_eq_zero (fun i hi => by
          rw [horth i (Finset.mem_insert_of_mem hi) j
            (Finset.mem_insert_self j I) (fun h => hjI (h ▸ hi)), mul_zero]),
          sub_zero]
        exact hpiv j (Finset.mem_insert_self j I)
      obtain ⟨ψ, -, hs'1, hT''⟩ := cp_elim_z hT' hpj
      refine ⟨fun i z => if i = j then ψ z else η i z - ψ z * η i j,
        s' - 1, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hjI]
        omega
      · apply CPle.congr _ hT''
        intro x y z
        show (T x y z - ∑ i ∈ I, η i z * T x y i) -
            ψ z * (T x y j - ∑ i ∈ I, η i j * T x y i) =
          T x y z - ∑ i ∈ insert j I,
            (if i = j then ψ z else η i z - ψ z * η i j) * T x y i
        rw [Finset.sum_insert hjI, ite_eq_left rfl]
        have hsplit : (∑ i ∈ I, (η i z - ψ z * η i j) * T x y i) =
            (∑ i ∈ I, η i z * T x y i) -
              ψ z * ∑ i ∈ I, η i j * T x y i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have hsumI : (∑ i ∈ I, (if i = j then ψ z
              else η i z - ψ z * η i j) * T x y i) =
            ∑ i ∈ I, (η i z - ψ z * η i j) * T x y i :=
          Finset.sum_congr rfl (fun i hi => by
            have hij : i ≠ j := fun h => hjI (h ▸ hi)
            rw [ite_eq_right hij])
        rw [hsumI]
        linear_combination hsplit

/-- **Narrow pivot substitution, functional on the second mode.**
If `∑ y, ψ y * T x0 y z0 ≠ 0`, subtracting `φ(y)` times the
contracted slice `∑ y', ψ y' * T x y' z` drops CP rank by one. -/
lemma cp_elim_fun {X Y Z : Type*} [Fintype Y] {T : X → Y → Z → F}
    {s : ℕ} (hT : CPle T s) {ψ : Y → F} {x0 : X} {z0 : Z}
    (hp : (∑ y, ψ y * T x0 y z0) ≠ 0) :
    ∃ φ : Y → F, 1 ≤ s ∧
      CPle (fun x y z => T x y z - φ y * (∑ y', ψ y' * T x y' z))
        (s - 1) := by
  obtain ⟨a, b, c, hT⟩ := hT
  set β : Fin s → F := fun t => ∑ y, ψ y * b t y with hβ
  have hslice : ∀ x z, (∑ y, ψ y * T x y z) =
      ∑ t, a t x * β t * c t z := by
    intro x z
    rw [Finset.sum_congr rfl (fun y _ => by rw [hT x y z, Finset.mul_sum]),
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hex : ∃ t, β t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hp
    rw [hslice x0 z0]
    apply Finset.sum_eq_zero
    intro t _
    rw [hcon t, mul_zero, zero_mul]
  obtain ⟨t0, ht0⟩ := hex
  have hs : 1 ≤ s := by
    rcases s with _ | n
    · exact Fin.elim0 t0
    · omega
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  refine ⟨fun y => b t0 y / β t0, hs, ?_⟩
  refine ⟨fun t => a (Fin.succAbove t0 t),
    fun t y => b (Fin.succAbove t0 t) y -
      β (Fin.succAbove t0 t) * (b t0 y / β t0),
    fun t => c (Fin.succAbove t0 t), fun x y z => ?_⟩
  have hsum : ∀ f : Fin (n + 1) → F,
      (∑ t : Fin n, f (Fin.succAbove t0 t)) = (∑ t, f t) - f t0 := by
    intro f
    rw [Fin.sum_univ_succAbove f t0]
    abel
  show T x y z - (b t0 y / β t0) * (∑ y', ψ y' * T x y' z) =
    ∑ t : Fin n, a (Fin.succAbove t0 t) x *
      (b (Fin.succAbove t0 t) y -
        β (Fin.succAbove t0 t) * (b t0 y / β t0)) *
      c (Fin.succAbove t0 t) z
  rw [hsum (fun t => a t x * (b t y - β t * (b t0 y / β t0)) * c t z)]
  have hterm : ∀ t : Fin (n + 1),
      a t x * (b t y - β t * (b t0 y / β t0)) * c t z =
        a t x * b t y * c t z -
          (b t0 y / β t0) * (a t x * β t * c t z) := by
    intro t; ring
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← hT x y z, ← hslice x z]
  have ht0term : a t0 x * (b t0 y - β t0 * (b t0 y / β t0)) * c t0 z = 0 := by
    have : β t0 * (b t0 y / β t0) = b t0 y := by field_simp
    rw [this, sub_self, mul_zero, zero_mul]
  rw [ht0term, sub_zero]

/-- **Batch functional substitution.**  Eliminate functionals
`ψ k`, `k ∈ I`, whose contracted slices are the rank-one tensors
`U k x * V k z` with orthogonal pivots.  The perturbation is a
combination of those rank-one slices with arbitrary coefficients
`θ k y`. -/
lemma cp_batch_fun {X Y Z ι : Type*} [Fintype Y] [DecidableEq ι]
    {T : X → Y → Z → F} {s : ℕ} (hT : CPle T s) {I : Finset ι}
    {ψ : ι → Y → F} {U : ι → X → F} {V : ι → Z → F}
    {px : ι → X} {pz : ι → Z}
    (hslice : ∀ k ∈ I, ∀ x z, (∑ y, ψ k y * T x y z) = U k x * V k z)
    (hpiv : ∀ k ∈ I, U k (px k) * V k (pz k) ≠ 0)
    (horth : ∀ k ∈ I, ∀ j ∈ I, k ≠ j → U k (px j) * V k (pz j) = 0) :
    ∃ θ : ι → Y → F, ∃ s', s' + I.card ≤ s ∧
      CPle (fun x y z => T x y z - ∑ k ∈ I, θ k y * (U k x * V k z)) s' := by
  induction I using Finset.induction generalizing s T with
  | empty =>
      exact ⟨fun _ _ => 0, s, by simp, by simpa using hT⟩
  | insert j I hjI ih =>
      have hsliceI : ∀ k ∈ I, ∀ x z,
          (∑ y, ψ k y * T x y z) = U k x * V k z :=
        fun k hk => hslice k (Finset.mem_insert_of_mem hk)
      have hpivI : ∀ k ∈ I, U k (px k) * V k (pz k) ≠ 0 :=
        fun k hk => hpiv k (Finset.mem_insert_of_mem hk)
      have horthI : ∀ k ∈ I, ∀ m ∈ I, k ≠ m →
          U k (px m) * V k (pz m) = 0 :=
        fun k hk m hm hkm =>
          horth k (Finset.mem_insert_of_mem hk) m
            (Finset.mem_insert_of_mem hm) hkm
      obtain ⟨θ, s', hs', hT'⟩ := ih hT hsliceI hpivI horthI
      -- Contracted slice of the current tensor under `ψ j`.
      have hslice' : ∀ x z,
          (∑ y, ψ j y *
            (T x y z - ∑ k ∈ I, θ k y * (U k x * V k z))) =
            U j x * V j z -
              ∑ k ∈ I, (∑ y, ψ j y * θ k y) * (U k x * V k z) := by
        intro x z
        rw [Finset.sum_congr rfl (fun y _ => by
          rw [mul_sub, Finset.mul_sum]),
          Finset.sum_sub_distrib,
          hslice j (Finset.mem_insert_self j I) x z,
          Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        ring
      have hpj : (∑ y, ψ j y *
          (T (px j) y (pz j) -
            ∑ k ∈ I, θ k y * (U k (px j) * V k (pz j)))) ≠ 0 := by
        rw [hslice' (px j) (pz j),
          Finset.sum_eq_zero (fun k hk => by
            rw [horth k (Finset.mem_insert_of_mem hk) j
              (Finset.mem_insert_self j I)
              (fun h => hjI (h ▸ hk)), mul_zero]),
          sub_zero]
        exact hpiv j (Finset.mem_insert_self j I)
      obtain ⟨φ, hs'1, hT''⟩ := cp_elim_fun hT' hpj
      refine ⟨fun k y => if k = j then φ y
          else θ k y - φ y * (∑ y', ψ j y' * θ k y'),
        s' - 1, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hjI]
        omega
      · apply CPle.congr _ hT''
        intro x y z
        show (T x y z - ∑ k ∈ I, θ k y * (U k x * V k z)) -
            φ y * (∑ y', ψ j y' *
              (T x y' z - ∑ k ∈ I, θ k y' * (U k x * V k z))) =
          T x y z - ∑ k ∈ insert j I,
            (if k = j then φ y
             else θ k y - φ y * (∑ y', ψ j y' * θ k y')) *
              (U k x * V k z)
        rw [hslice' x z, Finset.sum_insert hjI, ite_eq_left rfl]
        have hsplit : (∑ k ∈ I,
              (θ k y - φ y * (∑ y', ψ j y' * θ k y')) *
                (U k x * V k z)) =
            (∑ k ∈ I, θ k y * (U k x * V k z)) -
              φ y * ∑ k ∈ I, (∑ y', ψ j y' * θ k y') *
                (U k x * V k z) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          ring
        have hsumI : (∑ k ∈ I, (if k = j then φ y
              else θ k y - φ y * (∑ y', ψ j y' * θ k y')) *
                (U k x * V k z)) =
            ∑ k ∈ I, (θ k y - φ y * (∑ y', ψ j y' * θ k y')) *
              (U k x * V k z) :=
          Finset.sum_congr rfl (fun k hk => by
            have hkj : k ≠ j := fun h => hjI (h ▸ hk)
            rw [ite_eq_right hkj])
        rw [hsumI]
        linear_combination hsplit


/-- `X` mode of `tCore`: `(x, ax, bx)`, 125 values. -/
abbrev X125 : Type := Fin 5 × Fin 5 × Fin 5

/-- `Y` mode of `tCore`: `(y, ay, by)`, 125 values. -/
abbrev Y125 : Type := Fin 5 × Fin 5 × Fin 5

/-- `Z` mode of `tCore`: slice `C = (x0, y0)` and pattern `(b1, b2)`
(`false/false = p1p1`, `false/true = p1p2`, `true/false = p2p1`,
`true/true = p2p2`), 100 values. -/
abbrev Z100 : Type := C × Bool × Bool

/-- First-lane factor of `tCore`: `ax` relative to `u = x0 + 1 + 3*y0`,
with the `ay = x0 + 1` spike in the `ax = u` case. -/
def Acond (b : Bool) (ax ay u xz : Fin 5) : F :=
  if b then (if ax = u + 1 then 1 else 0)
  else (if ax = u - 1 then 1 else 0) +
    (if ax = u ∧ ay = xz + 1 then 1 else 0)

/-- Second-lane factor of `tCore`: `bx` relative to `u`, with the
`by = x0 + 2` spike in the `bx = u + 1` case. -/
def Bcond (b : Bool) (bx byv u xz : Fin 5) : F :=
  if b then (if bx = u + 2 then 1 else 0)
  else (if bx = u then 1 else 0) +
    (if bx = u + 1 ∧ byv = xz + 2 then 1 else 0)

/-- The core tensor `125 × 125 × 100`: restriction of `Wpair` to the
depth-offset pairs `d12Of` (see `tCore_eq_Wpair`).  Support table
(frontier196 §2): nonzero only for `x = x0`, `y = y0`, with
`(alpha, beta) = (ax - u, bx - u)` in
`p1p1: (-1,0),(-1,1),(0,0),(0,1)`, `p1p2: (-1,2),(0,2)`,
`p2p1: (1,0),(1,1)`, `p2p2: (1,2)`, spikes `ay = x+1` / `by = x+2`
on the `alpha = 0` / `beta = 1` entries. -/
def tCore (X : X125) (Y : Y125) (Z : Z100) : F :=
  (if X.1 = Z.1.1 ∧ Y.1 = Z.1.2 then 1 else 0) *
    Acond Z.2.1 X.2.1 Y.2.1 (Z.1.1 + 1 + 3 * Z.1.2) Z.1.1 *
    Bcond Z.2.2 X.2.2 Y.2.2 (Z.1.1 + 1 + 3 * Z.1.2) Z.1.1

lemma cond_lamBool1 (x ax y ay : Fin 5) (b : Bool) :
    cond (lamBool (x + 1) ax y ay
      (if b then rhoOff ((x + 1) + 3 * y) (x + 1) + 1
       else rhoOff ((x + 1) + 3 * y) (x + 1))) (1 : F) 0 =
      Acond b ax ay (x + 1 + 3 * y) x := by
  have hr : ∀ r : Fin 64, r + 1 ≠ r := by decide
  have hne := fin5_triple_ne (x + 1 + 3 * y)
  cases b <;> unfold lamBool Acond <;> dsimp only
  · by_cases h1 : ax = x + 1 + 3 * y - 1 <;>
    by_cases h2 : ax = x + 1 + 3 * y <;>
    by_cases h3 : ay = x + 1 <;>
      simp [h1, h2, h3, hne.1, hne.2.1]
  · by_cases h1 : ax = x + 1 + 3 * y + 1 <;>
      simp [h1, hr]

lemma cond_lamBool2 (x bx y byv : Fin 5) (b : Bool) :
    cond (lamBool (x + 2) bx y byv
      (if b then rhoOff ((x + 2) + 3 * y) (x + 2) + 1
       else rhoOff ((x + 2) + 3 * y) (x + 2))) (1 : F) 0 =
      Bcond b bx byv (x + 1 + 3 * y) x := by
  have hr : ∀ r : Fin 64, r + 1 ≠ r := by decide
  have h5 : ∀ a b : Fin 5, a + 2 + 3 * b = (a + 1 + 3 * b) + 1 := by
    intro a b; revert a b; decide
  have h5' : ∀ a b : Fin 5, a + 2 + 3 * b - 1 = a + 1 + 3 * b := by
    intro a b; revert a b; decide
  have h5'' : ∀ a b : Fin 5, a + 2 + 3 * b + 1 = (a + 1 + 3 * b) + 2 := by
    intro a b; revert a b; decide
  cases b <;> unfold lamBool Bcond <;> dsimp only
  · by_cases h1 : bx = x + 1 + 3 * y <;>
    by_cases h2 : bx = x + 1 + 3 * y + 1 <;>
    by_cases h3 : byv = x + 2 <;>
      simp [h1, h2, h3, h5]
  · by_cases h1 : bx = x + 1 + 3 * y + 2 <;>
      simp [h1, hr, h5'']

/-- `tCore` is exactly the `Wpair` restriction to depth offsets
`d12Of x0 y0 b1 b2` (realised at `z = 0`, `az = -d1`, `bz = -d2`). -/
lemma tCore_eq_Wpair (X : X125) (Y : Y125) (Z : Z100) :
    tCore X Y Z = Wpair F X Y
      (0, -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).1,
        -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).2) := by
  obtain ⟨x, ax, bx⟩ := X
  obtain ⟨y, ay, byv⟩ := Y
  obtain ⟨⟨x0, y0⟩, b1, b2⟩ := Z
  rw [Wpair_eq]
  simp only [zero_sub, neg_neg]
  by_cases h : x = x0 ∧ y = y0
  · obtain ⟨rfl, rfl⟩ := h
    show tCore (x, ax, bx) (y, ay, byv) ((x, y), b1, b2) =
      cond (wBool x ax bx y ay byv (d12Of x y b1 b2).1
        (d12Of x y b1 b2).2) 1 0
    unfold tCore wBool d12Of
    dsimp only
    rw [cond_and_mul, cond_lamBool1, cond_lamBool2]
    simp
  · have ht : tCore (F := F) (x, ax, bx) (y, ay, byv) ((x0, y0), b1, b2) = 0 := by
      unfold tCore
      dsimp only
      rw [ite_eq_right h, zero_mul, zero_mul]
    rw [ht]
    have hw : wBool x ax bx y ay byv (d12Of x0 y0 b1 b2).1
        (d12Of x0 y0 b1 b2).2 = false := by
      by_contra hcon
      rw [Bool.not_eq_false] at hcon
      unfold wBool at hcon
      rw [Bool.and_eq_true] at hcon
      obtain ⟨b1', hd1, -⟩ := lamBool_forces hcon.1
      obtain ⟨b2', hd2, -⟩ := lamBool_forces hcon.2
      have hpair : d12Of x0 y0 b1 b2 = d12Of x y b1' b2' :=
        Prod.ext hd1 hd2
      obtain ⟨hx, hy, -, -⟩ := d12Of_inj x0 y0 x y b1 b2 b1' b2' hpair
      exact h ⟨hx.symm, hy.symm⟩
    rw [hw]
    rfl

/-- Residual `X` rows: `(delta, C)` with `delta ∈ {0,1,2}`, as rows
of `tCore`.  `d_C = (x, u, u)`, `e_C = (x, u-1, u)`,
`b_C = (x, u-1, u+1)` for `u = x + 1 + 3*y`, `C = (x, y)`. -/
def rowOf (delta : Fin 3) (Cq : C) : X125 :=
  (Cq.1,
    if delta = 0 then Cq.1 + 1 + 3 * Cq.2 else Cq.1 + 3 * Cq.2,
    if delta = 0 then Cq.1 + 1 + 3 * Cq.2
    else if delta = 1 then Cq.1 + 1 + 3 * Cq.2
    else Cq.1 + 2 + 3 * Cq.2)

/-- Diagonal row for slice `k`: `(x, u, u+1)`, the unique row where
the `Phi_k` functional is nonzero. -/
def diagRow (k : C) : X125 :=
  (k.1, k.1 + 1 + 3 * k.2, k.1 + 2 + 3 * k.2)

/-- Second-difference functional `Phi_k` on the `Y` mode, isolating
the diagonal `p1p1` entry of slice `k`. -/
def Phi (k : C) (Y : Y125) : F :=
  (if Y = (k.2, k.1 + 1, k.1 + 2) then 1 else 0) -
    (if Y = (k.2, k.1 + 1, k.1) then 1 else 0) -
    (if Y = (k.2, k.1, k.1 + 2) then 1 else 0) +
    (if Y = (k.2, k.1, k.1) then 1 else 0)

/-- `Phi_k` applied to a function of `Y`, in closed form. -/
def PhiSlice (f : Y125 → F) (k : C) : F :=
  f (k.2, k.1 + 1, k.1 + 2) - f (k.2, k.1 + 1, k.1) -
    f (k.2, k.1, k.1 + 2) + f (k.2, k.1, k.1)

lemma sum_Phi_mul (f : Y125 → F) (k : C) :
    (∑ Y, Phi k Y * f Y) = PhiSlice f k := by
  unfold Phi PhiSlice
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have h1 : ∀ p : Y125, (∑ Y, (if Y = p then (1 : F) else 0) * f Y) =
      f p := by
    intro p
    calc (∑ Y, (if Y = p then (1 : F) else 0) * f Y) =
          ∑ Y, (if Y = p then f Y else 0) :=
        Finset.sum_congr rfl (fun Y _ => by
          by_cases hY : Y = p <;> simp [hY])
      _ = f p := by simp [Finset.sum_ite_eq']
  rw [h1, h1, h1, h1]

/-- `X`-factor of the rank-one `Phi_k` slice: indicator of `diagRow k`. -/
def Udiag (k : C) (x : X125) : F :=
  if x = diagRow k then 1 else 0

/-- `Z`-factor of the rank-one `Phi_k` slice: indicator of `p1p1` slice `k`. -/
def Vp1p1 (k : C) (z : Z100) : F :=
  if z = (k, false, false) then 1 else 0

lemma Acond_ne_zero {b : Bool} {ax ay u xz : Fin 5}
    (h : Acond (F := F) b ax ay u xz ≠ 0) :
    (b = true ∧ ax = u + 1) ∨
      (b = false ∧ (ax = u - 1 ∨ (ax = u ∧ ay = xz + 1))) := by
  cases b <;> unfold Acond at h <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · right
    refine ⟨rfl, ?_⟩
    by_cases h1 : ax = u - 1
    · exact Or.inl h1
    · right
      by_cases h2 : ax = u ∧ ay = xz + 1
      · exact h2
      · exfalso
        apply h
        rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · left
    refine ⟨rfl, ?_⟩
    by_contra h1
    exact h (ite_eq_right h1)

lemma Bcond_ne_zero {b : Bool} {bx byv u xz : Fin 5}
    (h : Bcond (F := F) b bx byv u xz ≠ 0) :
    (b = true ∧ bx = u + 2) ∨
      (b = false ∧ (bx = u ∨ (bx = u + 1 ∧ byv = xz + 2))) := by
  cases b <;> unfold Bcond at h <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · right
    refine ⟨rfl, ?_⟩
    by_cases h1 : bx = u
    · exact Or.inl h1
    · right
      by_cases h2 : bx = u + 1 ∧ byv = xz + 2
      · exact h2
      · exfalso
        apply h
        rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · left
    refine ⟨rfl, ?_⟩
    by_contra h1
    exact h (ite_eq_right h1)

/-- Rows eliminated in the X phase: `delta = bx - ax ∈ {3, 4}`. -/
def IX : Finset X125 :=
  Finset.univ.filter (fun X => X.2.2 - X.2.1 = 3 ∨ X.2.2 - X.2.1 = 4)

lemma card_IX : IX.card = 50 := by
  unfold IX
  decide

lemma mem_IX {X : X125} :
    X ∈ IX ↔ X.2.2 - X.2.1 = 3 ∨ X.2.2 - X.2.1 = 4 := by
  unfold IX
  simp

/-- An X-phase row vanishes on `p1p1`/`p2p2` slices. -/
lemma tCore_eq_zero_of_mem_IX {i : X125} (hi : i ∈ IX) {Y : Y125}
    {z : Z100} (hz : z.2.1 = z.2.2) : tCore (F := F) i Y z = 0 := by
  by_contra h
  unfold tCore at h
  simp only [mul_eq_zero, not_or] at h
  obtain ⟨⟨-, hA⟩, hB⟩ := h
  have hδ := mem_IX.mp hi
  rcases Acond_ne_zero hA with ⟨hb1, hax⟩ | ⟨hb1, hax⟩ <;>
  rcases Bcond_ne_zero hB with ⟨hb2, hbx⟩ | ⟨hb2, hbx⟩
  · -- pattern true/true: bx - ax = 1
    have : ∀ a b u : Fin 5, b - a = 3 ∨ b - a = 4 →
        a = u + 1 → b = u + 2 → False := by
      intro a b u; revert a b u; decide
    exact this i.2.1 i.2.2 _ hδ hax hbx
  · rw [hb1, hb2] at hz
    exact Bool.noConfusion hz
  · rw [hb1, hb2] at hz
    exact Bool.noConfusion hz
  · have : ∀ a b u : Fin 5, b - a = 3 ∨ b - a = 4 →
        (a = u - 1 ∨ a = u) → (b = u ∨ b = u + 1) → False := by
      intro a b u; revert a b u; decide
    exact this i.2.1 i.2.2 _ hδ
      (hax.elim Or.inl (fun h => Or.inr h.1))
      (hbx.elim Or.inl (fun h => Or.inr h.1))


/-- The `Phi_k` contraction of `tCore` is the rank-one slice
`Udiag k ⊗ Vp1p1 k`: second difference kills constant, `ay`-only
and `by`-only entries, isolating the diagonal `p1p1` entry. -/
lemma Phi_tCore (x : X125) (z : Z100) (k : C) :
    PhiSlice (fun Y => tCore (F := F) x Y z) k = Udiag k x * Vp1p1 k z := by
  obtain ⟨x, ax, bx⟩ := x
  obtain ⟨⟨x0, y0⟩, b1, b2⟩ := z
  obtain ⟨kx, ky⟩ := k
  unfold PhiSlice tCore Udiag Vp1p1 diagRow
  dsimp only
  cases b1 <;> cases b2 <;> unfold Acond Bcond <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · -- p1p1
    by_cases hk : (x0, y0) = (kx, ky)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hk
      have hdiag : ∀ a b : Fin 5, a + 1 + 3 * b + 1 = a + 2 + 3 * b := by
        intro a b; revert a b; decide
      have hne : ∀ a : Fin 5, a ≠ a - 1 := by decide
      by_cases hx : x = x0 <;>
      by_cases hax : ax = x0 + 1 + 3 * y0 <;>
      by_cases hbx : bx = x0 + 1 + 3 * y0 + 1 <;>
      by_cases hbxu : bx = x0 + 1 + 3 * y0 <;>
        simp [hx, hax, hbx, hbxu, hdiag, hne]
    · have hprod : ∀ p q : Fin 5, p ≠ q →
          ((if q + 1 = p + 1 then (1 : F) else 0) -
            (if q = p + 1 then 1 else 0)) *
          ((if q + 2 = p + 2 then (1 : F) else 0) -
            (if q = p + 2 then 1 else 0)) = 0 := by
        intro p q hpq
        fin_cases p <;> fin_cases q <;> simp_all
      by_cases hsec : ky = y0
      · subst hsec
        have hx0 : x0 ≠ kx := fun h => hk (Prod.ext h rfl)
        have hne : ∀ a : Fin 5, a ≠ a - 1 := by decide
        by_cases hx : x = x0 <;>
        by_cases hax : ax = x0 + 1 + 3 * ky <;>
        by_cases hbx : bx = x0 + 1 + 3 * ky + 1 <;>
        by_cases h1 : kx = x0 + 1 <;>
        by_cases h2 : kx = x0 + 2 <;>
          simp [hx, hax, hbx, hk, hx0, Ne.symm hx0, h1, h2, hne]
        all_goals
          first
            | (exfalso; revert kx x0 h1 h2; decide)
            | simp_all
      · simp only [show ¬(x = x0 ∧ ky = y0) from fun hh => hsec hh.2,
          ite_false, zero_mul, sub_zero, add_zero,
          show ¬(((x0, y0), false, false) = ((kx, ky), false, false)) from
            fun hh => hk (congrArg Prod.fst hh), mul_zero]
  · -- p1p2: Bcond independent of by, second difference vanishes
    have hV : ((x0, y0), false, true) ≠ ((kx, ky), false, false) := by
      simp
    simp only [hV, ite_false, mul_zero]
    ring
  · -- p2p1: Acond independent of ay
    have hV : ((x0, y0), true, false) ≠ ((kx, ky), false, false) := by
      simp
    simp only [hV, ite_false, mul_zero]
    ring
  · -- p2p2: both independent
    have hV : ((x0, y0), true, true) ≠ ((kx, ky), false, false) := by
      simp
    simp only [hV, ite_false, mul_zero]
    ring

/-- Pivot `Y` sector for an X-phase row: `y` is forced by `ax`. -/
def pivotY (i : X125) : Y125 :=
  (2 * (i.2.1 - i.1) + (if i.2.2 - i.2.1 = 4 then 1 else 0), 0, 0)

/-- Pivot `Z` slice for an X-phase row: `p1p2` for `delta = 3`,
`p2p1` for `delta = 4`. -/
def pivotZ (i : X125) : Z100 :=
  ((i.1, (pivotY i).1), i.2.2 - i.2.1 = 4, i.2.2 - i.2.1 = 3)

lemma pivot_facts {i : X125} (hi : i ∈ IX) :
    tCore (F := F) i (pivotY i) (pivotZ i) = 1 ∧
    ∀ j ∈ IX, j ≠ i → tCore (F := F) j (pivotY i) (pivotZ i) = 0 := by
  obtain ⟨x, ax, bx⟩ := i
  rw [mem_IX] at hi
  dsimp only at hi
  constructor
  · rcases hi with hδ | hδ
    · have h1 : ∀ a b c : Fin 5, c - b = 3 →
          b = (a + 1 + 3 * (2 * (b - a))) - 1 ∧
            c = (a + 1 + 3 * (2 * (b - a))) + 2 := by
        intro a b c; revert a b c; decide
      obtain ⟨hax, hbx⟩ := h1 x ax bx hδ
      have hpiv : pivotY (x, ax, bx) = (2 * (ax - x), 0, 0) ∧
          pivotZ (x, ax, bx) = ((x, 2 * (ax - x)), false, true) := by
        constructor
        · unfold pivotY; dsimp only; simp [hδ]
        · unfold pivotZ; dsimp only
          have hY : (pivotY (x, ax, bx)).1 = 2 * (ax - x) := by
            unfold pivotY; dsimp only; simp [hδ]
          simp [hY, hδ]
      rw [hpiv.1, hpiv.2]
      set u : Fin 5 := x + 1 + 3 * (2 * (ax - x)) with hu
      unfold tCore Acond Bcond
      dsimp only
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have hne : ∀ a : Fin 5, a - 1 ≠ a := by decide
      have huu : ∀ x u : Fin 5, u = x + 1 + 3 * (2 * (u - 1 - x)) := by
        intro x u; revert x u; decide
      simp only [hax, hbx, ← huu x u, hne, ite_true,
        ite_false, and_true, false_and, mul_one, 
        add_zero]
    · have h1 : ∀ a b c : Fin 5, c - b = 4 →
          b = (a + 1 + 3 * (2 * (b - a) + 1)) + 1 ∧
            c = a + 1 + 3 * (2 * (b - a) + 1) := by
        intro a b c; revert a b c; decide
      obtain ⟨hax, hbx⟩ := h1 x ax bx hδ
      have hpiv : pivotY (x, ax, bx) = (2 * (ax - x) + 1, 0, 0) ∧
          pivotZ (x, ax, bx) = ((x, 2 * (ax - x) + 1), true, false) := by
        constructor
        · unfold pivotY; dsimp only; simp [hδ]
        · unfold pivotZ; dsimp only
          have hY : (pivotY (x, ax, bx)).1 = 2 * (ax - x) + 1 := by
            unfold pivotY; dsimp only; simp [hδ]
          simp [hY, hδ]
      rw [hpiv.1, hpiv.2]
      set u : Fin 5 := x + 1 + 3 * (2 * (ax - x) + 1) with hu
      unfold tCore Acond Bcond
      dsimp only
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have huu : ∀ x u : Fin 5, u = x + 1 + 3 * (2 * (u + 1 - x) + 1) := by
        intro x u; revert x u; decide
      have hne : ∀ a : Fin 5, a ≠ a + 1 := by decide
      simp only [hax, hbx, ← huu x u, hne, ite_true,
        ite_false, and_true, false_and, mul_one, 
        add_zero]
  · intro j hj hji
    obtain ⟨xj, axj, bxj⟩ := j
    rw [mem_IX] at hj
    dsimp only at hj
    by_contra h
    unfold tCore pivotY pivotZ at h
    dsimp only at h
    simp only [mul_eq_zero, not_or] at h
    obtain ⟨⟨hsec, hA⟩, hB⟩ := h
    have hxj : xj = x := by
      by_contra hx
      exact hsec (ite_eq_right (fun hh => hx hh.1))
    rw [hxj] at hji
    rcases hi with hδ | hδ
    · -- pattern p1p2
      unfold pivotY at hA hB
      dsimp only at hA hB
      simp only [hδ, show ¬((3 : Fin 5) = 4) by decide,
        
        ite_false, add_zero] at hA hB
      rcases Acond_ne_zero hA with ⟨hcon, -⟩ | ⟨-, hax⟩
      · exact Bool.noConfusion hcon
      · rcases Bcond_ne_zero hB with ⟨-, hbx⟩ | ⟨hcon, -⟩
        · have hkey : ∀ a b c d e : Fin 5, c - b = 3 →
              (e - d = 3 ∨ e - d = 4) →
              (d = (a + 1 + 3 * (2 * (b - a))) - 1 ∨
                d = a + 1 + 3 * (2 * (b - a))) →
              e = (a + 1 + 3 * (2 * (b - a))) + 2 →
              d = b ∧ e = c := by
            intro a b c d e; revert a b c d e; decide
          obtain ⟨h1, h2⟩ := hkey x ax bx axj bxj hδ hj
            (hax.elim Or.inl (fun hh => Or.inr hh.1)) hbx
          exact hji (by simp [h1, h2])
        · exact Bool.noConfusion hcon
    · -- pattern p2p1
      unfold pivotY at hA hB
      dsimp only at hA hB
      simp only [hδ, 
        show ¬((4 : Fin 5) = 3) by decide, 
        ite_true] at hA hB
      rcases Acond_ne_zero hA with ⟨-, hax⟩ | ⟨hcon, -⟩
      · rcases Bcond_ne_zero hB with ⟨hcon, -⟩ | ⟨-, hbx⟩
        · exact Bool.noConfusion hcon
        · have hkey : ∀ a b c d e : Fin 5, c - b = 4 →
              (e - d = 3 ∨ e - d = 4) →
              d = (a + 1 + 3 * (2 * (b - a) + 1)) + 1 →
              (e = a + 1 + 3 * (2 * (b - a) + 1) ∨
                e = (a + 1 + 3 * (2 * (b - a) + 1)) + 1) →
              d = b ∧ e = c := by
            intro a b c d e; revert a b c d e; decide
          obtain ⟨h1, h2⟩ := hkey x ax bx axj bxj hδ hj hax
            (hbx.elim Or.inl (fun hh => Or.inr hh.1))
          exact hji (by simp [h1, h2])
      · exact Bool.noConfusion hcon

/-- **X phase.** Eliminate the 50 rows `delta ∈ {3,4}`. -/
lemma elim_X {r : ℕ} (h : CPle (tCore (F := F)) r) :
    ∃ φ : X125 → X125 → F, ∃ s, s + 50 ≤ r ∧
      CPle (fun x y z => tCore x y z -
        ∑ i ∈ IX, φ i x * tCore i y z) s := by
  have hperm : CPle (fun y z x => tCore (F := F) x y z) r := by
    have := h.perm_zxy.perm_zxy
    exact this
  obtain ⟨η, s, hs, hT⟩ := cp_batch_z hperm
    (I := IX) (px := pivotY) (py := pivotZ)
    (fun i hi => by
      show tCore i (pivotY i) (pivotZ i) ≠ 0
      rw [(pivot_facts hi).1]
      exact one_ne_zero)
    (fun i hi j hj hij => by
      show tCore i (pivotY j) (pivotZ j) = 0
      exact (pivot_facts hj).2 i hi hij)
  refine ⟨η, s, by rw [card_IX] at hs; exact hs, ?_⟩
  have := hT.perm_zxy
  exact this


lemma Udiag_eq_zero_of_mem_IX {k : C} {i : X125} (hi : i ∈ IX) :
    Udiag (F := F) k i = 0 := by
  unfold Udiag
  rw [ite_eq_right]
  intro h
  rw [h] at hi
  rw [mem_IX] at hi
  unfold diagRow at hi
  dsimp only at hi
  have : ∀ a b : Fin 5, (a + 2 + 3 * b) - (a + 1 + 3 * b) = 3 ∨
      (a + 2 + 3 * b) - (a + 1 + 3 * b) = 4 → False := by
    intro a b; revert a b; decide
  exact this k.1 k.2 hi

/-- **Y phase.** Eliminate the 25 `Phi` functionals.  The X-phase
perturbation is invisible to `Phi` (its rows are not diagonal rows),
so the contracted slices are exactly `Udiag k ⊗ Vp1p1 k`. -/
lemma elim_Y {φ : X125 → X125 → F} {s : ℕ}
    (h : CPle (fun x y z => tCore x y z -
      ∑ i ∈ IX, φ i x * tCore i y z) s) :
    ∃ θ : C → Y125 → F, ∃ s', s' + 25 ≤ s ∧
      CPle (fun x y z => (tCore x y z -
        ∑ i ∈ IX, φ i x * tCore i y z) -
        ∑ k ∈ Finset.univ, θ k y * (Udiag k x * Vp1p1 k z)) s' := by
  obtain ⟨θ, s', hs', hT⟩ := cp_batch_fun h
    (I := Finset.univ) (ψ := Phi) (U := Udiag) (V := Vp1p1)
    (px := diagRow) (pz := fun k => (k, false, false))
    (by
      intro k _ x z
      show (∑ Y, Phi k Y * (tCore x Y z -
        ∑ i ∈ IX, φ i x * tCore i Y z)) = Udiag k x * Vp1p1 k z
      rw [Finset.sum_congr rfl (fun Y _ => mul_sub _ _ _),
        Finset.sum_sub_distrib, sum_Phi_mul, Phi_tCore]
      have hzero : (∑ Y, Phi k Y *
          ∑ i ∈ IX, φ i x * tCore i Y z) = 0 := by
        calc (∑ Y, Phi k Y * ∑ i ∈ IX, φ i x * tCore i Y z) =
              ∑ Y, ∑ i ∈ IX, Phi k Y * (φ i x * tCore i Y z) :=
            Finset.sum_congr rfl (fun Y _ => (Finset.mul_sum (s := IX) (f := fun i => φ i x * tCore i Y z) (a := Phi k Y)))
          _ = ∑ i ∈ IX, ∑ Y, Phi k Y * (φ i x * tCore i Y z) :=
            Finset.sum_comm
          _ = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have : (∑ Y, Phi k Y * (φ i x * tCore i Y z)) =
                φ i x * (Udiag k i * Vp1p1 k z) := by
              calc (∑ Y, Phi k Y * (φ i x * tCore i Y z)) =
                    ∑ Y, φ i x * (Phi k Y * tCore i Y z) :=
                  Finset.sum_congr rfl (fun Y _ => by ring)
                _ = φ i x * ∑ Y, Phi k Y * tCore i Y z := (Finset.mul_sum (s := Finset.univ) (f := fun Y => Phi k Y * tCore i Y z) (a := φ i x)).symm
                _ = φ i x * (Udiag k i * Vp1p1 k z) := by
                  rw [sum_Phi_mul, Phi_tCore]
            rw [this, Udiag_eq_zero_of_mem_IX hi, zero_mul, mul_zero]
      rw [hzero, sub_zero])
    (by
      intro k _
      simp [Udiag, Vp1p1])
    (by
      intro k _ j _ hkj
      have : Vp1p1 (F := F) k (j, false, false) = 0 := by
        unfold Vp1p1
        rw [ite_eq_right]
        simp [Ne.symm hkj]
      rw [this, mul_zero])
  exact ⟨θ, s', by
    rwa [Finset.card_univ, card_C] at hs', hT⟩

/-- Slices eliminated in the first Z phase: `p2p2`, 25 slices. -/
def I22 : Finset Z100 :=
  Finset.univ.image (fun q : C => (q, true, true))

lemma card_I22 : I22.card = 25 := by
  unfold I22
  rw [Finset.card_image_of_injective _ (by
    intro a b h
    exact congrArg Prod.fst h), Finset.card_univ, card_C]

/-- Pivot row for a `p2p2` slice: `(x, u+1, u+2)`. -/
def row22 (z : Z100) : X125 :=
  (z.1.1, z.1.1 + 2 + 3 * z.1.2, z.1.1 + 3 + 3 * z.1.2)

lemma pivot22 {φ : X125 → X125 → F} {θ : C → Y125 → F}
    {w : Z100} (hw : w ∈ I22) :
    ((tCore (row22 w) (w.1.2, 0, 0) w -
      ∑ i ∈ IX, φ i (row22 w) * tCore i (w.1.2, 0, 0) w) -
      ∑ k ∈ Finset.univ, θ k (w.1.2, 0, 0) *
        (Udiag k (row22 w) * Vp1p1 k w)) = 1 ∧
    ∀ w' ∈ I22, w' ≠ w →
      ((tCore (row22 w') (w'.1.2, 0, 0) w -
        ∑ i ∈ IX, φ i (row22 w') * tCore i (w'.1.2, 0, 0) w) -
        ∑ k ∈ Finset.univ, θ k (w'.1.2, 0, 0) *
          (Udiag k (row22 w') * Vp1p1 k w)) = 0 := by
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
  have hY : ∀ (x : X125) (y : Y125),
      (∑ k ∈ Finset.univ, θ k y *
        (Udiag k x * Vp1p1 k (q, true, true))) = 0 := by
    intro x y
    apply Finset.sum_eq_zero
    intro k _
    have : Vp1p1 (F := F) k (q, true, true) = 0 := by
      unfold Vp1p1
      rw [ite_eq_right]
      simp
    rw [this, mul_zero, mul_zero]
  have hX : ∀ (x : X125) (y : Y125),
      (∑ i ∈ IX, φ i x * tCore i y (q, true, true)) = 0 := by
    intro x y
    apply Finset.sum_eq_zero
    intro i hi
    rw [tCore_eq_zero_of_mem_IX hi rfl, mul_zero]
  constructor
  · rw [hX, hY, sub_zero, sub_zero]
    unfold tCore row22 Acond Bcond
    dsimp only
    simp only [ite_true]
    have h1 : ∀ a b : Fin 5, a + 3 + 3 * b = a + 1 + 3 * b + 2 := by
      intro a b; revert a b; decide
    have h2 : ∀ a b : Fin 5, a + 2 + 3 * b = a + 1 + 3 * b + 1 := by
      intro a b; revert a b; decide
    simp [h1, h2]
  · intro w' hw' hww'
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hw'
    rw [hX, hY, sub_zero, sub_zero]
    have hq : q' ≠ q := fun h => hww' (by simp [h])
    unfold tCore row22
    dsimp only
    rw [ite_eq_right (fun hh => hq (Prod.ext hh.1 hh.2)),
      zero_mul, zero_mul]

/-- **First Z phase.** Eliminate the 25 `p2p2` slices.  Both earlier
perturbations vanish on these slices. -/
lemma elim_Z22 {φ : X125 → X125 → F} {θ : C → Y125 → F} {s : ℕ}
    (h : CPle (fun x y z => (tCore x y z -
      ∑ i ∈ IX, φ i x * tCore i y z) -
      ∑ k ∈ Finset.univ, θ k y * (Udiag k x * Vp1p1 k z)) s) :
    ∃ ξ : Z100 → Z100 → F, ∃ s', s' + 25 ≤ s ∧
      CPle (fun x y z => ((tCore x y z -
        ∑ i ∈ IX, φ i x * tCore i y z) -
        ∑ k ∈ Finset.univ, θ k y * (Udiag k x * Vp1p1 k z)) -
        ∑ w ∈ I22, ξ w z * ((tCore x y w -
          ∑ i ∈ IX, φ i x * tCore i y w) -
          ∑ k ∈ Finset.univ, θ k y * (Udiag k x * Vp1p1 k w))) s' := by
  obtain ⟨ξ, s', hs', hT⟩ := cp_batch_z h
    (I := I22) (px := row22) (py := fun w => (w.1.2, 0, 0))
    (fun w hw => by
      rw [(pivot22 hw).1]
      exact one_ne_zero)
    (fun w hw w' hw' hww' => (pivot22 hw).2 w' hw' (Ne.symm hww'))
  exact ⟨ξ, s', by rwa [card_I22] at hs', hT⟩

/-- `Y` coordinate of a `phi` basis index. -/
def yOfPhi (phi : YIdx) : Y125 := (phi.1.1, phi.1.2.1, phi.1.2.2)

/-- Base `Y` coordinate of the sector of a `phi` basis index. -/
def yBase (phi : YIdx) : Y125 := (phi.1.1, 0, 0)

/-- Contract the `Y` mode to the sum-zero `phi` basis (95 values):
`Tphi T x phi z = T x (yOfPhi phi) z - T x (yBase phi) z`. -/
def Tphi (T : X125 → Y125 → Z100 → F) (x : X125) (phi : YIdx)
    (z : Z100) : F :=
  T x (yOfPhi phi) z - T x (yBase phi) z

lemma cp_Tphi {T : X125 → Y125 → Z100 → F} {s : ℕ}
    (h : CPle T s) : CPle (Tphi T) s := by
  obtain ⟨a, b, c, hT⟩ := h
  refine ⟨a, fun t phi => b t (yOfPhi phi) - b t (yBase phi), c,
    fun x phi z => ?_⟩
  show T x (yOfPhi phi) z - T x (yBase phi) z =
    ∑ t, a t x * (b t (yOfPhi phi) - b t (yBase phi)) * c t z
  rw [hT x (yOfPhi phi) z, hT x (yBase phi) z,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Row supporting the `p1p2`/`p2p1` slice `D` after `phi`
contraction: `b`-row for `p1p2` (`D.2 = false`), `d`-row for
`p2p1` (`D.2 = true`), at slice `(D.1.1, D.1.2 + 2)`. -/
def sliceRow (D : C × Bool) : X125 :=
  if D.2 then rowOf 0 (D.1.1, D.1.2 + 2)
  else rowOf 2 (D.1.1, D.1.2 + 2)

/-- `phi` factor of the contracted `p1p2`/`p2p1` slice `D`:
`ay`-difference for `p1p2`, `by`-difference for `p2p1`. -/
def slicePhi (D : C × Bool) (phi : YIdx) : F :=
  if D.2 then
    (if phi.1.1 = D.1.2 ∧ phi.1.2.2 = D.1.1 + 2 then 1 else 0) -
      (if phi.1.1 = D.1.2 ∧ (0 : Fin 5) = D.1.1 + 2 then 1 else 0)
  else
    (if phi.1.1 = D.1.2 ∧ phi.1.2.1 = D.1.1 + 1 then 1 else 0) -
      (if phi.1.1 = D.1.2 ∧ (0 : Fin 5) = D.1.1 + 1 then 1 else 0)

/-- The tensor after X50 + Y25 + Z25, before `phi` contraction. -/
def Tphase (φ : X125 → X125 → F) (θ : C → Y125 → F)
    (ξ : Z100 → Z100 → F) (x : X125) (y : Y125) (z : Z100) : F :=
  ((tCore x y z - ∑ i ∈ IX, φ i x * tCore i y z) -
    ∑ k ∈ Finset.univ, θ k y * (Udiag k x * Vp1p1 k z)) -
    ∑ w ∈ I22, ξ w z * ((tCore x y w -
      ∑ i ∈ IX, φ i x * tCore i y w) -
      ∑ k ∈ Finset.univ, θ k y * (Udiag k x * Vp1p1 k w))


/-- An X-phase row has zero `phi`-difference on `p1p2`/`p2p1`
slices: the difference would need `bx - ax = 2`. -/
lemma tCore_diff_zero_of_mem_IX {i : X125} (hi : i ∈ IX)
    {s ay byv ay' byv' : Fin 5} {z : Z100} (hz : z.2.1 ≠ z.2.2) :
    tCore (F := F) i (s, ay, byv) z -
      tCore (F := F) i (s, ay', byv') z = 0 := by
  obtain ⟨x, ax, bx⟩ := i
  obtain ⟨⟨x0, y0⟩, b1, b2⟩ := z
  rw [mem_IX] at hi
  dsimp only at hi
  cases b1 <;> cases b2
  · exact absurd rfl hz
  · -- p1p2
    unfold tCore Acond Bcond
    dsimp only
    simp only [Bool.false_eq_true, ite_false, ite_true]
    by_cases hsec : x = x0 ∧ s = y0
    · by_cases hbx : bx = x0 + 1 + 3 * y0 + 2
      · by_cases hax : ax = x0 + 1 + 3 * y0
        · exfalso
          have hkey : ∀ a b u : Fin 5, b - a = 3 ∨ b - a = 4 →
              a = u → b = u + 2 → False := by
            intro a b u; revert a b u; decide
          exact hkey ax bx _ hi hax hbx
        · simp [hsec, hbx, hax]
      · simp [hsec, hbx]
    · simp [hsec]
  · -- p2p1
    unfold tCore Acond Bcond
    dsimp only
    simp only [Bool.false_eq_true, ite_false, ite_true]
    by_cases hsec : x = x0 ∧ s = y0
    · by_cases hax : ax = x0 + 1 + 3 * y0 + 1
      · by_cases hbx : bx = x0 + 1 + 3 * y0 + 1
        · exfalso
          have hkey : ∀ a b u : Fin 5, b - a = 3 ∨ b - a = 4 →
              a = u + 1 → b = u + 1 → False := by
            intro a b u; revert a b u; decide
          exact hkey ax bx _ hi hax hbx
        · simp [hsec, hax, hbx]
      · simp [hsec, hax]
    · simp [hsec]
  · exact absurd rfl hz

/-- `phi`-difference of `tCore` itself on a `p1p2`/`p2p1` slice is
the clean rank-one form. -/
lemma tCore_diff_slice (D : C × Bool) (x : X125) (phi : YIdx) :
    tCore (F := F) x (yOfPhi phi) (D.1, D.2, !D.2) -
      tCore (F := F) x (yBase phi) (D.1, D.2, !D.2) =
      (if x = sliceRow D then 1 else 0) * slicePhi D phi := by
  obtain ⟨⟨x0, y0⟩, b⟩ := D
  obtain ⟨x, ax, bx⟩ := x
  obtain ⟨⟨s, ay, byv⟩, hphi⟩ := phi
  cases b
  · -- p1p2
    have hrow : ∀ r : X125, r = sliceRow ((x0, y0), false) ↔
        r.1 = x0 ∧ r.2.1 = x0 + 1 + 3 * y0 ∧
          r.2.2 = x0 + 1 + 3 * y0 + 2 := by
      intro r
      obtain ⟨rx, rax, rbx⟩ := r
      unfold sliceRow rowOf
      dsimp only
      simp only [Bool.false_eq_true, ite_false]
      have heq1 : ∀ a b : Fin 5, a + 3 * (b + 2) = a + 1 + 3 * b := by
        intro a b; revert a b; decide
      have heq2 : ∀ a b : Fin 5,
          a + 2 + 3 * (b + 2) = a + 1 + 3 * b + 2 := by
        intro a b; revert a b; decide
      constructor
      · intro h
        simp only [Prod.mk.injEq, show ¬((2 : Fin 3) = 0) by decide,
          show ¬((2 : Fin 3) = 1) by decide, ite_false] at h
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨h1, by rw [h2]; exact heq1 x0 y0,
          by rw [h3]; exact heq2 x0 y0⟩
      · rintro ⟨h1, h2, h3⟩
        simp only [Prod.mk.injEq, show ¬((2 : Fin 3) = 0) by decide,
          show ¬((2 : Fin 3) = 1) by decide, ite_false]
        exact ⟨h1, by rw [h2]; exact (heq1 x0 y0).symm,
          by rw [h3]; exact (heq2 x0 y0).symm⟩
    by_cases hx : (x, ax, bx) = sliceRow ((x0, y0), false)
    · obtain ⟨hx1, hax, hbx⟩ := (hrow (x, ax, bx)).mp hx
      subst hx1
      dsimp only at hax hbx
      unfold tCore Acond Bcond slicePhi yOfPhi yBase
      dsimp only
      simp only [Bool.false_eq_true, ite_false]
      have hne : ∀ a : Fin 5, a ≠ a - 1 := by decide
      have hne2 : ∀ a b : Fin 5, a + 1 + 3 * b + 2 ≠ a + 1 + 3 * b ∧
          a + 1 + 3 * b + 2 ≠ a + 1 + 3 * b + 1 := by
        intro a b; revert a b; decide
      have hne3 : ∀ a : Fin 5, a + 1 ≠ a + 2 := by decide
      have hne' : ∀ a : Fin 5, (a = a - 1) = False :=
        fun a => eq_false (hne a)
      have hne2' : ∀ a b : Fin 5,
          (a + 1 + 3 * b + 2 = a + 1 + 3 * b) = False ∧
          (a + 1 + 3 * b + 2 = a + 1 + 3 * b + 1) = False :=
        fun a b => ⟨eq_false (hne2 a b).1, eq_false (hne2 a b).2⟩
      have hne3' : ∀ a : Fin 5, (a + 1 = a + 2) = False :=
        fun a => eq_false (hne3 a)
      by_cases hs : s = y0 <;>
      by_cases hay : ay = x + 1 <;>
      by_cases h0 : (0 : Fin 5) = x + 1 <;>
      first
        | (rw [hs, hay, hax, hbx,
             show (x, x + 1 + 3 * y0, x + 1 + 3 * y0 + 2) =
               sliceRow ((x, y0), false) from (hrow _).mpr ⟨rfl, rfl, rfl⟩]
           simp only [h0, hne', hne2', hne3', Bool.not_false,
             Bool.false_eq_true, eq_self_iff_true, ite_true, ite_false,
             and_true, true_and, false_and, and_false, mul_one, one_mul,
             mul_zero, zero_mul, add_zero, zero_add, sub_self, sub_zero,
             zero_sub] <;> ring)
        | (simp only [hs, hay, h0, hax, hbx, hne', hne2', hne3',
             show (x, x + 1 + 3 * y0, x + 1 + 3 * y0 + 2) =
               sliceRow ((x, y0), false) from (hrow _).mpr ⟨rfl, rfl, rfl⟩,
             Bool.not_false, 
             ite_true, ite_false, and_true, false_and, and_false,
             mul_one, one_mul, mul_zero, add_zero, zero_add,
             sub_self, sub_zero, zero_sub] <;> ring)
    · have hne : ¬(x = x0 ∧ ax = x0 + 1 + 3 * y0 ∧
          bx = x0 + 1 + 3 * y0 + 2) :=
        fun hh => hx ((hrow (x, ax, bx)).mpr hh)
      unfold tCore Acond Bcond slicePhi yOfPhi yBase
      dsimp only
      simp only [Bool.false_eq_true, ite_false]
      rw [ite_eq_right hx, zero_mul]
      by_cases hx1 : x = x0
      · by_cases hbx : bx = x0 + 1 + 3 * y0 + 2
        · have hax : ax ≠ x0 + 1 + 3 * y0 :=
            fun hh => hne ⟨hx1, hh, hbx⟩
          by_cases hs : s = y0 <;> simp [hx1, hs, hbx, hax]
        · by_cases hs : s = y0 <;> simp [hx1, hs, hbx]
      · simp [hx1]
  · -- p2p1
    have hrow : ∀ r : X125, r = sliceRow ((x0, y0), true) ↔
        r.1 = x0 ∧ r.2.1 = x0 + 1 + 3 * y0 + 1 ∧
          r.2.2 = x0 + 1 + 3 * y0 + 1 := by
      intro r
      obtain ⟨rx, rax, rbx⟩ := r
      unfold sliceRow rowOf
      dsimp only
      simp only [ite_true]
      have heq : ∀ a b : Fin 5,
          a + 1 + 3 * (b + 2) = a + 1 + 3 * b + 1 := by
        intro a b; revert a b; decide
      constructor
      · intro h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨h1, by rw [h2]; exact heq x0 y0,
          by rw [h3]; exact heq x0 y0⟩
      · rintro ⟨h1, h2, h3⟩
        simp only [Prod.mk.injEq]
        exact ⟨h1, by rw [h2]; exact (heq x0 y0).symm,
          by rw [h3]; exact (heq x0 y0).symm⟩
    by_cases hx : (x, ax, bx) = sliceRow ((x0, y0), true)
    · obtain ⟨hx1, hax, hbx⟩ := (hrow (x, ax, bx)).mp hx
      subst hx1
      dsimp only at hax hbx
      unfold tCore Acond Bcond slicePhi yOfPhi yBase
      dsimp only
      simp only [ite_true]
      have hne : ∀ a : Fin 5, a ≠ a + 1 := by decide
      have hne2 : ∀ a b : Fin 5, a + 1 + 3 * b + 1 ≠ a + 1 + 3 * b := by
        intro a b; revert a b; decide
      have hne' : ∀ a : Fin 5, (a = a + 1) = False :=
        fun a => eq_false (hne a)
      have hne2' : ∀ a b : Fin 5,
          (a + 1 + 3 * b + 1 = a + 1 + 3 * b) = False :=
        fun a b => eq_false (hne2 a b)
      by_cases hs : s = y0 <;>
      by_cases hby : byv = x + 2 <;>
      by_cases h0 : (0 : Fin 5) = x + 2 <;>
      first
        | (rw [hs, hby, hax, hbx,
             show (x, x + 1 + 3 * y0 + 1, x + 1 + 3 * y0 + 1) =
               sliceRow ((x, y0), true) from (hrow _).mpr ⟨rfl, rfl, rfl⟩]
           simp only [h0, hne', hne2', Bool.not_true,
             Bool.false_eq_true, eq_self_iff_true, ite_true, ite_false,
             and_true, true_and, false_and, and_false, mul_one, one_mul,
             mul_zero, zero_mul, add_zero, zero_add, sub_self, sub_zero,
             zero_sub] <;> ring)
        | (simp only [hs, hby, h0, hax, hbx, hne2',
             show (x, x + 1 + 3 * y0 + 1, x + 1 + 3 * y0 + 1) =
               sliceRow ((x, y0), true) from (hrow _).mpr ⟨rfl, rfl, rfl⟩,
             Bool.not_true, Bool.false_eq_true, 
             ite_true, ite_false, and_true, and_false,
             mul_one, one_mul, mul_zero, add_zero, zero_add,
             sub_self, sub_zero, zero_sub] <;> ring)
    · have hne : ¬(x = x0 ∧ ax = x0 + 1 + 3 * y0 + 1 ∧
          bx = x0 + 1 + 3 * y0 + 1) :=
        fun hh => hx ((hrow (x, ax, bx)).mpr hh)
      unfold tCore Acond Bcond slicePhi yOfPhi yBase
      dsimp only
      simp only [ite_true]
      rw [ite_eq_right hx, zero_mul]
      by_cases hx1 : x = x0
      · by_cases hax : ax = x0 + 1 + 3 * y0 + 1
        · have hbx : bx ≠ x0 + 1 + 3 * y0 + 1 :=
            fun hh => hne ⟨hx1, hax, hh⟩
          by_cases hs : s = y0 <;> simp [hx1, hs, hax, hbx]
        · by_cases hs : s = y0 <;> simp [hx1, hs, hax]
      · simp [hx1]

/-- Expansion of the `phi`-contracted phase tensor. -/
lemma Tphi_Tphase (φ : X125 → X125 → F) (θ : C → Y125 → F)
    (ξ : Z100 → Z100 → F) (x : X125) (phi : YIdx) (z : Z100) :
    Tphi (Tphase φ θ ξ) x phi z =
      (tCore x (yOfPhi phi) z - tCore x (yBase phi) z) -
        ∑ i ∈ IX, φ i x *
          (tCore i (yOfPhi phi) z - tCore i (yBase phi) z) -
        ∑ k ∈ Finset.univ, (θ k (yOfPhi phi) - θ k (yBase phi)) *
          (Udiag k x * Vp1p1 k z) -
        ∑ w ∈ I22, ξ w z *
          ((tCore x (yOfPhi phi) w - tCore x (yBase phi) w) -
            ∑ i ∈ IX, φ i x *
              (tCore i (yOfPhi phi) w - tCore i (yBase phi) w) -
            ∑ k ∈ Finset.univ, (θ k (yOfPhi phi) - θ k (yBase phi)) *
              (Udiag k x * Vp1p1 k w)) := by
  unfold Tphi Tphase
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The bracketed `p2p2` difference in `Tphi_Tphase` vanishes. -/
lemma T2diff_eq_zero {φ : X125 → X125 → F} {θ : C → Y125 → F}
    (x : X125) (phi : YIdx) {w : Z100} (hw : w ∈ I22) :
    (tCore x (yOfPhi phi) w - tCore x (yBase phi) w) -
      ∑ i ∈ IX, φ i x *
        (tCore i (yOfPhi phi) w - tCore i (yBase phi) w) -
      ∑ k ∈ Finset.univ, (θ k (yOfPhi phi) - θ k (yBase phi)) *
        (Udiag k x * Vp1p1 k w) = 0 := by
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
  have h1 : tCore (F := F) x (yOfPhi phi) (q, true, true) -
      tCore (F := F) x (yBase phi) (q, true, true) = 0 := by
    unfold tCore Acond Bcond yOfPhi yBase
    dsimp only
    simp only [ite_true]
    rw [sub_self]
  have h2 : (∑ i ∈ IX, φ i x *
      (tCore i (yOfPhi phi) (q, true, true) -
        tCore i (yBase phi) (q, true, true))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [tCore_eq_zero_of_mem_IX hi rfl,
      tCore_eq_zero_of_mem_IX hi rfl, sub_zero, mul_zero]
  have h3 : (∑ k ∈ Finset.univ, (θ k (yOfPhi phi) - θ k (yBase phi)) *
      (Udiag k x * Vp1p1 k (q, true, true))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have : Vp1p1 (F := F) k (q, true, true) = 0 := by
      unfold Vp1p1
      rw [ite_eq_right]
      simp
    rw [this, mul_zero, mul_zero]
  rw [h1, h2, h3, sub_zero, sub_zero]


/-- **Clean slice form.** After `phi` contraction, the `p1p2`/`p2p1`
slice `D` of the phase tensor is exactly the rank-one tensor
`[x = sliceRow D] ⊗ slicePhi D`: all three earlier perturbations
are killed by the contraction on these slices. -/
lemma slice_clean {φ : X125 → X125 → F} {θ : C → Y125 → F}
    {ξ : Z100 → Z100 → F} (D : C × Bool) (x : X125) (phi : YIdx) :
    Tphi (Tphase φ θ ξ) x phi (D.1, D.2, !D.2) =
      (if x = sliceRow D then 1 else 0) * slicePhi D phi := by
  rw [Tphi_Tphase]
  have hX : (∑ i ∈ IX, φ i x *
      (tCore i (yOfPhi phi) (D.1, D.2, !D.2) -
        tCore i (yBase phi) (D.1, D.2, !D.2))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hdiff : tCore (F := F) i (yOfPhi phi) (D.1, D.2, !D.2) -
        tCore (F := F) i (yBase phi) (D.1, D.2, !D.2) = 0 :=
      tCore_diff_zero_of_mem_IX hi (by cases D.2 <;> simp)
    rw [hdiff, mul_zero]
  have hY : (∑ k ∈ Finset.univ, (θ k (yOfPhi phi) - θ k (yBase phi)) *
      (Udiag k x * Vp1p1 k (D.1, D.2, !D.2))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have : Vp1p1 (F := F) k (D.1, D.2, !D.2) = 0 := by
      unfold Vp1p1
      rw [ite_eq_right]
      cases D.2 <;> simp
    rw [this, mul_zero, mul_zero]
  have hI22 : (∑ w ∈ I22, ξ w (D.1, D.2, !D.2) *
      ((tCore x (yOfPhi phi) w - tCore x (yBase phi) w) -
        ∑ i ∈ IX, φ i x *
          (tCore i (yOfPhi phi) w - tCore i (yBase phi) w) -
        ∑ k ∈ Finset.univ, (θ k (yOfPhi phi) - θ k (yBase phi)) *
          (Udiag k x * Vp1p1 k w))) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    rw [T2diff_eq_zero x phi hw, mul_zero]
  rw [hX, hY, hI22, sub_zero, sub_zero, sub_zero, tCore_diff_slice]

/-- Slices eliminated in the second Z phase: `p1p2` and `p2p1`,
50 slices, indexed by `D : C × Bool`. -/
def I50 : Finset Z100 :=
  Finset.univ.image (fun D : C × Bool => (D.1, D.2, !D.2))

lemma card_I50 : I50.card = 50 := by
  unfold I50
  rw [Finset.card_image_of_injective _ (by
    intro a b h
    apply Prod.ext
    · exact congrArg (fun z : Z100 => z.1) h
    · exact congrArg (fun z : Z100 => z.2.1) h),
    Finset.card_univ]
  decide

lemma sliceRow_injective : Function.Injective sliceRow := by
  intro D D' h
  obtain ⟨⟨x, y⟩, b⟩ := D
  obtain ⟨⟨x', y'⟩, b'⟩ := D'
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun r : X125 => r.2.1) h
  have h3 := congrArg (fun r : X125 => r.2.2) h
  cases b <;> cases b' <;>
    simp only [sliceRow, rowOf, Bool.false_eq_true, ite_false, ite_true,
      show ¬((2 : Fin 3) = 0) by decide,
      show ¬((2 : Fin 3) = 1) by decide,
      show ¬((0 : Fin 3) = 1) by decide] at h1 h2 h3
  · -- both p1p2 rows
    have hy : y = y' := by
      have hkey : ∀ a b c : Fin 5, a + 3 * (b + 2) = a + 3 * (c + 2) →
          b = c := by
        intro a b c; revert a b c; decide
      exact hkey x y y' (by rw [← h1] at h2; exact h2)
    simp [h1, hy]
  · -- p1p2 vs p2p1: bx - ax differs
    exfalso
    have hkey : ∀ a b c d : Fin 5, a = c →
        a + 3 * (b + 2) = c + 1 + 3 * (d + 2) →
        a + 2 + 3 * (b + 2) = c + 1 + 3 * (d + 2) → False := by
      intro a b c d; revert a b c d; decide
    exact hkey x y x' y' h1 h2 h3
  · exfalso
    have hkey : ∀ a b c d : Fin 5, a = c →
        a + 1 + 3 * (b + 2) = c + 3 * (d + 2) →
        a + 1 + 3 * (b + 2) = c + 2 + 3 * (d + 2) → False := by
      intro a b c d; revert a b c d; decide
    exact hkey x y x' y' h1 h2 h3
  · have hy : y = y' := by
      have hkey : ∀ a b c : Fin 5,
          a + 1 + 3 * (b + 2) = a + 1 + 3 * (c + 2) → b = c := by
        intro a b c; revert a b c; decide
      exact hkey x y y' (by rw [← h1] at h2; exact h2)
    simp [h1, hy]

/-- Pivot `phi` index for a `p1p2`/`p2p1` slice. -/
def pivotPhi (z : Z100) : YIdx :=
  if hz : z.2.1 then
    ⟨(z.1.2, (if z.1.1 = -2 then 1 else z.1.1 + 2) + 1,
      if z.1.1 = -2 then 1 else z.1.1 + 2), by
      constructor
      · show (if z.1.1 = -2 then (1 : Fin 5) else z.1.1 + 2) ≠
          ((if z.1.1 = -2 then (1 : Fin 5) else z.1.1 + 2) + 1) + 1
        have : ∀ a : Fin 5, a ≠ (a + 1) + 1 := by decide
        exact this _
      · rintro ⟨h1, h2⟩
        change (if z.1.1 = -2 then (1 : Fin 5) else z.1.1 + 2) + 1 = 0 at h1
        change (if z.1.1 = -2 then (1 : Fin 5) else z.1.1 + 2) = 0 at h2
        have : ∀ a : Fin 5, a + 1 = 0 → a ≠ 0 := by decide
        exact this _ h1 h2⟩
  else
    ⟨(z.1.2, if z.1.1 = -1 then 1 else z.1.1 + 1,
      (if z.1.1 = -1 then 1 else z.1.1 + 1) + 2), by
      constructor
      · show (if z.1.1 = -1 then (1 : Fin 5) else z.1.1 + 1) + 2 ≠
          (if z.1.1 = -1 then (1 : Fin 5) else z.1.1 + 1) + 1
        have : ∀ a : Fin 5, a + 2 ≠ a + 1 := by decide
        exact this _
      · rintro ⟨h1, h2⟩
        change (if z.1.1 = -1 then (1 : Fin 5) else z.1.1 + 1) = 0 at h1
        change (if z.1.1 = -1 then (1 : Fin 5) else z.1.1 + 1) + 2 = 0 at h2
        rw [h1] at h2
        exact (by decide : (0 : Fin 5) + 2 ≠ 0) h2⟩

lemma slicePhi_pivot_ne (D : C × Bool) :
    slicePhi (F := F) D (pivotPhi (D.1, D.2, !D.2)) ≠ 0 := by
  obtain ⟨⟨x, y⟩, b⟩ := D
  cases b <;> unfold slicePhi pivotPhi <;> dsimp only
  · by_cases h : x = -1 <;> by_cases h0 : (0 : Fin 5) = x + 1
    · subst h; simp
    · exfalso; exact h0 (by rw [h]; decide)
    · exfalso; apply h
      have hkey : ∀ a : Fin 5, (0 : Fin 5) = a + 1 → a = -1 := by decide
      exact hkey x h0
    · simp only [Bool.false_eq_true, dite_false, h, ite_false, ite_true, h0, and_true, true_and, and_false, sub_zero]
      norm_num
  · by_cases h : x = -2 <;> by_cases h0 : (0 : Fin 5) = x + 2
    · subst h; simp
    · exfalso; exact h0 (by rw [h]; decide)
    · exfalso; apply h
      have hkey : ∀ a : Fin 5, (0 : Fin 5) = a + 2 → a = -2 := by decide
      exact hkey x h0
    · simp only [dite_true, h, ite_false, ite_true, h0, and_true, true_and, and_false, sub_zero]
      norm_num

/-- **Second Z phase.** Eliminate the 50 `p1p2`/`p2p1` slices of
the `phi`-contracted tensor, using the clean rank-one slice form. -/
lemma elim_Z50 {φ : X125 → X125 → F} {θ : C → Y125 → F}
    {ξ : Z100 → Z100 → F} {s : ℕ}
    (h : CPle (Tphi (Tphase φ θ ξ)) s) :
    ∃ η : Z100 → Z100 → F, ∃ s', s' + 50 ≤ s ∧
      CPle (fun x phi z => Tphi (Tphase φ θ ξ) x phi z -
        ∑ w ∈ I50, η w z * Tphi (Tphase φ θ ξ) x phi w) s' := by
  obtain ⟨η, s', hs', hT⟩ := cp_batch_z h
    (I := I50)
    (px := fun z => sliceRow (z.1, z.2.1))
    (py := pivotPhi)
    (by
      intro w hw
      obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hw
      show Tphi (Tphase φ θ ξ) (sliceRow (D.1, D.2))
        (pivotPhi (D.1, D.2, !D.2)) (D.1, D.2, !D.2) ≠ 0
      rw [slice_clean]
      simp only [ite_true, one_mul]
      exact slicePhi_pivot_ne D)
    (by
      intro w hw w' hw' hww'
      obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨D', -, rfl⟩ := Finset.mem_image.mp hw'
      show Tphi (Tphase φ θ ξ) (sliceRow (D'.1, D'.2))
        (pivotPhi (D'.1, D'.2, !D'.2)) (D.1, D.2, !D.2) = 0
      rw [slice_clean]
      have hne : sliceRow (D'.1, D'.2) ≠ sliceRow (D.1, D.2) := by
        intro hrow
        apply hww'
        have hDD : (D'.1, D'.2) = (D.1, D.2) :=
          sliceRow_injective hrow
        obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp hDD
        simp [h1, h2]
      rw [ite_eq_right hne, zero_mul])
  exact ⟨η, s', by rwa [card_I50] at hs', hT⟩

/-- Residual parameter `mu` from the Z50 coefficients. -/
def muOf (η : Z100 → Z100 → F) (D Q : C) : F :=
  -η (D, false, true) (Q, false, false)

/-- Residual parameter `nu` from the Z50 coefficients. -/
def nuOf (η : Z100 → Z100 → F) (D Q : C) : F :=
  -η (D, true, false) (Q, false, false)

/-- Residual parameter `lambda` from the Y25 coefficients. -/
def lamOf (θ : C → Y125 → F) (Cq : C) (phi : YIdx) (Q : C) : F :=
  (tCore (rowOf 1 Cq) (yOfPhi phi) (Q, false, false) -
    tCore (rowOf 1 Cq) (yBase phi) (Q, false, false)) +
    (if Cq = (Q.1, Q.2 + 2) then -(θ Q (yOfPhi phi) - θ Q (yBase phi))
     else 0)


lemma Udiag_rowOf (delta : Fin 3) (Cq Q : C) :
    Udiag (F := F) Q (rowOf delta Cq) =
      if delta = 1 ∧ Cq = (Q.1, Q.2 + 2) then 1 else 0 := by
  by_cases h : delta = 1 ∧ Cq = (Q.1, Q.2 + 2)
  · obtain ⟨rfl, rfl⟩ := h
    have heq1 : ∀ a b : Fin 5, a + 3 * (b + 2) = a + 1 + 3 * b := by
      intro a b; revert a b; decide
    have heq2 : ∀ a b : Fin 5, a + 1 + 3 * (b + 2) = a + 2 + 3 * b := by
      intro a b; revert a b; decide
    have hrow : rowOf 1 (Q.1, Q.2 + 2) = diagRow Q := by
      unfold rowOf diagRow
      dsimp only
      simp only [Prod.mk.injEq, show ¬((1 : Fin 3) = 0) by decide,
        ite_false, ite_true]
      exact ⟨trivial, heq1 Q.1 Q.2, heq2 Q.1 Q.2⟩
    unfold Udiag
    simp [hrow]
  · unfold Udiag rowOf diagRow
    rw [ite_eq_right h, ite_eq_right]
    intro hrow
    apply h
    have h1 := congrArg Prod.fst hrow
    have h2 := congrArg (fun r : X125 => r.2.1) hrow
    have h3 := congrArg (fun r : X125 => r.2.2) hrow
    dsimp only at h1 h2 h3
    have hdelta : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
    rcases hdelta delta with rfl | rfl | rfl
    · exfalso
      simp only [ite_true] at h2 h3
      have hkey : ∀ a b c d : Fin 5, a + 1 + 3 * b = c + 1 + 3 * d →
          a + 1 + 3 * b = c + 2 + 3 * d → False := by
        intro a b c d; revert a b c d; decide
      exact hkey Cq.1 Cq.2 Q.1 Q.2 h2 h3
    · refine ⟨rfl, ?_⟩
      simp only [show ¬((1 : Fin 3) = 0) by decide, ite_false] at h2
      have hkey : ∀ a b c : Fin 5, a + 3 * b = a + 1 + 3 * c →
          b = c + 2 := by
        intro a b c; revert a b c; decide
      have hy : Cq.2 = Q.2 + 2 := hkey Cq.1 Cq.2 Q.2 (by
        rw [← h1] at h2; exact h2)
      exact Prod.ext h1 hy
    · exfalso
      simp only [show ¬((2 : Fin 3) = 0) by decide,
        show ¬((2 : Fin 3) = 1) by decide, ite_false] at h2 h3
      have hkey : ∀ a b c d : Fin 5, a + 3 * b = c + 1 + 3 * d →
          a + 2 + 3 * b = c + 2 + 3 * d → False := by
        intro a b c d; revert a b c d; decide
      exact hkey Cq.1 Cq.2 Q.1 Q.2 h2 h3

lemma rowOf_eq_sliceRow_iff (delta : Fin 3) (Cq : C) (D : C × Bool) :
    rowOf delta Cq = sliceRow D ↔
      (delta = 0 ∧ D = ((Cq.1, Cq.2 - 2), true)) ∨
        (delta = 2 ∧ D = ((Cq.1, Cq.2 - 2), false)) := by
  obtain ⟨⟨x0, y0⟩, b⟩ := D
  have hdelta : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  rcases hdelta delta with rfl | rfl | rfl <;> cases b <;>
    unfold sliceRow rowOf <;> dsimp only <;>
    simp only [Bool.false_eq_true, ite_false, ite_true,
      show ¬((2 : Fin 3) = 0) by decide,
      show ¬((2 : Fin 3) = 1) by decide,
      show ¬((1 : Fin 3) = 0) by decide,
      show ¬((0 : Fin 3) = 1) by decide]
  · constructor
    · intro h
      exfalso
      have h2 := congrArg (fun r : X125 => r.2.1) h
      have h3 := congrArg (fun r : X125 => r.2.2) h
      dsimp only at h2 h3
      have hkey : ∀ a b c d : Fin 5, a + 1 + 3 * b = c + 3 * (d + 2) →
          a + 1 + 3 * b = c + 2 + 3 * (d + 2) → False := by
        intro a b c d; revert a b c d; decide
      exact hkey Cq.1 Cq.2 x0 y0 h2 h3
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · simp at h
      · exact absurd h (by decide)
  · constructor
    · intro h
      left
      refine ⟨trivial, ?_⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun r : X125 => r.2.1) h
      dsimp only at h1 h2
      have hy : y0 = Cq.2 - 2 := by
        have hkey : ∀ a b c : Fin 5,
            a + 1 + 3 * b = a + 1 + 3 * (c + 2) → c = b - 2 := by
          intro a b c; revert a b c; decide
        exact hkey Cq.1 Cq.2 y0 (by rw [← h1] at h2; exact h2)
      simp [h1, hy]
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        obtain ⟨h1, h2'⟩ := Prod.mk.injEq .. |>.mp h1
        have heq : ∀ a b : Fin 5,
            a + 1 + 3 * b = a + 1 + 3 * ((b - 2) + 2) := by
          intro a b; revert a b; decide
        rw [h1, h2']
        simp only [Prod.mk.injEq]
        exact ⟨trivial, heq Cq.1 Cq.2, heq Cq.1 Cq.2⟩
      · exact absurd h (by decide)
  · constructor
    · intro h
      exfalso
      have h2 := congrArg (fun r : X125 => r.2.1) h
      have h3 := congrArg (fun r : X125 => r.2.2) h
      dsimp only at h2 h3
      have hkey : ∀ a b c d : Fin 5, a + 3 * b = c + 3 * (d + 2) →
          a + 1 + 3 * b = c + 2 + 3 * (d + 2) → False := by
        intro a b c d; revert a b c d; decide
      exact hkey Cq.1 Cq.2 x0 y0 h2 h3
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)
  · constructor
    · intro h
      exfalso
      have h2 := congrArg (fun r : X125 => r.2.1) h
      have h3 := congrArg (fun r : X125 => r.2.2) h
      dsimp only at h2 h3
      have hkey : ∀ a b c d : Fin 5, a + 3 * b = c + 1 + 3 * (d + 2) →
          a + 1 + 3 * b = c + 1 + 3 * (d + 2) → False := by
        intro a b c d; revert a b c d; decide
      exact hkey Cq.1 Cq.2 x0 y0 h2 h3
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)
  · constructor
    · intro h
      right
      refine ⟨trivial, ?_⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun r : X125 => r.2.1) h
      dsimp only at h1 h2
      have hy : y0 = Cq.2 - 2 := by
        have hkey : ∀ a b c : Fin 5, a + 3 * b = a + 3 * (c + 2) →
            c = b - 2 := by
          intro a b c; revert a b c; decide
        exact hkey Cq.1 Cq.2 y0 (by rw [← h1] at h2; exact h2)
      simp [h1, hy]
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        obtain ⟨h1, h2'⟩ := Prod.mk.injEq .. |>.mp h1
        have heq1 : ∀ a b : Fin 5, a + 3 * b = a + 3 * ((b - 2) + 2) := by
          intro a b; revert a b; decide
        have heq2 : ∀ a b : Fin 5,
            a + 2 + 3 * b = a + 2 + 3 * ((b - 2) + 2) := by
          intro a b; revert a b; decide
        rw [h1, h2']
        simp only [Prod.mk.injEq, 
          ]
        exact ⟨trivial, heq1 Cq.1 Cq.2, heq2 Cq.1 Cq.2⟩
  · constructor
    · intro h
      exfalso
      have h2 := congrArg (fun r : X125 => r.2.1) h
      have h3 := congrArg (fun r : X125 => r.2.2) h
      dsimp only at h2 h3
      have hkey : ∀ a b c d : Fin 5, a + 3 * b = c + 1 + 3 * (d + 2) →
          a + 2 + 3 * b = c + 1 + 3 * (d + 2) → False := by
        intro a b c d; revert a b c d; decide
      exact hkey Cq.1 Cq.2 x0 y0 h2 h3
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · simp at h

/-- The Z50 sum at a residual row collapses to at most one term. -/
lemma Z50_sum {φ : X125 → X125 → F} {θ : C → Y125 → F}
    {ξ η : Z100 → Z100 → F} (delta : Fin 3) (Cq : C) (phi : YIdx)
    (Q : C) :
    (∑ w ∈ I50, η w (Q, false, false) *
      Tphi (Tphase φ θ ξ) (rowOf delta Cq) phi w) =
      if delta = 2 then
        η ((Cq.1, Cq.2 - 2), false, true) (Q, false, false) *
          slicePhi ((Cq.1, Cq.2 - 2), false) phi
      else if delta = 0 then
        η ((Cq.1, Cq.2 - 2), true, false) (Q, false, false) *
          slicePhi ((Cq.1, Cq.2 - 2), true) phi
      else 0 := by
  unfold I50
  rw [Finset.sum_image (by
    intro a _ b _ h
    apply Prod.ext
    · exact congrArg (fun z : Z100 => z.1) h
    · exact congrArg (fun z : Z100 => z.2.1) h)]
  have hterm : ∀ D : C × Bool,
      η (D.1, D.2, !D.2) (Q, false, false) *
        Tphi (Tphase φ θ ξ) (rowOf delta Cq) phi (D.1, D.2, !D.2) =
        η (D.1, D.2, !D.2) (Q, false, false) *
          ((if rowOf delta Cq = sliceRow D then 1 else 0) *
            slicePhi D phi) := by
    intro D
    rw [slice_clean]
  rw [Finset.sum_congr rfl (fun D _ => hterm D)]
  have hdelta : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  rcases hdelta delta with rfl | rfl | rfl
  · rw [Finset.sum_eq_single ((Cq.1, Cq.2 - 2), true)]
    · simp only [Bool.not_true]
      have hrow : rowOf 0 Cq = sliceRow ((Cq.1, Cq.2 - 2), true) :=
        (rowOf_eq_sliceRow_iff 0 Cq _).mpr (Or.inl ⟨rfl, rfl⟩)
      simp [hrow]
    · intro D _ hD
      have hrow : rowOf 0 Cq ≠ sliceRow D := by
        intro hh
        rcases (rowOf_eq_sliceRow_iff 0 Cq D).mp hh with
          ⟨-, hDD⟩ | ⟨hcon, -⟩
        · exact hD hDD
        · exact absurd hcon (by decide)
      simp [hrow]
    · simp
  · apply Finset.sum_eq_zero
    intro D _
    have hrow : rowOf 1 Cq ≠ sliceRow D := by
      intro hh
      rcases (rowOf_eq_sliceRow_iff 1 Cq D).mp hh with
        ⟨hcon, -⟩ | ⟨hcon, -⟩ <;> exact absurd hcon (by decide)
    simp [hrow]
  · rw [Finset.sum_eq_single ((Cq.1, Cq.2 - 2), false)]
    · simp only [Bool.not_false]
      have hrow : rowOf 2 Cq = sliceRow ((Cq.1, Cq.2 - 2), false) :=
        (rowOf_eq_sliceRow_iff 2 Cq _).mpr (Or.inr ⟨rfl, rfl⟩)
      simp [hrow]
    · intro D _ hD
      have hrow : rowOf 2 Cq ≠ sliceRow D := by
        intro hh
        rcases (rowOf_eq_sliceRow_iff 2 Cq D).mp hh with
          ⟨hcon, -⟩ | ⟨-, hDD⟩
        · exact absurd hcon (by decide)
        · exact hD hDD
      simp [hrow]
    · simp

set_option maxHeartbeats 1000000 in
/-- `phi`-difference of `tCore` at a residual row on a `p1p1`
slice: the spike part of `cell` for `delta ∈ {0,2}`, and the
`delta = 1` difference itself (absorbed into `lamOf`). -/
lemma tCore_diff_row_Q (delta : Fin 3) (Cq : C) (phi : YIdx) (Q : C) :
    tCore (F := F) (rowOf delta Cq) (yOfPhi phi) (Q, false, false) -
      tCore (F := F) (rowOf delta Cq) (yBase phi) (Q, false, false) =
      if delta = 1 then
        tCore (F := F) (rowOf 1 Cq) (yOfPhi phi) (Q, false, false) -
          tCore (F := F) (rowOf 1 Cq) (yBase phi) (Q, false, false)
      else
        cell 0 0 delta Cq phi.1.1 phi.1.2.1 phi.1.2.2 Q -
          cell 0 0 delta Cq phi.1.1 0 0 Q := by
  obtain ⟨⟨s, ay, byv⟩, hphi⟩ := phi
  have hdelta : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  rcases hdelta delta with rfl | rfl | rfl
  · -- delta = 0
    by_cases hC : Cq = Q
    · rw [hC]
      unfold tCore rowOf Acond Bcond cell yOfPhi yBase
      dsimp only
      simp only [Bool.false_eq_true, ite_false, ite_true,
        show ¬((0 : Fin 3) = 1) by decide]
      have hne' : ∀ a : Fin 5, (a = a - 1) = False ∧
          (a = a + 1) = False ∧ (a + 1 = a + 2) = False ∧
          (a = a + 2) = False := by
        intro a; revert a; decide
      by_cases hs : s = Q.2 <;>
      by_cases hay : ay = Q.1 + 1 <;>
      by_cases h0 : (0 : Fin 5) = Q.1 + 1 <;>
      first
        | (rw [hs, hay]
           simp only [h0, hne', Pi.zero_apply, Prod.ext_iff,
             eq_self_iff_true, ite_true, ite_false, ite_self, and_true, true_and,
             false_and, and_false, mul_one, one_mul, mul_zero, zero_mul,
             add_zero, zero_add, sub_self, sub_zero, zero_sub] <;> ring)
        | (simp only [hs, hay, h0, hne', Pi.zero_apply, Prod.ext_iff,
             ite_true, ite_false, ite_self, and_true, 
             false_and, and_false, mul_one, mul_zero, 
             add_zero, zero_add, sub_self, sub_zero, zero_sub] <;> ring)
    · have hcell : cell (0 : C → C → F) 0 0 Cq s ay byv Q -
          cell (0 : C → C → F) 0 0 Cq s 0 0 Q = 0 := by
        unfold cell
        simp only [ite_true]
        simp [hC]
      simp only [show ¬((0 : Fin 3) = 1) by decide, ite_false]
      rw [hcell]
      unfold tCore rowOf Acond Bcond yOfPhi yBase
      dsimp only
      simp only [Bool.false_eq_true, ite_false, ite_true]
      by_cases hx : Cq.1 = Q.1
      · by_cases hs : s = Q.2
        · by_cases hu : Cq.1 + 1 + 3 * Cq.2 = Q.1 + 1 + 3 * Q.2
          · exfalso
            apply hC
            have hkey : ∀ a b c : Fin 5, a + 1 + 3 * b = a + 1 + 3 * c →
                b = c := by
              intro a b c; revert a b c; decide
            exact Prod.ext hx (hkey Cq.1 Cq.2 Q.2 (by
              rw [← hx] at hu; exact hu))
          · have hne' : ∀ a : Fin 5, (a - 1 = a) = False ∧
                (a - 1 = a + 1) = False ∧ (a + 1 = a + 2) = False ∧
                (a + 1 = a) = False ∧ (a + 1 = a - 1) = False ∧
                (a + 2 = a + 1) = False := by
              intro a; revert a; decide
            have hkey0 : ∀ a b c d : Fin 5,
                a + 1 + 3 * b = (c + 1 + 3 * d) - 1 →
                a + 1 + 3 * b = (c + 1 + 3 * d) + 1 → False := by
              intro a b c d; revert a b c d; decide
            by_cases hu1 : Cq.1 + 1 + 3 * Cq.2 =
                (Q.1 + 1 + 3 * Q.2) - 1
            · by_cases hu2 : Cq.1 + 1 + 3 * Cq.2 =
                  (Q.1 + 1 + 3 * Q.2) + 1
              · exact absurd hu2 (fun hh =>
                  hkey0 Cq.1 Cq.2 Q.1 Q.2 hu1 hh)
              · rw [hx] at hu hu1 hu2
                by_cases hay : ay = Q.1 + 1 <;>
                by_cases hby : byv = Q.1 + 2 <;>
                by_cases h0 : (0 : Fin 5) = Q.1 + 1 <;>
                by_cases h02 : (0 : Fin 5) = Q.1 + 2 <;>
                  simp only [hx, hs, hu1, hay, hby, h0, h02, hne',
                    ite_true, ite_false, and_true, 
                    and_false, mul_one, mul_zero, 
                    add_zero, sub_self] <;>
                  ring
            · by_cases hu2 : Cq.1 + 1 + 3 * Cq.2 =
                  (Q.1 + 1 + 3 * Q.2) + 1 <;>
              rw [hx] at hu hu1 hu2 <;>
              by_cases hay : ay = Q.1 + 1 <;>
              by_cases hby : byv = Q.1 + 2 <;>
              by_cases h0 : (0 : Fin 5) = Q.1 + 1 <;>
              by_cases h02 : (0 : Fin 5) = Q.1 + 2 <;>
                simp only [hx, hs, hu, hu1, hu2, hay, hby, h0, h02, hne',
                  ite_true, ite_false, and_true, 
                  and_false, mul_one, mul_zero, add_zero,
                  zero_add, sub_self] <;> ring
        · simp only [hx, hs, ite_false, 
            and_false, zero_mul, sub_self] <;>
            ring
      · simp only [hx, ite_false, 
          false_and, zero_mul, sub_self] <;>
          ring
  · simp only [ite_true]
  · -- delta = 2
    by_cases hC : Cq = Q
    · rw [hC]
      unfold tCore rowOf Acond Bcond cell yOfPhi yBase
      dsimp only
      simp only [Bool.false_eq_true, ite_false, ite_true,
        show ¬((2 : Fin 3) = 0) by decide,
        show ¬((2 : Fin 3) = 1) by decide]
      have heq1 : ∀ a b : Fin 5, a + 2 + 3 * b = a + 1 + 3 * b + 1 := by
        intro a b; revert a b; decide
      have heq2 : ∀ a b : Fin 5, a + 3 * b = a + 1 + 3 * b - 1 := by
        intro a b; revert a b; decide
      have hne' : ∀ a : Fin 5, (a = a - 1) = False ∧
          (a = a + 1) = False ∧ (a + 1 = a + 2) = False ∧
          (a = a + 2) = False := by
        intro a; revert a; decide
      have hne2' : ∀ a b : Fin 5, (a + 3 * b = a + 1 + 3 * b) = False ∧
          (a + 2 + 3 * b = a + 1 + 3 * b) = False ∧
          (a + 2 = a + 1) = False := by
        intro a b; revert a b; decide
      have heq1' : ∀ a b : Fin 5,
          (a + 2 + 3 * b = a + 1 + 3 * b + 1) = True ∧
          (a + 3 * b = a + 1 + 3 * b - 1) = True := by
        intro a b; revert a b; decide
      by_cases hs : s = Q.2 <;>
      by_cases hby : byv = Q.1 + 2 <;>
      by_cases h0 : (0 : Fin 5) = Q.1 + 2 <;>
      first
        | (rw [hs, hby]
           simp only [h0, heq1', hne', hne2', Pi.zero_apply,
             Prod.ext_iff, ite_true, ite_false, ite_self, and_true,
             true_and, false_and, and_false, sub_self, sub_zero, zero_sub,
             mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add,
             eq_self_iff_true] <;> ring)
        | (simp only [hs, hby, h0, heq1', hne', hne2', Pi.zero_apply,
             Prod.ext_iff, ite_true, ite_false, ite_self, and_true,
             false_and, and_false, sub_self, sub_zero, zero_sub,
             mul_one, mul_zero, add_zero, zero_add,
             ] <;> ring)
    · have hcell : cell (0 : C → C → F) 0 2 Cq s ay byv Q -
          cell (0 : C → C → F) 0 2 Cq s 0 0 Q = 0 := by
        show ((if Cq = Q ∧ s = Q.2 ∧ byv = Q.1 + 2 then (1 : F) else 0) +
            (if Cq = (ay - 1, s + 2) then (0 : C → C → F) (ay - 1, s) Q
             else 0)) -
          ((if Cq = Q ∧ s = Q.2 ∧ (0 : Fin 5) = Q.1 + 2 then (1 : F)
            else 0) +
            (if Cq = (0 - 1, s + 2) then (0 : C → C → F) (0 - 1, s) Q
             else 0)) = 0
        simp only [hC, false_and, ite_false, Pi.zero_apply, ite_self,
          sub_self, add_zero]
      simp only [show ¬((2 : Fin 3) = 1) by decide, ite_false]
      rw [hcell]
      unfold tCore rowOf Acond Bcond yOfPhi yBase
      simp only [Bool.false_eq_true, ite_false, 
        show ¬((2 : Fin 3) = 0) by decide,
        show ¬((2 : Fin 3) = 1) by decide]
      by_cases hx : Cq.1 = Q.1
      · by_cases hs : s = Q.2
        · by_cases hu : Cq.1 + 1 + 3 * Cq.2 = Q.1 + 1 + 3 * Q.2
          · exfalso
            apply hC
            have hkey : ∀ a b c : Fin 5, a + 1 + 3 * b = a + 1 + 3 * c →
                b = c := by
              intro a b c; revert a b c; decide
            exact Prod.ext hx (hkey Cq.1 Cq.2 Q.2 (by
              rw [← hx] at hu; exact hu))
          · have hne' : ∀ a : Fin 5, (a - 1 = a) = False ∧
                (a - 1 = a + 1) = False ∧ (a + 1 = a + 2) = False ∧
                (a + 1 = a) = False ∧ (a + 1 = a - 1) = False ∧
                (a + 2 = a + 1) = False ∧ (a = a + 1) = False ∧
                (a = a + 2) = False := by
              intro a; revert a; decide
            have hkey3 : ∀ a b c d : Fin 5, a = c →
                ¬a + 1 + 3 * b = c + 1 + 3 * d →
                (a + 3 * b = c + 1 + 3 * d - 1 ∨
                  a + 3 * b = c + 1 + 3 * d) →
                (a + 2 + 3 * b = c + 1 + 3 * d + 1 ∨
                  a + 2 + 3 * b = c + 1 + 3 * d) → False := by
              intro a b c d; revert a b c d; decide
            have hkey2 : ∀ a b c d : Fin 5, a = c →
                a + 3 * b = (c + 1 + 3 * d) - 1 →
                a + 2 + 3 * b = (c + 1 + 3 * d) + 1 →
                a + 1 + 3 * b = c + 1 + 3 * d := by
              intro a b c d; revert a b c d; decide
            by_cases hu1 : Cq.1 + 3 * Cq.2 =
                (Q.1 + 1 + 3 * Q.2) - 1 <;>
            by_cases hu2 : Cq.1 + 2 + 3 * Cq.2 =
                (Q.1 + 1 + 3 * Q.2) + 1 <;>
            by_cases hA2 : Cq.1 + 3 * Cq.2 = Q.1 + 1 + 3 * Q.2 <;>
            by_cases hB1 : Cq.1 + 2 + 3 * Cq.2 = Q.1 + 1 + 3 * Q.2 <;>
              rw [hx] at hu hu1 hu2 hA2 hB1 <;>
              simp only [hx, hs, hu1, hu2, hA2, hB1,
                ite_true, ite_false, and_true, true_and, false_and,
                one_mul, mul_zero, zero_mul, add_zero,
                sub_self] <;> ring
            all_goals
              first
                | (exfalso
                   exact hu (hkey2 Q.1 Cq.2 Q.1 Q.2 rfl hu1 hu2))
                | (by_cases hay : ay = Q.1 + 1 <;>
                   by_cases hby : byv = Q.1 + 2 <;>
                   by_cases h0 : (0 : Fin 5) = Q.1 + 1 <;>
                   by_cases h02 : (0 : Fin 5) = Q.1 + 2 <;>
                     simp only [hay, hby, h0, h02, hne', ite_true, ite_false,
                       and_true, and_false, mul_one,
                       mul_zero, add_zero, zero_add,
                       sub_self, sub_zero, zero_sub])
            all_goals
              first
                | (exfalso
                   exact hkey3 Q.1 Cq.2 Q.1 Q.2 rfl hu (Or.inl hu1)
                     (Or.inl hu2))
                | (exfalso
                   exact hkey3 Q.1 Cq.2 Q.1 Q.2 rfl hu (Or.inl hu1)
                     (Or.inr hB1))
                | (exfalso
                   exact hkey3 Q.1 Cq.2 Q.1 Q.2 rfl hu (Or.inr hA2)
                     (Or.inl hu2))
                | (exfalso
                   exact hkey3 Q.1 Cq.2 Q.1 Q.2 rfl hu (Or.inr hA2)
                     (Or.inr hB1))
                | (exfalso
                   exact hphi.1 (by
                     rw [hby, hay]
                     have heq : ∀ a : Fin 5, a + 2 = a + 1 + 1 := by decide
                     exact heq Q.1))
                | ring
        · simp only [hx, hs, ite_false, 
            and_false, zero_mul, sub_self] <;>
            ring
      · simp only [hx, ite_false, 
          false_and, zero_mul, sub_self] <;>
          ring


/-- **Landing.** The fully eliminated tensor, restricted to residual
rows `(delta, C)`, `phi` basis and `p1p1` slices `Q`, is exactly
the bridge family `T3 (muOf η) (nuOf η) (lamOf θ)`. -/
lemma landing {φ : X125 → X125 → F} {θ : C → Y125 → F}
    {ξ η : Z100 → Z100 → F} (delta : Fin 3) (Cq : C) (phi : YIdx)
    (Q : C) :
    Tphi (Tphase φ θ ξ) (rowOf delta Cq) phi (Q, false, false) -
      ∑ w ∈ I50, η w (Q, false, false) *
        Tphi (Tphase φ θ ξ) (rowOf delta Cq) phi w =
      T3 (muOf η) (nuOf η) (lamOf θ) (delta, Cq) phi Q := by
  rw [Tphi_Tphase, Z50_sum]
  have hX : (∑ i ∈ IX, φ i (rowOf delta Cq) *
      (tCore i (yOfPhi phi) (Q, false, false) -
        tCore i (yBase phi) (Q, false, false))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [tCore_eq_zero_of_mem_IX hi rfl,
      tCore_eq_zero_of_mem_IX hi rfl, sub_zero, mul_zero]
  have hI22 : (∑ w ∈ I22, ξ w (Q, false, false) *
      ((tCore (rowOf delta Cq) (yOfPhi phi) w -
          tCore (rowOf delta Cq) (yBase phi) w) -
        ∑ i ∈ IX, φ i (rowOf delta Cq) *
          (tCore i (yOfPhi phi) w - tCore i (yBase phi) w) -
        ∑ k ∈ Finset.univ, (θ k (yOfPhi phi) - θ k (yBase phi)) *
          (Udiag k (rowOf delta Cq) * Vp1p1 k w))) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    rw [T2diff_eq_zero _ phi hw, mul_zero]
  have hY : (∑ k ∈ Finset.univ, (θ k (yOfPhi phi) - θ k (yBase phi)) *
      (Udiag k (rowOf delta Cq) * Vp1p1 k (Q, false, false))) =
      if delta = 1 ∧ Cq = (Q.1, Q.2 + 2) then
        θ Q (yOfPhi phi) - θ Q (yBase phi)
      else 0 := by
    rw [Finset.sum_eq_single Q]
    · have hV : Vp1p1 (F := F) Q (Q, false, false) = 1 := by
        unfold Vp1p1
        simp
      rw [hV, Udiag_rowOf]
      by_cases h : delta = 1 ∧ Cq = (Q.1, Q.2 + 2) <;> simp [h]
    · intro k _ hkQ
      have hV : Vp1p1 (F := F) k (Q, false, false) = 0 := by
        unfold Vp1p1
        rw [ite_eq_right]
        simp [Ne.symm hkQ]
      rw [hV, mul_zero, mul_zero]
    · simp
  rw [hX, hI22, hY, tCore_diff_row_Q]
  obtain ⟨⟨s, ay, byv⟩, hphi⟩ := phi
  have hdelta : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  rcases hdelta delta with rfl | rfl | rfl
  · -- delta = 0: spike + nu
    simp only [ite_false, ite_true,
      show ¬((0 : Fin 3) = 1) by decide,
      show ¬((0 : Fin 3) = 2) by decide, 
      false_and]
    unfold T3 cell lamOf muOf nuOf slicePhi
    dsimp only
    simp only [ite_true]
    have hcond1 : (Cq = (byv - 2, s + 2)) ↔
        (s = Cq.2 - 2 ∧ byv = Cq.1 + 2) := by
      have hkey : ∀ a b s byv : Fin 5,
          (a, b) = (byv - 2, s + 2) ↔ (s = b - 2 ∧ byv = a + 2) := by
        intro a b s byv; revert a b s byv; decide
      exact hkey Cq.1 Cq.2 s byv
    have hcond2 : (Cq = (-2, s + 2)) ↔
        (s = Cq.2 - 2 ∧ (0 : Fin 5) = Cq.1 + 2) := by
      have hkey : ∀ a b s : Fin 5,
          (a, b) = (-2, s + 2) ↔ (s = b - 2 ∧ (0 : Fin 5) = a + 2) := by
        intro a b s; revert a b s; decide
      exact hkey Cq.1 Cq.2 s
    have h0cond : ((0 : Fin 5) = Cq.1 + 2) ↔ Cq.1 = -2 := by
      have hkey : ∀ a : Fin 5, ((0 : Fin 5) = a + 2) ↔ a = -2 := by
        intro a; revert a; decide
      exact hkey Cq.1
    have hiff : ∀ b : Fin 5, (-2 = b - 2) ↔ b = 0 := by
      intro b; revert b; decide
    have hiff2 : ∀ a b : Fin 5, (a = b - 2) ↔ b = a + 2 := by
      intro a b; revert a b; decide
    have hiff3 : ∀ a b : Fin 5, (a = b + 2) ↔ b = a - 2 := by
      intro a b; revert a b; decide
    by_cases hs : s = Cq.2 - 2 <;>
    by_cases hby : byv = Cq.1 + 2 <;>
    by_cases hCq1 : Cq.1 = -2 <;>
    by_cases hby0 : byv = 0 <;>
      simp [hs, hby, hCq1, hby0, hcond1, hcond2, Prod.ext_iff, h0cond,
        hiff, hiff2, hiff3] <;>
      first | ring | simp_all
  · -- delta = 1: lambda
    simp only [ite_true, ite_false,
      show ¬((1 : Fin 3) = 2) by decide,
      show ¬((1 : Fin 3) = 0) by decide, true_and]
    unfold T3 cell lamOf
    dsimp only
    simp only [ite_true]
    by_cases h : Cq = (Q.1, Q.2 + 2) <;> first | (simp [h]; ring) | simp [h]
  · -- delta = 2: spike + mu
    simp only [ite_false, ite_true,
      show ¬((2 : Fin 3) = 1) by decide,
      show ¬((2 : Fin 3) = 0) by decide, 
      false_and]
    unfold T3 cell lamOf muOf nuOf slicePhi
    dsimp only
    simp only [Bool.false_eq_true, ite_false, ite_true]
    have hcond1 : (Cq = (ay - 1, s + 2)) ↔
        (s = Cq.2 - 2 ∧ ay = Cq.1 + 1) := by
      have hkey : ∀ a b s ay : Fin 5,
          (a, b) = (ay - 1, s + 2) ↔ (s = b - 2 ∧ ay = a + 1) := by
        intro a b s ay; revert a b s ay; decide
      exact hkey Cq.1 Cq.2 s ay
    have hcond2 : (Cq = (-1, s + 2)) ↔
        (s = Cq.2 - 2 ∧ (0 : Fin 5) = Cq.1 + 1) := by
      have hkey : ∀ a b s : Fin 5,
          (a, b) = (-1, s + 2) ↔ (s = b - 2 ∧ (0 : Fin 5) = a + 1) := by
        intro a b s; revert a b s; decide
      exact hkey Cq.1 Cq.2 s
    have h0cond : ((0 : Fin 5) = Cq.1 + 1) ↔ Cq.1 = -1 := by
      have hkey : ∀ a : Fin 5, ((0 : Fin 5) = a + 1) ↔ a = -1 := by
        intro a; revert a; decide
      exact hkey Cq.1
    have hiff : ∀ b : Fin 5, (-1 = b - 1) ↔ b = 0 := by
      intro b; revert b; decide
    have hiff2 : ∀ a b : Fin 5, (a = b - 1) ↔ b = a + 1 := by
      intro a b; revert a b; decide
    have hiff3 : ∀ a b : Fin 5, (a = b + 2) ↔ b = a - 2 := by
      intro a b; revert a b; decide
    by_cases hs : s = Cq.2 - 2 <;>
    by_cases hay : ay = Cq.1 + 1 <;>
    by_cases hCq1 : Cq.1 = -1 <;>
    by_cases hay0 : ay = 0 <;>
      simp [hs, hay, hCq1, hay0, hcond1, hcond2, Prod.ext_iff, h0cond,
        hiff, hiff2, hiff3] <;>
      first | ring | simp_all

/-- **Elimination theorem.** `CP(tCore) ≥ 196` over every field:
150 eliminations land in `T3(mu,nu,lambda)`, which has CP rank
at least 46 by the bridge theorem. -/
theorem cp_tCore_ge_196 {r : ℕ} (h : CPle (tCore (F := F)) r) :
    196 ≤ r := by
  obtain ⟨φ, s1, hs1, h1⟩ := elim_X h
  obtain ⟨θ, s2, hs2, h2⟩ := elim_Y h1
  obtain ⟨ξ, s3, hs3, h3⟩ := elim_Z22 h2
  have h3' : CPle (Tphase φ θ ξ) s3 := h3
  obtain ⟨η, s5, hs5, h5⟩ := elim_Z50 (cp_Tphi h3')
  have hT3 : CPle (fun x phi Q =>
      T3 (muOf η) (nuOf η) (lamOf θ) x phi Q) s5 := by
    apply CPle.congr _ (h5.restrict
      (fun p : Fin 3 × C => rowOf p.1 p.2) id
      (fun Q : C => (Q, false, false)))
    intro x phi Q
    obtain ⟨delta, Cq⟩ := x
    exact landing delta Cq phi Q
  obtain ⟨a, b, c, hT3'⟩ := hT3
  have h46 : 46 ≤ s5 := cp_ge_46 (muOf η) (nuOf η) (lamOf θ)
    ⟨a, b, c, hT3'⟩
  omega

/-- `CP(Wpair restricted to d12Of) ≥ 196` over every field. -/
theorem cp_Wpair_restriction_ge_196 {r : ℕ}
    (h : CPle (fun (X : X125) (Y : Y125) (Z : Z100) => Wpair F X Y
      (0, -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).1,
        -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).2)) r) :
    196 ≤ r :=
  cp_tCore_ge_196 (CPle.congr (fun X Y Z => (tCore_eq_Wpair X Y Z).symm) h)

end Keccak196Elim

/-! ## Lower bound 196 over every nontrivial commutative ring -/

lemma lower196_field {F : Type*} [Field F] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → F)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → F)
    (hcp : ∀ X Y Z, Wpair F X Y Z = ∑ t, f t X * g t Y * h t Z) :
    196 ≤ r :=
  Keccak196Elim.cp_Wpair_restriction_ge_196
    ⟨f, g, fun t Z => h t (0, -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).1,
        -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).2),
      fun X Y Z => hcp X Y (0, -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).1,
        -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).2)⟩

lemma lower196 {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → R)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → R)
    (hcp : ∀ X Y Z, Wpair R X Y Z = ∑ t, f t X * g t Y * h t Z) :
    196 ≤ r := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  letI := hM
  letI := Ideal.Quotient.field M
  set φ := Ideal.Quotient.mk M with hφ
  refine lower196_field (fun t X => φ (f t X)) (fun t Y => φ (g t Y))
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
    ∃ n, 196 ≤ n ∧ n ≤ 225 ∧ ∀ r,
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
    exact lower196 f g h hcp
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
`n` with `196 ≤ n ≤ 225`, sharpening the previously merged paired
frontier `[195, 225]`, and the same minimum governs the terminal
extension `K` that sums both input depths against two independent
weight vectors, the paired evaluator form used by Keccak GKR layer
reductions.  The lower bound restricts `W` to the 100 depth-offset
pairs `d12Of x0 y0 b1 b2`; 150 narrow pivot substitutions
(50 + 25 + 25 + 50 by mode) eliminate into the residual family
`T3(mu, nu, lambda)` (75 x 95 x 25), whose Koszul-Z flattening has
rank at least 1081 (restricted kernel at most 119 for all
parameters) while each separable term contributes at most 24, so
the residual needs at least 46 terms and `W` at least
`150 + 46 = 196` over every field, hence over every nontrivial
commutative ring by reduction modulo a maximal ideal.  The upper
end 225 is the paired three-tap construction.  The exact minimum
inside `[196, 225]` remains open. -/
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
      ∃ n, 196 ≤ n ∧ n ≤ 225 ∧ ∀ r, (cp W r ↔ n ≤ r) ∧ (cp K r ↔ n ≤ r)) := by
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
