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
# Keccak197 core lemma: p=2 restricted Koszul-Z kernel dimension at most 1060

Formalisation of the uniform kernel bound of
`research/keccak-197-lemma-2026-12-28-malam/child-alt2/LAPORAN.md` §1–§4
(which proves `≤ 1057`; the formal bound here is `≤ 1060`, still below the
`1103` threshold needed for `13800 ≤ 1060 + 276 * r` to force `r ≥ 47`).

Setup: slices `C = Fin 5 × Fin 5`, parameters `mu nu : C → C → F` arbitrary,
and a pair `w = (alpha, beta)` of functions `C → C → C → F`, antisymmetric in
the first two arguments and vanishing when the third argument equals one of
the first two or the first two coincide.  The kernel hypothesis is the full
constancy of the two spike functions: for every sector `s` and distinct
`P Q R`, the functions `x ↦ Ft mu w s P Q R x` and `x ↦ Gt nu w s P Q R x`
are constant, where (with `l = s + 2`)

  `Ft = beta Q R (x,l) mu (x,s) P - beta P R (x,l) mu (x,s) Q
        + beta P Q (x,l) mu (x,s) R + spike_alpha`,
  `spike_alpha = [(x,s)=P] alpha Q R (x,s) - [(x,s)=Q] alpha P R (x,s)
        + [(x,s)=R] alpha P Q (x,s)`,

and `Gt` is the same with `alpha/beta` and `mu/nu` swapped.  On valid points
`(x,s) ∉ {P,Q,R}` the spike vanishes and `Ft` is the `F_U(x)` of the report
for `U = {P,Q,R}`; on invalid points constancy expresses the next level
`alpha^s` through `beta^(s+2)` (the report's `Phi`).

Proof by the report's three cases on the ten blocks `(mu,s)`, `(nu,s)`,
where a row `x` of a block is *deviating* if `mu (x,s) R ≠ 0` for some
`R ≠ (x,s)`:

* some block has two deviating rows: selected constancy equations at a fixed
  reference point outside the two rows determine `≥ 408` pivot coordinates
  of the level `beta^(s+2)` (1380 coordinates) from the others, so the
  kernel injects into the remaining `≤ 972` coordinates (report §2, with
  the reference point fixed in advance and a union bound for the pivot
  count, instead of the report's good/bad analysis);
* some block has exactly one deviating row `x0`: then `K_U = 0` for that
  node, the next level `alpha^s` decomposes into five blocks, the four
  diagonal blocks are supported on `253` coordinates each, and the `x0`
  block factors through the kernel of the selected equations
  `F_U(x0) = 0`, of dimension `≤ 276 - 228 = 48`; total `≤ 1060`
  (report §3);
* every block is diagonal: three propagation steps show the level
  `alpha^1` is supported on `5 * 210 = 1050` coordinates (report §4).

Projection of the kernel to any single level is injective by the 10-node
propagation cycle (report §1).  The `nu` cases follow from the `mu` cases
by the symmetry swapping the two components.
-/

namespace Keccak197Core

/-- Slice index set `C = F₅²`. -/
abbrev C : Type := Fin 5 × Fin 5

/-- Lexicographic order on slices, via the numeric code `5 * x + y`
(`C` has no linear order instance). -/
def PairLT (P Q : C) : Prop := P.1.val * 5 + P.2.val < Q.1.val * 5 + Q.2.val

instance (P Q : C) : Decidable (PairLT P Q) := by
  unfold PairLT
  infer_instance

lemma pairLT_trichotomy (P Q : C) : PairLT P Q ∨ P = Q ∨ PairLT Q P := by
  rcases lt_trichotomy (P.1.val * 5 + P.2.val) (Q.1.val * 5 + Q.2.val) with
    h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    have h1 : P.1.val = Q.1.val := by
      have := P.1.isLt; have := P.2.isLt; have := Q.1.isLt; have := Q.2.isLt
      omega
    have h2 : P.2.val = Q.2.val := by
      have := P.1.isLt; have := P.2.isLt; have := Q.1.isLt; have := Q.2.isLt
      omega
    apply Prod.ext
    · exact Fin.ext h1
    · exact Fin.ext h2
  · exact Or.inr (Or.inr h)

lemma pairLT_ne {P Q : C} (h : PairLT P Q) : P ≠ Q := by
  intro heq
  subst heq
  exact lt_irrefl _ h

lemma pairLT_asymm {P Q : C} (h : PairLT Q P) : ¬PairLT P Q :=
  fun h' => lt_asymm h h'

variable {F : Type*} [Field F]

/-- Ambient space of pairs `(alpha, beta)`, each a function of a pair of
slices and a third slice. -/
abbrev W2 (F : Type*) : Type _ := (C → C → C → F) × (C → C → C → F)

/-- The `mu`-spike function `Ft` (sector `s`, ordered triple `P Q R`). -/
def Ft (mu : C → C → F) (w : W2 F) (s : Fin 5) (P Q R : C) (x : Fin 5) : F :=
  w.2 Q R (x, s + 2) * mu (x, s) P - w.2 P R (x, s + 2) * mu (x, s) Q +
    w.2 P Q (x, s + 2) * mu (x, s) R +
    ((if (x, s) = P then w.1 Q R (x, s) else 0) -
      (if (x, s) = Q then w.1 P R (x, s) else 0) +
      (if (x, s) = R then w.1 P Q (x, s) else 0))

/-- The `nu`-spike function `Gt`. -/
def Gt (nu : C → C → F) (w : W2 F) (s : Fin 5) (P Q R : C) (x : Fin 5) : F :=
  w.1 Q R (x, s + 2) * nu (x, s) P - w.1 P R (x, s + 2) * nu (x, s) Q +
    w.1 P Q (x, s + 2) * nu (x, s) R +
    ((if (x, s) = P then w.2 Q R (x, s) else 0) -
      (if (x, s) = Q then w.2 P R (x, s) else 0) +
      (if (x, s) = R then w.2 P Q (x, s) else 0))

/-- Kernel predicate: antisymmetry, diagonal vanishing, and constancy of
the spike functions in every sector. -/
def IsKer2 (mu nu : C → C → F) (w : W2 F) : Prop :=
  (∀ P Q T, w.1 P Q T = -w.1 Q P T) ∧
  (∀ P Q T, w.2 P Q T = -w.2 Q P T) ∧
  (∀ P T, w.1 P P T = 0) ∧
  (∀ P T, w.2 P P T = 0) ∧
  (∀ P Q, w.1 P Q P = 0 ∧ w.1 P Q Q = 0) ∧
  (∀ P Q, w.2 P Q P = 0 ∧ w.2 P Q Q = 0) ∧
  ∀ s P Q R, P ≠ Q → P ≠ R → Q ≠ R →
    (∀ x x', Ft mu w s P Q R x = Ft mu w s P Q R x') ∧
    (∀ x x', Gt nu w s P Q R x = Gt nu w s P Q R x')

lemma Ft_add (mu : C → C → F) (w w' : W2 F) (s : Fin 5) (P Q R : C)
    (x : Fin 5) : Ft mu (w + w') s P Q R x = Ft mu w s P Q R x + Ft mu w' s P Q R x := by
  simp only [Ft, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  split_ifs <;> ring

lemma Ft_smul (mu : C → C → F) (r : F) (w : W2 F) (s : Fin 5) (P Q R : C)
    (x : Fin 5) : Ft mu (r • w) s P Q R x = r * Ft mu w s P Q R x := by
  simp only [Ft, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma Gt_add (nu : C → C → F) (w w' : W2 F) (s : Fin 5) (P Q R : C)
    (x : Fin 5) : Gt nu (w + w') s P Q R x = Gt nu w s P Q R x + Gt nu w' s P Q R x := by
  simp only [Gt, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  split_ifs <;> ring

lemma Gt_smul (nu : C → C → F) (r : F) (w : W2 F) (s : Fin 5) (P Q R : C)
    (x : Fin 5) : Gt nu (r • w) s P Q R x = r * Gt nu w s P Q R x := by
  simp only [Gt, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The p=2 restricted kernel as a submodule of the ambient pair space. -/
def K2 (mu nu : C → C → F) : Submodule F (W2 F) where
  carrier := {w | IsKer2 mu nu w}
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
    refine ⟨fun P Q T => ?_, fun P Q T => ?_, fun P T => ?_, fun P T => ?_,
      fun P Q => ⟨?_, ?_⟩, fun P Q => ⟨?_, ?_⟩, fun s P Q R h1 h2 h3 => ⟨?_, ?_⟩⟩
    · simp only [Prod.fst_add, Pi.add_apply]
      rw [ha1 P Q T, hb1 P Q T]
      ring
    · simp only [Prod.snd_add, Pi.add_apply]
      rw [ha2 P Q T, hb2 P Q T]
      ring
    · simp [ha3, hb3]
    · simp [ha4, hb4]
    · simp [(ha5 P Q).1, (hb5 P Q).1]
    · simp [(ha5 P Q).2, (hb5 P Q).2]
    · simp [(ha6 P Q).1, (hb6 P Q).1]
    · simp [(ha6 P Q).2, (hb6 P Q).2]
    · intro x x'
      rw [Ft_add, Ft_add, (ha7 s P Q R h1 h2 h3).1 x x', (hb7 s P Q R h1 h2 h3).1 x x']
    · intro x x'
      rw [Gt_add, Gt_add, (ha7 s P Q R h1 h2 h3).2 x x', (hb7 s P Q R h1 h2 h3).2 x x']
  smul_mem' := by
    rintro r a ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
    refine ⟨fun P Q T => ?_, fun P Q T => ?_, fun P T => ?_, fun P T => ?_,
      fun P Q => ⟨?_, ?_⟩, fun P Q => ⟨?_, ?_⟩, fun s P Q R h1 h2 h3 => ⟨?_, ?_⟩⟩
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      rw [ha1 P Q T]
      ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [ha2 P Q T]
      ring
    · simp [ha3]
    · simp [ha4]
    · simp [(ha5 P Q).1]
    · simp [(ha5 P Q).2]
    · simp [(ha6 P Q).1]
    · simp [(ha6 P Q).2]
    · intro x x'
      rw [Ft_smul, Ft_smul, (ha7 s P Q R h1 h2 h3).1 x x']
    · intro x x'
      rw [Gt_smul, Gt_smul, (ha7 s P Q R h1 h2 h3).2 x x']
  zero_mem' := by
    refine ⟨fun P Q T => ?_, fun P Q T => ?_, fun P T => ?_, fun P T => ?_,
      fun P Q => ⟨?_, ?_⟩, fun P Q => ⟨?_, ?_⟩, fun s P Q R h1 h2 h3 => ⟨?_, ?_⟩⟩ <;>
      simp [Ft, Gt]

/-- Symmetry: swapping the components exchanges the `mu` and `nu` roles. -/
lemma isKer2_swap {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w) :
    IsKer2 nu mu (w.2, w.1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  refine ⟨h2, h1, h4, h3, h6, h5, fun s P Q R a b c => ⟨?_, ?_⟩⟩
  · intro x x'
    exact (h7 s P Q R a b c).2 x x'
  · intro x x'
    exact (h7 s P Q R a b c).1 x x'

/-- The swap as a linear equivalence of kernels. -/
def swapEquiv (mu nu : C → C → F) : K2 mu nu ≃ₗ[F] K2 nu mu where
  toFun w := ⟨(w.1.2, w.1.1), isKer2_swap w.2⟩
  map_add' w w' := by
    apply Subtype.ext
    apply Prod.ext <;> funext P Q T <;> simp
  map_smul' r w := by
    apply Subtype.ext
    apply Prod.ext <;> funext P Q T <;> simp [smul_eq_mul]
  invFun w := ⟨(w.1.2, w.1.1), isKer2_swap w.2⟩
  left_inv w := by
    apply Subtype.ext
    apply Prod.ext <;> rfl
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext <;> rfl

lemma finrank_K2_swap (mu nu : C → C → F) :
    Module.finrank F (K2 mu nu) = Module.finrank F (K2 nu mu) :=
  LinearEquiv.finrank_eq (swapEquiv mu nu)

/-- A row `x` of the block `(mu, s)` is deviating if it has a nonzero
entry off the diagonal slice `(x, s)`. -/
def Dev (mu : C → C → F) (s x : Fin 5) : Prop :=
  ∃ R, R ≠ (x, s) ∧ mu (x, s) R ≠ 0

lemma exists_z_ne (s x0 : Fin 5) (P Q R : C) :
    ∃ z : Fin 5, z ≠ x0 ∧ (z, s) ≠ P ∧ (z, s) ≠ Q ∧ (z, s) ≠ R := by
  by_contra hcon
  have hall : ∀ z : Fin 5, z = x0 ∨ (z, s) = P ∨ (z, s) = Q ∨ (z, s) = R := by
    intro z
    rcases eq_or_ne z x0 with h | h
    · exact Or.inl h
    rcases eq_or_ne (z, s) P with hP | hP
    · exact Or.inr (Or.inl hP)
    rcases eq_or_ne (z, s) Q with hQ | hQ
    · exact Or.inr (Or.inr (Or.inl hQ))
    rcases eq_or_ne (z, s) R with hR | hR
    · exact Or.inr (Or.inr (Or.inr hR))
    · exact absurd ⟨z, h, hP, hQ, hR⟩ hcon
  have hsub : (Finset.univ : Finset (Fin 5)) ⊆ {x0, P.1, Q.1, R.1} := by
    intro z _
    rcases hall z with h | h | h | h
    · simp [h]
    · have hz : z = P.1 := congrArg Prod.fst h
      simp [hz]
    · have hz : z = Q.1 := congrArg Prod.fst h
      simp [hz]
    · have hz : z = R.1 := congrArg Prod.fst h
      simp [hz]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ] at hcard
  simp only [Fintype.card_fin] at hcard
  have hle : ({x0, P.1, Q.1, R.1} : Finset (Fin 5)).card ≤ 4 := by
    have h1 := Finset.card_insert_le x0 ({P.1, Q.1, R.1} : Finset (Fin 5))
    have h2 := Finset.card_insert_le P.1 ({Q.1, R.1} : Finset (Fin 5))
    have h3 := Finset.card_insert_le Q.1 ({R.1} : Finset (Fin 5))
    simp at h3
    omega
  omega

lemma exists_ne_ne_fin5 (a b : Fin 5) : ∃ x : Fin 5, x ≠ a ∧ x ≠ b := by
  revert a b
  decide

/-! ## Generic dimension lemmas -/

/-- Restriction of a coordinate map to the complement of a pivot set. -/
def restrictCompl {ι M : Type*} [DecidableEq ι] [Fintype ι] [AddCommGroup M] [Module F M]
    (Ψ : M →ₗ[F] (ι → F)) (P : Finset ι) : M →ₗ[F] ({i : ι // i ∈ Pᶜ} → F) where
  toFun w i := Ψ w i.1
  map_add' w w' := by funext i; simp
  map_smul' r w := by funext i; simp

/-- If pivot coordinates of an injective coordinate map are determined by
the non-pivot coordinates, the domain injects into the non-pivot
coordinates. -/
lemma finrank_le_card_sub_of_determine {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module F M] (Ψ : M →ₗ[F] (ι → F))
    (hΨ : Function.Injective Ψ) (P : Finset ι)
    (hdet : ∀ w : M, (∀ i ∉ P, Ψ w i = 0) → ∀ i ∈ P, Ψ w i = 0) :
    Module.finrank F M ≤ Fintype.card ι - P.card := by
  have hΦ : Function.Injective (restrictCompl Ψ P) := by
    intro w w' h
    have hsub : restrictCompl Ψ P (w - w') = 0 := by rw [map_sub, h, sub_self]
    have hnon : ∀ i ∉ P, Ψ (w - w') i = 0 := by
      intro i hi
      have := congrFun hsub ⟨i, Finset.mem_compl.mpr hi⟩
      simpa [restrictCompl] using this
    have hall : Ψ (w - w') = 0 := by
      funext i
      by_cases hi : i ∈ P
      · exact hdet (w - w') hnon i hi
      · exact hnon i hi
    have hzero : w - w' = 0 := by
      have h0 : Ψ (w - w') = Ψ 0 := by rw [hall, map_zero]
      exact hΨ h0
    exact sub_eq_zero.mp hzero
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := restrictCompl Ψ P) hΦ
  rw [Module.finrank_fintype_fun_eq_card] at hle
  have hcard : Fintype.card {i : ι // i ∈ Pᶜ} = Fintype.card ι - P.card := by
    rw [Fintype.card_coe, Finset.card_compl]
  rwa [hcard] at hle

/-- Restriction of a range element to supporting coordinates. -/
def restrictSupport {ι M : Type*} [AddCommGroup M] [Module F M]
    (Ψ : M →ₗ[F] (ι → F)) (cond : ι → Prop) :
    (LinearMap.range Ψ) →ₗ[F] ({i : ι // cond i} → F) where
  toFun v i := v.1 i.1
  map_add' v v' := by funext i; simp
  map_smul' r v := by funext i; simp

/-- If the range of a coordinate map is supported on a subtype of
coordinates, its dimension is at most the number of supporting
coordinates. -/
lemma finrank_range_le_card_support {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module F M] (Ψ : M →ₗ[F] (ι → F))
    (cond : ι → Prop) [DecidablePred cond]
    (hsupp : ∀ w i, ¬cond i → Ψ w i = 0) :
    Module.finrank F (LinearMap.range Ψ) ≤ Fintype.card {i : ι // cond i} := by
  have hΦ : Function.Injective (restrictSupport Ψ cond) := by
    intro v v' h
    obtain ⟨w, hw⟩ := v.2
    obtain ⟨w', hw'⟩ := v'.2
    apply Subtype.ext
    funext i
    by_cases hi : cond i
    · have := congrFun h ⟨i, hi⟩
      simpa [restrictSupport] using this
    · have h1 : v.1 i = 0 := by rw [← hw]; exact hsupp w i hi
      have h2 : v'.1 i = 0 := by rw [← hw']; exact hsupp w' i hi
      rw [h1, h2]
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := restrictSupport Ψ cond) hΦ
  rwa [Module.finrank_fintype_fun_eq_card] at hle

/-- The map into the product of component ranges. -/
def rangePiMap {ι : Fin 5 → Type*} {M : Type*}
    [AddCommGroup M] [Module F M] (Ψ : M →ₗ[F] (∀ x, ι x → F)) :
    M →ₗ[F] (∀ x, LinearMap.range ((LinearMap.proj x).comp Ψ)) where
  toFun w x := ⟨Ψ w x, ⟨w, rfl⟩⟩
  map_add' w w' := by
    funext x
    apply Subtype.ext
    simp
  map_smul' r w := by
    funext x
    apply Subtype.ext
    simp

/-- Block decomposition bound: an injective map into a product of five
coordinate spaces has domain dimension at most the sum of the component
range dimensions. -/
lemma finrank_le_sum_range {ι : Fin 5 → Type*} [∀ x, Fintype (ι x)] {M : Type*}
    [AddCommGroup M] [Module F M] (Ψ : M →ₗ[F] (∀ x, ι x → F))
    (hΨ : Function.Injective Ψ) (b : Fin 5 → ℕ)
    (hb : ∀ x, Module.finrank F (LinearMap.range ((LinearMap.proj x).comp Ψ)) ≤ b x) :
    Module.finrank F M ≤ ∑ x, b x := by
  have hΦ : Function.Injective (rangePiMap Ψ) := by
    intro w w' h
    apply hΨ
    funext x
    have := congrFun h x
    exact congrArg Subtype.val this
  have hle := LinearMap.finrank_le_finrank_of_injective (f := rangePiMap Ψ) hΦ
  refine le_trans hle ?_
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_le_sum fun x _ => hb x

set_option maxRecDepth 16384 in
/-- Counting pairs avoiding a small set of slices, by a union bound. -/
lemma card_pairs_avoiding_ge (A : Finset C) :
    300 - 24 * A.card ≤
      Fintype.card {p : C × C // PairLT p.1 p.2 ∧ p.1 ∉ A ∧ p.2 ∉ A} := by
  have htotal : (Finset.univ.filter (fun p : C × C => PairLT p.1 p.2)).card = 300 := by
    have h : Fintype.card {p : C × C // PairLT p.1 p.2} = 300 := by decide
    rwa [Fintype.card_subtype] at h
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun p : C × C => PairLT p.1 p.2))
    (p := fun p : C × C => p.1 ∉ A ∧ p.2 ∉ A)
  have hbad : ((Finset.univ.filter (fun p : C × C => PairLT p.1 p.2)).filter
      (fun p : C × C => ¬(p.1 ∉ A ∧ p.2 ∉ A))).card ≤ 24 * A.card := by
    have hsub : (Finset.univ.filter (fun p : C × C => PairLT p.1 p.2)).filter
          (fun p : C × C => ¬(p.1 ∉ A ∧ p.2 ∉ A)) ⊆
        A.biUnion (fun a => Finset.univ.filter
          (fun p : C × C => PairLT p.1 p.2 ∧ (p.1 = a ∨ p.2 = a))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hlt, hmeet⟩ := hp
      by_cases h : p.1 ∈ A
      · exact Finset.mem_biUnion.mpr ⟨p.1, h, by
          simp [Finset.mem_filter, hlt]⟩
      · have h2 : p.2 ∈ A := by
          by_contra h2
          exact hmeet ⟨h, h2⟩
        exact Finset.mem_biUnion.mpr ⟨p.2, h2, by
          simp [Finset.mem_filter, hlt]⟩
    have h24 : ∀ a : C,
        (Finset.univ.filter (fun p : C × C => PairLT p.1 p.2 ∧ (p.1 = a ∨ p.2 = a))).card
          = 24 := by
      intro a
      revert a
      decide
    calc ((Finset.univ.filter (fun p : C × C => PairLT p.1 p.2)).filter
          (fun p : C × C => ¬(p.1 ∉ A ∧ p.2 ∉ A))).card
        ≤ (A.biUnion (fun a => Finset.univ.filter
            (fun p : C × C => PairLT p.1 p.2 ∧ (p.1 = a ∨ p.2 = a)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a ∈ A, (Finset.univ.filter
            (fun p : C × C => PairLT p.1 p.2 ∧ (p.1 = a ∨ p.2 = a))).card :=
          Finset.card_biUnion_le
      _ = 24 * A.card := by
          rw [Finset.sum_congr rfl (fun a _ => h24 a), Finset.sum_const,
            smul_eq_mul, mul_comm]
  have hcard : Fintype.card {p : C × C // PairLT p.1 p.2 ∧ p.1 ∉ A ∧ p.2 ∉ A}
      = ((Finset.univ.filter (fun p : C × C => PairLT p.1 p.2)).filter
          (fun p : C × C => p.1 ∉ A ∧ p.2 ∉ A)).card := by
    rw [Fintype.card_subtype]
    congr 1
  omega

/-! ## Levels, projections, propagation -/

/-- Coordinates of a level: ordered pair `PairLT P Q` and column `x`, with the
level slice `(x, l)` outside the pair.  There are `5 * 276 = 1380`. -/
abbrev Coord (l : Fin 5) : Type :=
  {c : C × C × Fin 5 // PairLT c.1 c.2.1 ∧ (c.2.2, l) ≠ c.1 ∧ (c.2.2, l) ≠ c.2.1}

set_option maxRecDepth 16384 in
lemma card_coord (l : Fin 5) : Fintype.card (Coord l) = 1380 := by
  revert l
  decide

/-- Coordinates of one block of a level: pairs avoiding `(x, l)`. -/
abbrev BlockCoord (x l : Fin 5) : Type :=
  {p : C × C // PairLT p.1 p.2 ∧ (x, l) ≠ p.1 ∧ (x, l) ≠ p.2}

set_option maxRecDepth 16384 in
lemma card_blockCoord (x l : Fin 5) : Fintype.card (BlockCoord x l) = 276 := by
  revert x l
  decide

/-- Projection of the kernel to the `beta` level `l`. -/
def projB {mu nu : C → C → F} (l : Fin 5) :
    K2 mu nu →ₗ[F] (Coord l → F) where
  toFun w c := w.1.2 c.1.1 c.1.2.1 (c.1.2.2, l)
  map_add' w w' := by funext c; simp
  map_smul' r w := by funext c; simp

/-- Projection of the kernel to the `alpha` level `l`. -/
def projA {mu nu : C → C → F} (l : Fin 5) :
    K2 mu nu →ₗ[F] (Coord l → F) where
  toFun w c := w.1.1 c.1.1 c.1.2.1 (c.1.2.2, l)
  map_add' w w' := by funext c; simp
  map_smul' r w := by funext c; simp

/-- Propagation: if the `beta` level `s + 2` vanishes, so does the
`alpha` level `s` (spike constancy against a valid reference point). -/
lemma alpha_level_eq_zero {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w)
    (s : Fin 5) (hB : ∀ P Q x, w.2 P Q (x, s + 2) = 0) :
    ∀ P Q x, w.1 P Q (x, s) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  intro P Q x
  by_cases hPQ : P = Q
  · rw [hPQ]; exact h3 Q (x, s)
  by_cases hP : (x, s) = P
  · rw [← hP]; exact (h5 (x, s) Q).1
  by_cases hQ : (x, s) = Q
  · rw [← hQ]; exact (h5 P (x, s)).2
  obtain ⟨z, hz, hzP, hzQ, hzx⟩ := exists_z_ne s x P Q (x, s)
  have hconst := (h7 s P Q (x, s) hPQ (fun h => hP h.symm)
    (fun h => hQ h.symm)).1 x z
  have hFz : Ft mu w s P Q (x, s) z = 0 := by
    unfold Ft
    rw [hB Q (x, s) z, hB P (x, s) z, hB P Q z,
      ite_eq_right hzP, ite_eq_right hzQ, ite_eq_right hzx]
    simp
  have hFx : Ft mu w s P Q (x, s) x = w.1 P Q (x, s) := by
    unfold Ft
    rw [hB Q (x, s) x, hB P (x, s) x, hB P Q x,
      ite_eq_right hP, ite_eq_right hQ, ite_eq_left rfl]
    simp
  rw [hFx, hFz] at hconst
  exact hconst

/-- Propagation, swapped: if the `alpha` level `s + 2` vanishes, so does
the `beta` level `s`. -/
lemma beta_level_eq_zero {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w)
    (s : Fin 5) (hA : ∀ P Q x, w.1 P Q (x, s + 2) = 0) :
    ∀ P Q x, w.2 P Q (x, s) = 0 :=
  alpha_level_eq_zero (isKer2_swap hw) s hA

lemma fin5_cycle_arith (l : Fin 5) :
    l - 2 + 2 = l ∧ l - 4 + 2 = l - 2 ∧ l - 6 + 2 = l - 4 ∧
    l - 8 + 2 = l - 6 ∧ l - 10 + 2 = l - 8 ∧ l - 12 + 2 = l - 10 ∧
    l - 14 + 2 = l - 12 ∧ l - 16 + 2 = l - 14 ∧ l - 18 + 2 = l - 16 ∧
    l - 0 = l := by
  revert l
  decide

/-- If the `beta` level `l` of a kernel element vanishes, the element is
zero: the 10-node propagation cycle reaches every level of both types. -/
lemma eq_zero_of_projB_eq_zero {mu nu : C → C → F} {w : K2 mu nu} (l : Fin 5)
    (h : projB l w = 0) : w = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := w.2
  have hB : ∀ P Q x, w.1.2 P Q (x, l) = 0 := by
    intro P Q x
    by_cases hPQ : P = Q
    · rw [hPQ]; exact h4 Q (x, l)
    by_cases huP : (x, l) = P
    · rw [← huP]; exact (h6 (x, l) Q).1
    by_cases huQ : (x, l) = Q
    · rw [← huQ]; exact (h6 P (x, l)).2
    rcases pairLT_trichotomy P Q with hlt | heq | hgt
    · have hc := congrFun h ⟨(P, Q, x), hlt, huP, huQ⟩
      simpa [projB] using hc
    · exact absurd heq hPQ
    · have hc := congrFun h ⟨(Q, P, x), hgt, huQ, huP⟩
      have : w.1.2 Q P (x, l) = 0 := by simpa [projB] using hc
      rw [h2 P Q (x, l), this, neg_zero]
  -- The 10-node cycle, levels written as `l - k`.
  obtain ⟨e2, e4, e6, e8, e10, e12, e14, e16, e18, e0⟩ := fin5_cycle_arith l
  have hB0 : ∀ P Q x, w.1.2 P Q (x, l - 0) = 0 := by
    intro P Q x
    rw [e0]
    exact hB P Q x
  have hA2 : ∀ P Q x, w.1.1 P Q (x, l - 2) = 0 :=
    alpha_level_eq_zero w.2 (l - 2) (by intro P Q x; rw [e2]; exact hB P Q x)
  have hB4 : ∀ P Q x, w.1.2 P Q (x, l - 4) = 0 :=
    beta_level_eq_zero w.2 (l - 4) (by intro P Q x; rw [e4]; exact hA2 P Q x)
  have hA6 : ∀ P Q x, w.1.1 P Q (x, l - 6) = 0 :=
    alpha_level_eq_zero w.2 (l - 6) (by intro P Q x; rw [e6]; exact hB4 P Q x)
  have hB8 : ∀ P Q x, w.1.2 P Q (x, l - 8) = 0 :=
    beta_level_eq_zero w.2 (l - 8) (by intro P Q x; rw [e8]; exact hA6 P Q x)
  have hA10 : ∀ P Q x, w.1.1 P Q (x, l - 10) = 0 :=
    alpha_level_eq_zero w.2 (l - 10) (by intro P Q x; rw [e10]; exact hB8 P Q x)
  have hB12 : ∀ P Q x, w.1.2 P Q (x, l - 12) = 0 :=
    beta_level_eq_zero w.2 (l - 12) (by intro P Q x; rw [e12]; exact hA10 P Q x)
  have hA14 : ∀ P Q x, w.1.1 P Q (x, l - 14) = 0 :=
    alpha_level_eq_zero w.2 (l - 14) (by intro P Q x; rw [e14]; exact hB12 P Q x)
  have hB16 : ∀ P Q x, w.1.2 P Q (x, l - 16) = 0 :=
    beta_level_eq_zero w.2 (l - 16) (by intro P Q x; rw [e16]; exact hA14 P Q x)
  have hA18 : ∀ P Q x, w.1.1 P Q (x, l - 18) = 0 :=
    alpha_level_eq_zero w.2 (l - 18) (by intro P Q x; rw [e18]; exact hB16 P Q x)
  apply Subtype.ext
  apply Prod.ext <;> funext P Q T
  · have hcases : T.2 = l - 2 ∨ T.2 = l - 6 ∨ T.2 = l - 10 ∨ T.2 = l - 14 ∨
        T.2 = l - 18 := by
      have hall : ∀ (l : Fin 5) (T : C),
          T.2 = l - 2 ∨ T.2 = l - 6 ∨ T.2 = l - 10 ∨ T.2 = l - 14 ∨
            T.2 = l - 18 := by decide
      exact hall l T
    have hT : T = (T.1, T.2) := (Prod.ext rfl rfl).symm
    rcases hcases with hc | hc | hc | hc | hc <;>
      rw [hT, hc]
    · exact hA2 P Q T.1
    · exact hA6 P Q T.1
    · exact hA10 P Q T.1
    · exact hA14 P Q T.1
    · exact hA18 P Q T.1
  · have hcases : T.2 = l - 0 ∨ T.2 = l - 4 ∨ T.2 = l - 8 ∨ T.2 = l - 12 ∨
        T.2 = l - 16 := by
      have hall : ∀ (l : Fin 5) (T : C),
          T.2 = l - 0 ∨ T.2 = l - 4 ∨ T.2 = l - 8 ∨ T.2 = l - 12 ∨
            T.2 = l - 16 := by decide
      exact hall l T
    have hT : T = (T.1, T.2) := (Prod.ext rfl rfl).symm
    rcases hcases with hc | hc | hc | hc | hc <;>
      rw [hT, hc]
    · exact hB0 P Q T.1
    · exact hB4 P Q T.1
    · exact hB8 P Q T.1
    · exact hB12 P Q T.1
    · exact hB16 P Q T.1

lemma projB_injective {mu nu : C → C → F} (l : Fin 5) :
    Function.Injective (projB (mu := mu) (nu := nu) l) := by
  intro w w' h
  have hsub : projB l (w - w') = 0 := by rw [map_sub, h, sub_self]
  have := eq_zero_of_projB_eq_zero l hsub
  exact sub_eq_zero.mp this

lemma eq_zero_of_projA_eq_zero {mu nu : C → C → F} {w : K2 mu nu} (l : Fin 5)
    (h : projA l w = 0) : w = 0 := by
  have hswap : projB l (swapEquiv mu nu w) = 0 := by
    funext c
    have hc := congrFun h c
    simpa [projA, projB, swapEquiv] using hc
  have := eq_zero_of_projB_eq_zero l hswap
  have hinj := (swapEquiv mu nu).injective
  have h0 : swapEquiv mu nu w = swapEquiv mu nu 0 := by rw [this, map_zero]
  exact hinj h0

lemma projA_injective {mu nu : C → C → F} (l : Fin 5) :
    Function.Injective (projA (mu := mu) (nu := nu) l) := by
  intro w w' h
  have hsub : projA l (w - w') = 0 := by rw [map_sub, h, sub_self]
  have := eq_zero_of_projA_eq_zero l hsub
  exact sub_eq_zero.mp this

/-! ## The `K_U = 0` formula and diagonal support -/

/-- At a diagonal valid point the spike function vanishes: this is the
report's `K_U = 0`. -/
lemma Ft_eq_zero_of_diagonal {mu : C → C → F} {w : W2 F} {s : Fin 5}
    {P Q R : C} {z : Fin 5}
    (hdiag : ∀ T, T ≠ (z, s) → mu (z, s) T = 0)
    (hP : (z, s) ≠ P) (hQ : (z, s) ≠ Q) (hR : (z, s) ≠ R) :
    Ft mu w s P Q R z = 0 := by
  unfold Ft
  rw [hdiag P (Ne.symm hP), hdiag Q (Ne.symm hQ), hdiag R (Ne.symm hR),
    ite_eq_right hP, ite_eq_right hQ, ite_eq_right hR]
  simp

/-- If every row of the block `(mu, s)` except possibly `x0` is diagonal,
then `K_U = 0` for this node and the next level `alpha^s` is expressed
through `beta^(s+2)` by the spike formula (report §3). -/
lemma alpha_formula {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w)
    {s x0 : Fin 5} (hdiag : ∀ x, x ≠ x0 → ¬Dev mu s x)
    (P Q : C) (x : Fin 5) :
    w.1 P Q (x, s) =
      -(w.2 Q (x, s) (x, s + 2) * mu (x, s) P -
        w.2 P (x, s) (x, s + 2) * mu (x, s) Q +
        w.2 P Q (x, s + 2) * mu (x, s) (x, s)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  by_cases hPQ : P = Q
  · rw [← hPQ, h3, h4]
    simp
  by_cases hP : (x, s) = P
  · have e1 : w.1 P Q (x, s) = 0 := by rw [hP]; exact (h5 P Q).1
    rw [e1, hP, h2 Q P (x, s + 2), h4]
    ring
  by_cases hQ : (x, s) = Q
  · have e1 : w.1 P Q (x, s) = 0 := by rw [hQ]; exact (h5 P Q).2
    rw [e1, hQ, h2 P Q (x, s + 2), h4]
    ring
  obtain ⟨z, hz, hzP, hzQ, hzx⟩ := exists_z_ne s x0 P Q (x, s)
  have hzdiag : ∀ T, T ≠ (z, s) → mu (z, s) T = 0 := by
    intro T hT
    by_contra hne
    exact hdiag z hz ⟨T, hT, hne⟩
  have hconst := (h7 s P Q (x, s) hPQ (fun h => hP h.symm)
    (fun h => hQ h.symm)).1 x z
  rw [Ft_eq_zero_of_diagonal hzdiag hzP hzQ hzx] at hconst
  unfold Ft at hconst
  rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_left rfl] at hconst
  linear_combination hconst

/-- Diagonal block support: if every row of `(mu, s)` is diagonal, then
`alpha P Q (x, s)` vanishes unless the pair `{P, Q}` avoids both column
slices `(x, s)` and `(x, s + 2)` (report §3, diagonal blocks; §4). -/
lemma alpha_eq_zero_of_support {mu nu : C → C → F} {w : W2 F}
    (hw : IsKer2 mu nu w) {s x0 x : Fin 5} (hx : x ≠ x0)
    (hdiag : ∀ y, y ≠ x0 → ¬Dev mu s y)
    {P Q : C}
    (h : P = (x, s) ∨ Q = (x, s) ∨ P = (x, s + 2) ∨ Q = (x, s + 2)) :
    w.1 P Q (x, s) = 0 := by
  have hw0 := hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  rcases h with rfl | rfl | rfl | rfl
  · exact (h5 (x, s) Q).1
  · exact (h5 P (x, s)).2
  · -- `P = (x, s+2)`: use the formula with distinguished row `x` itself;
    -- all other rows are diagonal, and row `x` is diagonal too.
    have hform := alpha_formula hw0 (s := s) (x0 := x0)
      hdiag (x, s + 2) Q x
    have hmuQ : mu (x, s) Q = if Q = (x, s) then mu (x, s) (x, s) else 0 := by
      by_cases hQ : Q = (x, s)
      · rw [ite_eq_left hQ, hQ]
      · rw [ite_eq_right hQ]
        by_contra hne
        exact hdiag x hx ⟨Q, hQ, hne⟩
    have hmuP : mu (x, s) (x, s + 2) = 0 := by
      by_contra hne
      apply hdiag x hx
      refine ⟨(x, s + 2), ?_, hne⟩
      intro hcon
      have hcon2 := congrArg Prod.snd hcon
      have hall : ∀ s : Fin 5, s + 2 ≠ s := by decide
      exact hall s hcon2
    rw [hform, hmuP, hmuQ, (h6 (x, s + 2) Q).1]
    by_cases hQ : Q = (x, s)
    · rw [ite_eq_left hQ, hQ, h2 (x, s + 2) (x, s) (x, s + 2),
        (h6 (x, s) (x, s + 2)).2]
      simp
    · rw [ite_eq_right hQ]
      simp
  · have hform := alpha_formula hw0 (s := s) (x0 := x0) hdiag P (x, s + 2) x
    have hmuP : mu (x, s) P = if P = (x, s) then mu (x, s) (x, s) else 0 := by
      by_cases hP : P = (x, s)
      · rw [ite_eq_left hP, hP]
      · rw [ite_eq_right hP]
        by_contra hne
        exact hdiag x hx ⟨P, hP, hne⟩
    have hmuQ : mu (x, s) (x, s + 2) = 0 := by
      by_contra hne
      apply hdiag x hx
      refine ⟨(x, s + 2), ?_, hne⟩
      intro hcon
      have hcon2 := congrArg Prod.snd hcon
      have hall : ∀ s : Fin 5, s + 2 ≠ s := by decide
      exact hall s hcon2
    rw [hform, hmuQ, hmuP, (h6 P (x, s + 2)).2]
    by_cases hP : P = (x, s)
    · rw [ite_eq_left hP, hP, h2 (x, s + 2) (x, s) (x, s + 2),
        (h6 (x, s) (x, s + 2)).2]
      simp
    · rw [ite_eq_right hP]
      simp

/-- Diagonal block support, all rows diagonal. -/
lemma alpha_eq_zero_of_diagonal_block {mu nu : C → C → F} {w : W2 F}
    (hw : IsKer2 mu nu w) {s : Fin 5} (hdiag : ∀ x, ¬Dev mu s x)
    {P Q : C} {x : Fin 5}
    (h : P = (x, s) ∨ Q = (x, s) ∨ P = (x, s + 2) ∨ Q = (x, s + 2)) :
    w.1 P Q (x, s) = 0 := by
  obtain ⟨x0, hx0, -⟩ := exists_ne_ne_fin5 x x
  exact alpha_eq_zero_of_support hw (Ne.symm hx0) (fun y _ => hdiag y) h

/-- Diagonal block support, swapped (`nu` version). -/
lemma beta_eq_zero_of_diagonal_block {mu nu : C → C → F} {w : W2 F}
    (hw : IsKer2 mu nu w) {s : Fin 5} (hdiag : ∀ x, ¬Dev nu s x)
    {P Q : C} {x : Fin 5}
    (h : P = (x, s) ∨ Q = (x, s) ∨ P = (x, s + 2) ∨ Q = (x, s + 2)) :
    w.2 P Q (x, s) = 0 :=
  alpha_eq_zero_of_diagonal_block (isKer2_swap hw) hdiag h

/-- The `K_U = 0` formula, swapped (`nu` version). -/
lemma beta_formula {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w)
    {s x0 : Fin 5} (hdiag : ∀ x, x ≠ x0 → ¬Dev nu s x)
    (P Q : C) (x : Fin 5) :
    w.2 P Q (x, s) =
      -(w.1 Q (x, s) (x, s + 2) * nu (x, s) P -
        w.1 P (x, s) (x, s + 2) * nu (x, s) Q +
        w.1 P Q (x, s + 2) * nu (x, s) (x, s)) :=
  alpha_formula (isKer2_swap hw) hdiag P Q x

/-! ## Case 1: a block with two deviating rows (report §2) -/

set_option maxRecDepth 16384 in
lemma exists_xref (s x0 x1 : Fin 5) (R : C) :
    ∃ z : Fin 5, z ≠ x0 ∧ z ≠ x1 ∧ (z, s) ≠ R := by
  revert s x0 x1 R
  decide

lemma card_insert_three_le (a b c : C) :
    ({a, b, c} : Finset C).card ≤ 3 := by
  have h1 := Finset.card_insert_le a ({b, c} : Finset C)
  have h2 := Finset.card_insert_le b ({c} : Finset C)
  simp at h2
  omega

lemma card_insert_four_le (a b c d : C) :
    ({a, b, c, d} : Finset C).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset C)
  have h2 := Finset.card_insert_le b ({c, d} : Finset C)
  have h3 := Finset.card_insert_le c ({d} : Finset C)
  simp at h3
  omega

lemma finrank_le_972_of_two_dev {mu nu : C → C → F} {s x0 x1 : Fin 5}
    (hx : x0 ≠ x1) (h0 : Dev mu s x0) (h1 : Dev mu s x1) :
    Module.finrank F (K2 mu nu) ≤ 972 := by
  obtain ⟨R0, hR0ne, hR0⟩ := h0
  obtain ⟨R1, hR1ne, hR1⟩ := h1
  obtain ⟨xref0, hxr0x0, hxr0x1, hxr0R⟩ := exists_xref s x0 x1 R0
  obtain ⟨xref1, hxr1x0, hxr1x1, hxr1R⟩ := exists_xref s x0 x1 R1
  set A0 : Finset C := {R0, (x0, s), (x0, s + 2), (xref0, s)} with hA0
  set A1 : Finset C := {R1, (x1, s), (x1, s + 2), (xref1, s)} with hA1
  -- Pivot coordinates: block `x0` pairs avoiding `A0`, block `x1` pairs
  -- avoiding `A1`.
  let coordOf0 : {p : C × C // PairLT p.1 p.2 ∧ p.1 ∉ A0 ∧ p.2 ∉ A0} → Coord (s + 2) :=
    fun p => ⟨(p.1.1, p.1.2, x0), p.2.1,
      fun h => p.2.2.1 (by simp only [] at h; rw [← h]; simp [hA0]),
      fun h => p.2.2.2 (by simp only [] at h; rw [← h]; simp [hA0])⟩
  let coordOf1 : {p : C × C // PairLT p.1 p.2 ∧ p.1 ∉ A1 ∧ p.2 ∉ A1} → Coord (s + 2) :=
    fun p => ⟨(p.1.1, p.1.2, x1), p.2.1,
      fun h => p.2.2.1 (by simp only [] at h; rw [← h]; simp [hA1]),
      fun h => p.2.2.2 (by simp only [] at h; rw [← h]; simp [hA1])⟩
  set P0 : Finset (Coord (s + 2)) := Finset.univ.image coordOf0 with hP0
  set P1 : Finset (Coord (s + 2)) := Finset.univ.image coordOf1 with hP1
  set Pset : Finset (Coord (s + 2)) := P0 ∪ P1 with hPset
  have hinj0 : Function.Injective coordOf0 := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun c : Coord (s + 2) => c.1.1) h
    · exact congrArg (fun c : Coord (s + 2) => c.1.2.1) h
  have hinj1 : Function.Injective coordOf1 := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun c : Coord (s + 2) => c.1.1) h
    · exact congrArg (fun c : Coord (s + 2) => c.1.2.1) h
  have hcardP0 : 204 ≤ P0.card := by
    rw [hP0, Finset.card_image_of_injective _ hinj0, Finset.card_univ]
    have h := card_pairs_avoiding_ge A0
    have hA : A0.card ≤ 4 := by rw [hA0]; exact card_insert_four_le _ _ _ _
    omega
  have hcardP1 : 204 ≤ P1.card := by
    rw [hP1, Finset.card_image_of_injective _ hinj1, Finset.card_univ]
    have h := card_pairs_avoiding_ge A1
    have hA : A1.card ≤ 4 := by rw [hA1]; exact card_insert_four_le _ _ _ _
    omega
  have hdisj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]
    intro c hc0 hc1
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hc0
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hc1
    apply hx
    have e1 : c.1.2.2 = x0 := by rw [← hp]
    have e2 : c.1.2.2 = x1 := by rw [← hq]
    rw [← e1, e2]
  have hcardP : 408 ≤ Pset.card := by
    rw [hPset, Finset.card_union_of_disjoint hdisj]
    omega
  -- Determination of pivot coordinates.
  have hdet : ∀ w : K2 mu nu, (∀ c ∉ Pset, projB (s + 2) w c = 0) →
      ∀ c ∈ Pset, projB (s + 2) w c = 0 := by
    intro w hnon
    obtain ⟨hanti1, hanti2, hdiag1, hdiag2, hdiagA, hdiagB, hconst⟩ := w.2
    have hcoord_not_mem : ∀ c : Coord (s + 2),
        (c.1.2.2 ≠ x0 ∧ c.1.2.2 ≠ x1) ∨
        (c.1.2.2 = x0 ∧ (c.1.1 = R0 ∨ c.1.2.1 = R0)) ∨
        (c.1.2.2 = x1 ∧ (c.1.1 = R1 ∨ c.1.2.1 = R1)) → c ∉ Pset := by
      intro c hc hmem
      rcases Finset.mem_union.mp hmem with hm | hm
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
        have hcx : c.1.2.2 = x0 := by rw [← hp]
        have hc1 : c.1.1 = p.1.1 := by rw [← hp]
        have hc2 : c.1.2.1 = p.1.2 := by rw [← hp]
        rcases hc with ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨h, -⟩
        · exact h hcx
        · exact p.2.2.1 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (hc1.symm.trans h))
        · exact p.2.2.2 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (hc2.symm.trans h))
        · exact hx (hcx.symm.trans h)
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
        have hcx : c.1.2.2 = x1 := by rw [← hp]
        have hc1 : c.1.1 = p.1.1 := by rw [← hp]
        have hc2 : c.1.2.1 = p.1.2 := by rw [← hp]
        rcases hc with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h | h⟩
        · exact h hcx
        · exact hx (h.symm.trans hcx)
        · exact p.2.2.1 (by simp only [hA1, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (hc1.symm.trans h))
        · exact p.2.2.2 (by simp only [hA1, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (hc2.symm.trans h))
    have hBzero : ∀ (M N : C) (x : Fin 5), M ≠ N →
        (x ≠ x0 ∧ x ≠ x1) ∨ (x = x0 ∧ (M = R0 ∨ N = R0)) ∨
        (x = x1 ∧ (M = R1 ∨ N = R1)) →
        w.1.2 M N (x, s + 2) = 0 := by
      intro M N x hMN hxcase
      by_cases huM : (x, s + 2) = M
      · rw [← huM]; exact (hdiagB (x, s + 2) N).1
      by_cases huN : (x, s + 2) = N
      · rw [← huN]; exact (hdiagB M (x, s + 2)).2
      rcases pairLT_trichotomy M N with hlt | heq | hgt
      · have hc := hnon ⟨(M, N, x), hlt, huM, huN⟩ (hcoord_not_mem _ (by
          rcases hxcase with h | ⟨h, hM | hN⟩ | ⟨h, hM | hN⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h, Or.inl hM⟩)
          · exact Or.inr (Or.inl ⟨h, Or.inr hN⟩)
          · exact Or.inr (Or.inr ⟨h, Or.inl hM⟩)
          · exact Or.inr (Or.inr ⟨h, Or.inr hN⟩)))
        simpa [projB] using hc
      · exact absurd heq hMN
      · have hc := hnon ⟨(N, M, x), hgt, huN, huM⟩ (hcoord_not_mem _ (by
          rcases hxcase with h | ⟨h, hM | hN⟩ | ⟨h, hM | hN⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h, Or.inr hM⟩)
          · exact Or.inr (Or.inl ⟨h, Or.inl hN⟩)
          · exact Or.inr (Or.inr ⟨h, Or.inr hM⟩)
          · exact Or.inr (Or.inr ⟨h, Or.inl hN⟩)))
        have hNM : w.1.2 N M (x, s + 2) = 0 := by simpa [projB] using hc
        rw [hanti2 M N (x, s + 2), hNM, neg_zero]
    -- One deviating row: its pivot coordinates vanish.
    have hpivot : ∀ (xi xref : Fin 5) (Ri P Q : C),
        (xi = x0 ∧ Ri = R0 ∨ xi = x1 ∧ Ri = R1) →
        xref ≠ x0 → xref ≠ x1 → (xref, s) ≠ Ri → Ri ≠ (xi, s) →
        mu (xi, s) Ri ≠ 0 → PairLT P Q →
        P ∉ ({Ri, (xi, s), (xi, s + 2), (xref, s)} : Finset C) →
        Q ∉ ({Ri, (xi, s), (xi, s + 2), (xref, s)} : Finset C) →
        w.1.2 P Q (xi, s + 2) = 0 := by
      intro xi xref Ri P Q hrow hxr0 hxr1 hxrR hRi hmu hPQ hP hQ
      have hPne : P ≠ Ri ∧ P ≠ (xi, s) ∧ P ≠ (xref, s) := by
        refine ⟨fun h => hP (by simp [h]), fun h => hP (by simp [h]),
          fun h => hP (by simp [h])⟩
      have hQne : Q ≠ Ri ∧ Q ≠ (xi, s) ∧ Q ≠ (xref, s) := by
        refine ⟨fun h => hQ (by simp [h]), fun h => hQ (by simp [h]),
          fun h => hQ (by simp [h])⟩
      have hcase : ∀ M N : C, M = Ri ∨ N = Ri → M ≠ N →
          w.1.2 M N (xi, s + 2) = 0 := by
        intro M N hMN hne
        apply hBzero M N xi hne
        rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, hMN⟩)
        · exact Or.inr (Or.inr ⟨rfl, hMN⟩)
      have hFxi : Ft mu w.1 s Ri P Q xi
          = w.1.2 P Q (xi, s + 2) * mu (xi, s) Ri := by
        unfold Ft
        rw [hcase Ri Q (Or.inl rfl) (fun h => hQne.1 h.symm),
          hcase Ri P (Or.inl rfl) (fun h => hPne.1 h.symm),
          ite_eq_right (fun h => hRi h.symm), ite_eq_right (fun h => hPne.2.1 h.symm),
          ite_eq_right (fun h => hQne.2.1 h.symm)]
        ring
      have hFxref : Ft mu w.1 s Ri P Q xref = 0 := by
        unfold Ft
        rw [hBzero P Q xref (pairLT_ne hPQ) (Or.inl ⟨hxr0, hxr1⟩),
          hBzero Ri Q xref (fun h => hQne.1 h.symm) (Or.inl ⟨hxr0, hxr1⟩),
          hBzero Ri P xref (fun h => hPne.1 h.symm) (Or.inl ⟨hxr0, hxr1⟩),
          ite_eq_right hxrR, ite_eq_right (fun h => hPne.2.2 h.symm),
          ite_eq_right (fun h => hQne.2.2 h.symm)]
        simp
      have hconst' := (hconst s Ri P Q (fun h => hPne.1 h.symm)
        (fun h => hQne.1 h.symm) (pairLT_ne hPQ)).1 xi xref
      rw [hFxi, hFxref] at hconst'
      rcases mul_eq_zero.mp hconst' with h | h
      · exact h
      · exact absurd h hmu
    intro c hc
    rcases Finset.mem_union.mp hc with hm | hm
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
      rw [← hp]
      show projB (s + 2) w (coordOf0 p) = 0
      simp only [projB, coordOf0]
      exact hpivot x0 xref0 R0 p.1.1 p.1.2 (Or.inl ⟨rfl, rfl⟩)
        hxr0x0 hxr0x1 hxr0R hR0ne hR0 p.2.1 p.2.2.1 p.2.2.2
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
      rw [← hp]
      show projB (s + 2) w (coordOf1 p) = 0
      simp only [projB, coordOf1]
      exact hpivot x1 xref1 R1 p.1.1 p.1.2 (Or.inr ⟨rfl, rfl⟩)
        hxr1x0 hxr1x1 hxr1R hR1ne hR1 p.2.1 p.2.2.1 p.2.2.2
  have hle := finrank_le_card_sub_of_determine
    (projB (mu := mu) (nu := nu) (s + 2))
    (projB_injective (mu := mu) (nu := nu) (s + 2)) Pset hdet
  rw [card_coord] at hle
  omega

/-! ## Case 2: a block with exactly one deviating row (report §3) -/

/-- Extension of a block function to all pairs, antisymmetrically and by
zero on pairs containing the level slice `(x, l)`. -/
def Bext {x l : Fin 5} (v : BlockCoord x l → F) (M N : C) : F :=
  if h : PairLT M N ∧ (x, l) ≠ M ∧ (x, l) ≠ N then v ⟨(M, N), h⟩
  else if h : PairLT N M ∧ (x, l) ≠ M ∧ (x, l) ≠ N then
    -v ⟨(N, M), h.1, h.2.2, h.2.1⟩
  else 0

lemma Bext_add {x l : Fin 5} (v v' : BlockCoord x l → F) (M N : C) :
    Bext (v + v') M N = Bext v M N + Bext v' M N := by
  unfold Bext
  split_ifs <;> simp only [Pi.add_apply, add_zero]; ring

lemma Bext_smul {x l : Fin 5} (r : F) (v : BlockCoord x l → F) (M N : C) :
    Bext (r • v) M N = r * Bext v M N := by
  unfold Bext
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul, mul_zero]; ring

lemma Bext_of_lt {x l : Fin 5} (v : BlockCoord x l → F) {M N : C}
    (h : PairLT M N ∧ (x, l) ≠ M ∧ (x, l) ≠ N) :
    Bext v M N = v ⟨(M, N), h⟩ := by
  unfold Bext
  rw [dite_eq_left h]

/-- The extension of the `beta` block of a kernel element is the `beta`
level itself. -/
lemma Bext_blockB {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w)
    (x l : Fin 5) (M N : C) :
    Bext (fun p : BlockCoord x l => w.2 p.1.1 p.1.2 (x, l)) M N
      = w.2 M N (x, l) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  unfold Bext
  by_cases hMN : M = N
  · subst hMN
    rw [dite_eq_right (by simp [PairLT]), dite_eq_right (by simp [PairLT]), h4]
  by_cases huM : (x, l) = M
  · rw [dite_eq_right (by simp [huM]), dite_eq_right (by simp [huM]), ← huM]
    exact ((h6 (x, l) N).1).symm
  by_cases huN : (x, l) = N
  · rw [dite_eq_right (by simp [huN]), dite_eq_right (by simp [huN]), ← huN]
    exact ((h6 M (x, l)).2).symm
  rcases pairLT_trichotomy M N with hlt | heq | hgt
  · rw [dite_eq_left ⟨hlt, huM, huN⟩]
  · exact absurd heq hMN
  · rw [dite_eq_right (by simp [pairLT_asymm hgt]), dite_eq_left ⟨hgt, huM, huN⟩, h2 M N (x, l)]

/-- The kernel `ker L` of the selected equations `F_U(x0) = 0` for
`U = {R0, P, Q}` with the pair `{P, Q}` avoiding `{R0, (x0,s), (x0,s+2)}`
(report §3). -/
def Lker (mu : C → C → F) (s x0 : Fin 5) (R0 : C) :
    Submodule F (BlockCoord x0 (s + 2) → F) where
  carrier := {v | ∀ P Q : C, PairLT P Q →
    P ∉ ({R0, (x0, s), (x0, s + 2)} : Finset C) →
    Q ∉ ({R0, (x0, s), (x0, s + 2)} : Finset C) →
    Bext v P Q * mu (x0, s) R0 - Bext v R0 Q * mu (x0, s) P +
      Bext v R0 P * mu (x0, s) Q = 0}
  add_mem' := by
    intro a b ha hb P Q hPQ hP hQ
    rw [Bext_add, Bext_add, Bext_add]
    linear_combination ha P Q hPQ hP hQ + hb P Q hPQ hP hQ
  smul_mem' := by
    intro r a ha P Q hPQ hP hQ
    rw [Bext_smul, Bext_smul, Bext_smul]
    linear_combination r * ha P Q hPQ hP hQ
  zero_mem' := by
    intro P Q hPQ hP hQ
    simp [Bext]

lemma finrank_Lker_le_48 {mu : C → C → F} {s x0 : Fin 5} {R0 : C}
    (hR0 : mu (x0, s) R0 ≠ 0) :
    Module.finrank F (Lker mu s x0 R0) ≤ 48 := by
  set A0 : Finset C := {R0, (x0, s), (x0, s + 2)} with hA0
  let coordOf : {p : C × C // PairLT p.1 p.2 ∧ p.1 ∉ A0 ∧ p.2 ∉ A0} →
      BlockCoord x0 (s + 2) :=
    fun p => ⟨(p.1.1, p.1.2), p.2.1,
      fun h => p.2.2.1 (by simp only [] at h; rw [← h]; simp [hA0]),
      fun h => p.2.2.2 (by simp only [] at h; rw [← h]; simp [hA0])⟩
  set Pset : Finset (BlockCoord x0 (s + 2)) := Finset.univ.image coordOf with hPset
  have hinj : Function.Injective coordOf := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun c : BlockCoord x0 (s + 2) => c.1.1) h
    · exact congrArg (fun c : BlockCoord x0 (s + 2) => c.1.2) h
  have hcardP : 228 ≤ Pset.card := by
    rw [hPset, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have h := card_pairs_avoiding_ge A0
    have hA : A0.card ≤ 3 := by
      rw [hA0]; exact card_insert_three_le _ _ _
    omega
  have hdet : ∀ v : Lker mu s x0 R0,
      (∀ c ∉ Pset, (Submodule.subtype (Lker mu s x0 R0)) v c = 0) →
      ∀ c ∈ Pset, (Submodule.subtype (Lker mu s x0 R0)) v c = 0 := by
    intro v hnon c hc
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hc
    rw [← hp]
    have hBext_zero : ∀ M N : C, M = R0 ∨ N = R0 → M ≠ N → Bext v.1 M N = 0 := by
      intro M N hMN hne
      by_cases huM : (x0, s + 2) = M
      · unfold Bext
        rw [dite_eq_right (by simp [huM]), dite_eq_right (by simp [huM])]
      by_cases huN : (x0, s + 2) = N
      · unfold Bext
        rw [dite_eq_right (by simp [huN]), dite_eq_right (by simp [huN])]
      rcases pairLT_trichotomy M N with hlt | heq | hgt
      · rw [Bext_of_lt v.1 ⟨hlt, huM, huN⟩]
        apply hnon
        intro hmem
        obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
        have h1 : (⟨(M, N), hlt, huM, huN⟩ : BlockCoord x0 (s + 2)).1.1 = q.1.1 := by
          rw [← hq]
        have h2 : (⟨(M, N), hlt, huM, huN⟩ : BlockCoord x0 (s + 2)).1.2 = q.1.2 := by
          rw [← hq]
        rcases hMN with rfl | rfl
        · exact q.2.2.1 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl h1.symm)
        · exact q.2.2.2 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl h2.symm)
      · exact absurd heq hne
      · unfold Bext
        rw [dite_eq_right (by simp [pairLT_asymm hgt]), dite_eq_left ⟨hgt, huM, huN⟩]
        have hcoord : v.1 ⟨(N, M), hgt, huN, huM⟩ = 0 := by
          apply hnon
          intro hmem
          obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
          have h1 : (⟨(N, M), hgt, huN, huM⟩ : BlockCoord x0 (s + 2)).1.1 = q.1.1 := by
            rw [← hq]
          have h2 : (⟨(N, M), hgt, huN, huM⟩ : BlockCoord x0 (s + 2)).1.2 = q.1.2 := by
            rw [← hq]
          rcases hMN with rfl | rfl
          · exact q.2.2.2 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl h2.symm)
          · exact q.2.2.1 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl h1.symm)
        rw [hcoord, neg_zero]
    have heq := v.2 p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2
    rw [hBext_zero R0 p.1.2 (Or.inl rfl) (fun h => p.2.2.2 (by simp [hA0, ← h])),
      hBext_zero R0 p.1.1 (Or.inl rfl) (fun h => p.2.2.1 (by simp [hA0, ← h]))]
      at heq
    have hBext_pivot : Bext v.1 p.1.1 p.1.2 = v.1 (coordOf p) := by
      rw [Bext_of_lt v.1 ⟨p.2.1,
        fun h => p.2.2.1 (by rw [← h]; simp [hA0]),
        fun h => p.2.2.2 (by rw [← h]; simp [hA0])⟩]
    rw [hBext_pivot] at heq
    simp only [Submodule.coe_subtype]
    rcases mul_eq_zero.mp (by linear_combination heq : v.1 (coordOf p) * mu (x0, s) R0 = 0)
      with h | h
    · exact h
    · exact absurd h hR0
  have hle := finrank_le_card_sub_of_determine
    (Submodule.subtype (Lker mu s x0 R0))
    (Submodule.subtype_injective _) Pset hdet
  rw [card_blockCoord] at hle
  omega

/-- Block decomposition of the `alpha^s` level. -/
def blockAlphaMap {mu nu : C → C → F} (s : Fin 5) :
    K2 mu nu →ₗ[F] (∀ x, BlockCoord x s → F) where
  toFun w x p := w.1.1 p.1.1 p.1.2 (x, s)
  map_add' w w' := by funext x p; simp
  map_smul' r w := by funext x p; simp

/-- The `beta` block at the deviating row lands in `ker L`. -/
def toLkerMap {mu nu : C → C → F} {s x0 : Fin 5} {R0 : C}
    (hdiag : ∀ x, x ≠ x0 → ¬Dev mu s x) (hR0ne : R0 ≠ (x0, s)) :
    K2 mu nu →ₗ[F] Lker mu s x0 R0 where
  toFun w := ⟨fun p => w.1.2 p.1.1 p.1.2 (x0, s + 2), by
    intro P Q hPQ hP hQ
    have hPne : P ≠ R0 ∧ P ≠ (x0, s) := by
      exact ⟨fun h => hP (by simp [h]), fun h => hP (by simp [h])⟩
    have hQne : Q ≠ R0 ∧ Q ≠ (x0, s) := by
      exact ⟨fun h => hQ (by simp [h]), fun h => hQ (by simp [h])⟩
    obtain ⟨z, hz, hzR, hzP, hzQ⟩ := exists_z_ne s x0 R0 P Q
    have hzdiag : ∀ T, T ≠ (z, s) → mu (z, s) T = 0 := by
      intro T hT
      by_contra hne
      exact hdiag z hz ⟨T, hT, hne⟩
    have hconst := (w.2.2.2.2.2.2.2 s R0 P Q (fun h => hPne.1 h.symm)
      (fun h => hQne.1 h.symm) (pairLT_ne hPQ)).1 x0 z
    rw [Ft_eq_zero_of_diagonal hzdiag hzR hzP hzQ] at hconst
    unfold Ft at hconst
    rw [ite_eq_right (fun h => hR0ne h.symm), ite_eq_right (fun h => hPne.2 h.symm),
      ite_eq_right (fun h => hQne.2 h.symm)] at hconst
    rw [Bext_blockB w.2, Bext_blockB w.2, Bext_blockB w.2]
    linear_combination hconst⟩
  map_add' w w' := by
    apply Subtype.ext
    funext p
    simp
  map_smul' r w := by
    apply Subtype.ext
    funext p
    simp

/-- The `alpha` block at the deviating row as a function of `ker L`. -/
def fromLkerMap (mu : C → C → F) (s x0 : Fin 5) (R0 : C) :
    Lker mu s x0 R0 →ₗ[F] (BlockCoord x0 s → F) where
  toFun v p := -(Bext v.1 p.1.2 (x0, s) * mu (x0, s) p.1.1 -
    Bext v.1 p.1.1 (x0, s) * mu (x0, s) p.1.2 +
    Bext v.1 p.1.1 p.1.2 * mu (x0, s) (x0, s))
  map_add' v v' := by
    funext p
    simp only [Pi.add_apply, Submodule.coe_add, Bext_add]
    ring
  map_smul' r v := by
    funext p
    simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, Bext_smul,
      RingHom.id_apply]
    ring

set_option maxRecDepth 16384 in
lemma finrank_le_1060_of_one_dev {mu nu : C → C → F} {s x0 : Fin 5}
    (hdev : Dev mu s x0) (hdiag : ∀ x, x ≠ x0 → ¬Dev mu s x) :
    Module.finrank F (K2 mu nu) ≤ 1060 := by
  obtain ⟨R0, hR0ne, hR0⟩ := hdev
  have hΨ : Function.Injective (blockAlphaMap (mu := mu) (nu := nu) s) := by
    intro w w' h
    apply projA_injective s
    funext c
    have hc := congrFun (congrFun h c.1.2.2)
      ⟨(c.1.1, c.1.2.1), c.2.1, c.2.2.1, c.2.2.2⟩
    simpa [blockAlphaMap, projA] using hc
  have hbound : ∀ x, Module.finrank F
      (LinearMap.range ((LinearMap.proj x).comp (blockAlphaMap (mu := mu) (nu := nu) s))) ≤
      (if x = x0 then 48 else 253) := by
    intro x
    by_cases hx : x = x0
    · rw [hx, ite_eq_left rfl]
      have hcomp : (LinearMap.proj x0).comp (blockAlphaMap (mu := mu) (nu := nu) s)
          = (fromLkerMap mu s x0 R0).comp (toLkerMap hdiag hR0ne) := by
        apply LinearMap.ext
        intro w
        funext p
        have hform := alpha_formula w.2 (s := s) (x0 := x0) hdiag
          p.1.1 p.1.2 x0
        show w.1.1 p.1.1 p.1.2 (x0, s) = _
        rw [hform]
        show _ = fromLkerMap mu s x0 R0 (toLkerMap hdiag hR0ne w) p
        unfold fromLkerMap toLkerMap
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Bext_blockB w.2]
      rw [hcomp]
      refine le_trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)) ?_
      have hnull := LinearMap.finrank_range_add_finrank_ker
        (fromLkerMap mu s x0 R0)
      have hL := finrank_Lker_le_48 (mu := mu) (s := s) (x0 := x0) (R0 := R0) hR0
      omega
    · rw [ite_eq_right hx]
      have hle := finrank_range_le_card_support
        ((LinearMap.proj x).comp (blockAlphaMap (mu := mu) (nu := nu) s))
        (fun p : BlockCoord x s => (x, s) ≠ p.1.1 ∧ (x, s) ≠ p.1.2 ∧
          (x, s + 2) ≠ p.1.1 ∧ (x, s + 2) ≠ p.1.2)
        (by
          intro w p hp
          simp only [not_and_or, not_not] at hp
          show w.1.1 p.1.1 p.1.2 (x, s) = 0
          apply alpha_eq_zero_of_support w.2 hx hdiag
          rcases hp with h | h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inl h.symm))
          · exact Or.inr (Or.inr (Or.inr h.symm)))
      refine le_trans hle (le_of_eq ?_)
      have hall : ∀ (x s : Fin 5),
          Fintype.card {i : BlockCoord x s // (x, s) ≠ i.1.1 ∧ (x, s) ≠ i.1.2 ∧
            (x, s + 2) ≠ i.1.1 ∧ (x, s + 2) ≠ i.1.2} = 253 := by decide
      exact hall x s
  have hle := finrank_le_sum_range (blockAlphaMap (mu := mu) (nu := nu) s) hΨ
    (fun x => if x = x0 then 48 else 253) hbound
  refine le_trans hle (le_of_eq ?_)
  have hall : ∀ x0 : Fin 5, (∑ x, if x = x0 then 48 else 253) = 1060 := by
    decide
  exact hall x0

/-! ## Case 3: every block diagonal (report §4) -/

set_option maxRecDepth 16384 in
lemma finrank_le_1050_of_diagonal {mu nu : C → C → F}
    (hmu0 : ∀ x, ¬Dev mu 0 x) (hmu1 : ∀ x, ¬Dev mu 1 x)
    (hnu3 : ∀ x, ¬Dev nu 3 x) :
    Module.finrank F (K2 mu nu) ≤ 1050 := by
  have hle := finrank_range_le_card_support (projA (mu := mu) (nu := nu) 1)
    (fun c : Coord 1 => (c.1.2.2, 0) ≠ c.1.1 ∧ (c.1.2.2, 0) ≠ c.1.2.1 ∧
      (c.1.2.2, 2) ≠ c.1.1 ∧ (c.1.2.2, 2) ≠ c.1.2.1 ∧
      (c.1.2.2, 3) ≠ c.1.1 ∧ (c.1.2.2, 3) ≠ c.1.2.1)
    (by
      intro w c hc
      simp only [not_and_or, not_not] at hc
      obtain ⟨hanti1, hanti2, hdiag1, hdiag2, hdiagA, hdiagB, hconst⟩ := w.2
      set P := c.1.1 with hP
      set Q := c.1.2.1 with hQ
      set x := c.1.2.2 with hx
      have hP1 : P ≠ (x, 1) := fun h => c.2.2.1 (by rw [← hP, ← hx]; exact h.symm)
      have hQ1 : Q ≠ (x, 1) := fun h => c.2.2.2 (by rw [← hQ, ← hx]; exact h.symm)
      show w.1.1 P Q (x, 1) = 0
      -- Step 1: `alpha^1` through `beta^3` (mu block `s = 1` diagonal).
      have hstep1 : w.1.1 P Q (x, 1)
          = -(w.1.2 P Q (x, 3) * mu (x, 1) (x, 1)) := by
        have hform := alpha_formula w.2 (s := 1) (x0 := x)
          (fun y _ => hmu1 y) P Q x
        have hmuP : mu (x, 1) P = 0 := by
          by_contra hne
          exact hmu1 x ⟨P, hP1, hne⟩
        have hmuQ : mu (x, 1) Q = 0 := by
          by_contra hne
          exact hmu1 x ⟨Q, hQ1, hne⟩
        rw [hform, hmuP, hmuQ]
        simp
      -- Step 2: `beta^3` through `alpha^0` (nu block `s = 3` diagonal),
      -- unless the pair already contains `(x, 3)`.
      have hB : w.1.2 P Q (x, 3) = 0 := by
        by_cases h3 : P = (x, 3) ∨ Q = (x, 3)
        · apply beta_eq_zero_of_diagonal_block w.2 hnu3
          rcases h3 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · push Not at h3
          have hstep2 : w.1.2 P Q (x, 3)
              = -(w.1.1 P Q (x, 0) * nu (x, 3) (x, 3)) := by
            have hform := beta_formula w.2 (s := 3) (x0 := x)
              (fun y _ => hnu3 y) P Q x
            have hnuP : nu (x, 3) P = 0 := by
              by_contra hne
              exact hnu3 x ⟨P, h3.1, hne⟩
            have hnuQ : nu (x, 3) Q = 0 := by
              by_contra hne
              exact hnu3 x ⟨Q, h3.2, hne⟩
            have e : (3 : Fin 5) + 2 = 0 := by decide
            rw [hform, hnuP, hnuQ, e]
            simp
          rw [hstep2]
          have hA0 : w.1.1 P Q (x, 0) = 0 := by
            apply alpha_eq_zero_of_diagonal_block w.2 hmu0
            rcases hc with h | h | h | h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr (Or.inl h.symm))
            · exact Or.inr (Or.inr (Or.inr h.symm))
            · exact absurd h.symm h3.1
            · exact absurd h.symm h3.2
          rw [hA0]
          simp
      rw [hstep1, hB]
      simp)
  have hfinrank : Module.finrank F (K2 mu nu)
      = Module.finrank F (LinearMap.range (projA (mu := mu) (nu := nu) 1)) :=
    (LinearMap.finrank_range_of_inj (projA_injective 1)).symm
  rw [hfinrank]
  refine le_trans hle (le_of_eq ?_)
  decide

/-! ## Main core bound -/

/-- **Core lemma.** For every field `F` and all parameters `mu, nu`, the
p=2 restricted Koszul-Z kernel has dimension at most `1060 ≤ 1103`. -/
theorem finrank_K2_le_1060 (mu nu : C → C → F) :
    Module.finrank F (K2 mu nu) ≤ 1060 := by
  by_cases h2 : (∃ s x0 x1, x0 ≠ x1 ∧ Dev mu s x0 ∧ Dev mu s x1) ∨
      (∃ s x0 x1, x0 ≠ x1 ∧ Dev nu s x0 ∧ Dev nu s x1)
  · rcases h2 with ⟨s, x0, x1, hx, ha, hb⟩ | ⟨s, x0, x1, hx, ha, hb⟩
    · have := finrank_le_972_of_two_dev (mu := mu) (nu := nu) hx ha hb
      omega
    · rw [finrank_K2_swap]
      have := finrank_le_972_of_two_dev (mu := nu) (nu := mu) hx ha hb
      omega
  by_cases h1 : (∃ s x0, Dev mu s x0 ∧ ∀ x, x ≠ x0 → ¬Dev mu s x) ∨
      (∃ s x0, Dev nu s x0 ∧ ∀ x, x ≠ x0 → ¬Dev nu s x)
  · rcases h1 with ⟨s, x0, ha, hb⟩ | ⟨s, x0, ha, hb⟩
    · exact finrank_le_1060_of_one_dev ha hb
    · rw [finrank_K2_swap]
      exact finrank_le_1060_of_one_dev (mu := nu) (nu := mu) ha hb
  · -- Every block is diagonal.
    have hall_mu : ∀ s x, ¬Dev mu s x := by
      intro s x hdev
      by_cases hex : ∃ y, y ≠ x ∧ Dev mu s y
      · obtain ⟨y, hy, hdy⟩ := hex
        exact h2 (Or.inl ⟨s, x, y, fun h => hy h.symm, hdev, hdy⟩)
      · push Not at hex
        exact h1 (Or.inl ⟨s, x, hdev, fun y hy => hex y hy⟩)
    have hall_nu : ∀ s x, ¬Dev nu s x := by
      intro s x hdev
      by_cases hex : ∃ y, y ≠ x ∧ Dev nu s y
      · obtain ⟨y, hy, hdy⟩ := hex
        exact h2 (Or.inr ⟨s, x, y, fun h => hy h.symm, hdev, hdy⟩)
      · push Not at hex
        exact h1 (Or.inr ⟨s, x, hdev, fun y hy => hex y hy⟩)
    have := finrank_le_1050_of_diagonal (fun x => hall_mu 0 x)
      (fun x => hall_mu 1 x) (fun x => hall_nu 3 x)
    omega

end Keccak197Core


/-!
# Keccak197 bridge: residual tensor `T3(mu,nu,lambda)` has CP rank at least 47

Bridge stage on top of the p=2 core lemma
(`Keccak197Core.finrank_K2_le_1060`, kernel `≤ 1060`).  The residual family
`T3(mu,nu,lambda)` (75×95×25) is the same family as in the [196,225]
build: `X75 = Fin 3 × C`, `Z25 = C`, `Y95` the sector times the 19
non-base cells `(ay,by)`, `by ≠ ay+1`, with the `phi = e_(ay,by) - e_(0,0)`
contraction and an arbitrary perturbation `lambda` on `delta = 1` rows.

Proof that `CP(T3) ≥ 47`: the p=2 Theta pattern.  Given a decomposition
with `r` terms `a_t ⊗ b_t ⊗ c_t`, choose `p0 t` with `c_t (p0 t) ≠ 0`
unless `c_t = 0`.  On the restricted row space `D` (rows `(M,N,T,delta)`,
`M < N`, `T ∉ {M,N}`, `delta ∈ {0,2}`; `dim D = 13800`), with
`A_t(M,N) = Σ_T alpha_{M,N,T} a_t(0,T) + beta_{M,N,T} a_t(2,T)`, define

  `Theta(w)_{t,{p,q}} = c_t(p0) A_t(p,q) - c_t(p) A_t(p0,q) + c_t(q) A_t(p0,p)`,

276 coordinates per term (`{p,q}` avoiding `p0`).  `Theta(w) = 0` forces
the bracket `A_t(Q,R) c_t(P) - A_t(P,R) c_t(Q) + A_t(P,Q) c_t(R)` to
vanish for every distinct triple `P Q R` (for triples containing `p0` by
definition, in general by the identity
`c(p0) Br(P,Q,R) = c(P) Br(p0,Q,R) - c(Q) Br(p0,P,R) + c(R) Br(p0,P,Q)`),
hence the p=2 Koszul-Z equations
`H_{Q,R}(P,phi) - H_{P,R}(Q,phi) + H_{P,Q}(R,phi) = 0`, where
`H_{M,N}(R,phi) = Σ_T alpha_{M,N,T} T3(0,T,phi,R) + beta_{M,N,T} T3(2,T,phi,R)`.
The entry formula gives
`H_{M,N}(R,phi) = [U2_{ay-1}(M,N,R) + V2_{by-2}(M,N,R)]
                  - [U2_{-1}(M,N,R) + V2_{-2}(M,N,R)]`,
so the Koszul equations say exactly that the spike functions `Ft`/`Gt` of
the core lemma are constant: `ker Theta ⊆ K2 mu nu`, and the core lemma
gives `dim ker Theta ≤ 1060`.  Rank-nullity: `13800 ≤ 1060 + 276 r`, so
`r ≥ 47`.
-/

namespace Keccak197Bridge

open Keccak197Core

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

/-- Cell entry of the residual family, before the `phi` contraction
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

/-- Restricted p=2 row index: `(M, N, T, delta)`, `M < N`, `T ∉ {M, N}`,
`delta ∈ {0,2}` encoded by `Bool` (`false` = `delta 0`/`alpha`,
`true` = `delta 2`/`beta`).  There are `300 * 23 * 2 = 13800` rows. -/
abbrev Row2Idx : Type :=
  {r : C × C × C × Bool // PairLT r.1 r.2.1 ∧ r.2.2.1 ≠ r.1 ∧ r.2.2.1 ≠ r.2.1}

set_option maxRecDepth 16384 in
lemma card_pairLT : Fintype.card {p : C × C // PairLT p.1 p.2} = 300 := by
  decide

def row2Equiv : Row2Idx ≃
    Bool × (Σ p : {p : C × C // PairLT p.1 p.2},
      {T : C // T ≠ p.1.1 ∧ T ≠ p.1.2}) where
  toFun r := (r.1.2.2.2, ⟨⟨(r.1.1, r.1.2.1), r.2.1⟩, ⟨r.1.2.2.1, r.2.2⟩⟩)
  invFun q := ⟨(q.2.1.1.1, q.2.1.1.2, q.2.2.1, q.1),
    q.2.1.2, q.2.2.2.1, q.2.2.2.2⟩
  left_inv r := Subtype.ext rfl
  right_inv q := rfl

lemma card_row2Idx : Fintype.card Row2Idx = 13800 := by
  rw [Fintype.card_congr row2Equiv, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_sigma]
  have hcard : ∀ p : {p : C × C // PairLT p.1 p.2},
      Fintype.card {T : C // T ≠ p.1.1 ∧ T ≠ p.1.2} = 23 := by
    intro p
    have hall : ∀ a b : C, a ≠ b →
        Fintype.card {T : C // T ≠ a ∧ T ≠ b} = 23 := by
      intro a b hab
      have hcompl : Fintype.card {T : C // ¬(T ≠ a ∧ T ≠ b)}
          = Fintype.card ({a, b} : Finset C) := by
        apply Fintype.card_congr
        refine ⟨fun T => ⟨T.1, by
          by_contra hmem
          apply T.2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
          exact ⟨fun h => hmem.1 h, fun h => hmem.2 h⟩⟩,
          fun T => ⟨T.1, by
            intro h
            have hmem := T.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with heq | heq
            · exact h.1 heq
            · exact h.2 heq⟩, fun T => Subtype.ext rfl,
          fun T => Subtype.ext rfl⟩
      have h := Fintype.card_subtype_compl (fun T : C => T ≠ a ∧ T ≠ b)
      have hpair : ({a, b} : Finset C).card = 2 := Finset.card_pair hab
      have hC : Fintype.card C = 25 := by decide
      rw [Fintype.card_coe, hpair] at hcompl
      rw [hcompl] at h
      omega
    exact hall p.1.1 p.1.2 (pairLT_ne p.2)
  rw [Finset.sum_congr rfl (fun p _ => hcard p), Finset.sum_const,
    Finset.card_univ, card_pairLT]
  norm_num

/-- Extension of a restricted row vector to all pairs, antisymmetrically
and by zero when the third index lies in the pair. -/
def PairExt (w : Row2Idx → F) (delta : Bool) (M N T : C) : F :=
  if h : PairLT M N ∧ T ≠ M ∧ T ≠ N then w ⟨(M, N, T, delta), h⟩
  else if h : PairLT N M ∧ T ≠ M ∧ T ≠ N then
    -w ⟨(N, M, T, delta), h.1, h.2.2, h.2.1⟩
  else 0

/-- `alpha_{M,N,T}` of a restricted row vector. -/
def Aof (w : Row2Idx → F) (M N T : C) : F := PairExt w false M N T

/-- `beta_{M,N,T}` of a restricted row vector. -/
def Bof (w : Row2Idx → F) (M N T : C) : F := PairExt w true M N T

lemma PairExt_add (w w' : Row2Idx → F) (delta : Bool) (M N T : C) :
    PairExt (w + w') delta M N T = PairExt w delta M N T + PairExt w' delta M N T := by
  unfold PairExt
  split_ifs <;> simp only [Pi.add_apply, add_zero]; ring

lemma PairExt_smul (r : F) (w : Row2Idx → F) (delta : Bool) (M N T : C) :
    PairExt (r • w) delta M N T = r * PairExt w delta M N T := by
  unfold PairExt
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul, mul_zero]; ring

lemma PairExt_antisym (w : Row2Idx → F) (delta : Bool) (M N T : C) :
    PairExt w delta M N T = -PairExt w delta N M T := by
  by_cases h1 : PairLT M N ∧ T ≠ M ∧ T ≠ N
  · unfold PairExt
    rw [dite_eq_left h1, dite_eq_right (fun h => pairLT_asymm h1.1 h.1),
      dite_eq_left ⟨h1.1, h1.2.2, h1.2.1⟩]
    simp
  by_cases h2 : PairLT N M ∧ T ≠ M ∧ T ≠ N
  · unfold PairExt
    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left ⟨h2.1, h2.2.2, h2.2.1⟩]
  · unfold PairExt
    rw [dite_eq_right h1, dite_eq_right h2,
      dite_eq_right (fun h => h2 ⟨h.1, h.2.2, h.2.1⟩),
      dite_eq_right (fun h => h1 ⟨h.1, h.2.2, h.2.1⟩)]
    simp

lemma PairExt_diag (w : Row2Idx → F) (delta : Bool) (M T : C) :
    PairExt w delta M M T = 0 := by
  unfold PairExt
  rw [dite_eq_right (by simp [PairLT]), dite_eq_right (by simp [PairLT])]

lemma PairExt_diag_third (w : Row2Idx → F) (delta : Bool) (M N : C) :
    PairExt w delta M N M = 0 ∧ PairExt w delta M N N = 0 := by
  constructor <;> unfold PairExt <;>
    rw [dite_eq_right (by simp), dite_eq_right (by simp)]

/-- A restricted row vector as an ambient pair `(alpha, beta)`. -/
def toW2 (w : Row2Idx → F) : W2 F := (Aof w, Bof w)

lemma toW2_add (w w' : Row2Idx → F) : toW2 (w + w') = toW2 w + toW2 w' := by
  apply Prod.ext <;> funext M N T
  · simp [toW2, Aof, PairExt_add]
  · simp [toW2, Bof, PairExt_add]

lemma toW2_smul (r : F) (w : Row2Idx → F) : toW2 (r • w) = r • toW2 w := by
  apply Prod.ext <;> funext M N T
  · simp [toW2, Aof, PairExt_smul, smul_eq_mul]
  · simp [toW2, Bof, PairExt_smul, smul_eq_mul]

lemma toW2_injective : Function.Injective (toW2 (F := F)) := by
  intro w w' h
  funext ⟨⟨M, N, T, delta⟩, hlt, hTM, hTN⟩
  cases delta
  · have h1 := congrFun (congrArg Prod.fst h) M
    have h2 := congrFun h1 N
    have h3 := congrFun h2 T
    simpa [toW2, Aof, PairExt, hlt, hTM, hTN] using h3
  · have h1 := congrFun (congrArg Prod.snd h) M
    have h2 := congrFun h1 N
    have h3 := congrFun h2 T
    simpa [toW2, Bof, PairExt, hlt, hTM, hTN] using h3

/-- `A_t(M,N) = Σ_T alpha_{M,N,T} a_t(0,T) + beta_{M,N,T} a_t(2,T)`. -/
def Acoef2 {r : ℕ} (a : Fin r → XIdx → F) (w : Row2Idx → F)
    (t : Fin r) (M N : C) : F :=
  ∑ T, (Aof w M N T * a t (0, T) + Bof w M N T * a t (2, T))

lemma Acoef2_add {r : ℕ} (a : Fin r → XIdx → F) (w w' : Row2Idx → F)
    (t : Fin r) (M N : C) :
    Acoef2 a (w + w') t M N = Acoef2 a w t M N + Acoef2 a w' t M N := by
  unfold Acoef2 Aof Bof
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  rw [PairExt_add, PairExt_add]
  ring

lemma Acoef2_smul {r : ℕ} (a : Fin r → XIdx → F) (s : F) (w : Row2Idx → F)
    (t : Fin r) (M N : C) :
    Acoef2 a (s • w) t M N = s * Acoef2 a w t M N := by
  unfold Acoef2 Aof Bof
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [PairExt_smul, PairExt_smul]
  ring

lemma Acoef2_antisym {r : ℕ} (a : Fin r → XIdx → F) (w : Row2Idx → F)
    (t : Fin r) (M N : C) :
    Acoef2 a w t M N = -Acoef2 a w t N M := by
  unfold Acoef2 Aof Bof
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro T _
  rw [PairExt_antisym w false M N T, PairExt_antisym w true M N T]
  ring

/-- The bracket `A_t(Q,R) c_t(P) - A_t(P,R) c_t(Q) + A_t(P,Q) c_t(R)`. -/
def Br {r : ℕ} (a : Fin r → XIdx → F) (c : Fin r → C → F) (w : Row2Idx → F)
    (t : Fin r) (P Q R : C) : F :=
  Acoef2 a w t Q R * c t P - Acoef2 a w t P R * c t Q +
    Acoef2 a w t P Q * c t R

lemma Br_swap12 {r : ℕ} (a : Fin r → XIdx → F) (c : Fin r → C → F)
    (w : Row2Idx → F) (t : Fin r) (P Q R : C) :
    Br a c w t Q P R = -Br a c w t P Q R := by
  unfold Br
  rw [Acoef2_antisym a w t P R, Acoef2_antisym a w t Q R,
    Acoef2_antisym a w t Q P]
  ring

lemma Br_swap23 {r : ℕ} (a : Fin r → XIdx → F) (c : Fin r → C → F)
    (w : Row2Idx → F) (t : Fin r) (P Q R : C) :
    Br a c w t P R Q = -Br a c w t P Q R := by
  unfold Br
  rw [Acoef2_antisym a w t R Q, Acoef2_antisym a w t P Q,
    Acoef2_antisym a w t P R]
  ring

/-- The Theta map: 276 coordinates per term, pairs avoiding `p0 t`. -/
def theta2 {r : ℕ} (a : Fin r → XIdx → F) (c : Fin r → C → F)
    (p0 : Fin r → C) :
    (Row2Idx → F) →ₗ[F]
      ((Σ t : Fin r, {p : C × C // PairLT p.1 p.2 ∧ p.1 ≠ p0 t ∧ p.2 ≠ p0 t}) → F) where
  toFun w coord :=
    c coord.1 (p0 coord.1) * Acoef2 a w coord.1 coord.2.1.1 coord.2.1.2 -
      c coord.1 coord.2.1.1 * Acoef2 a w coord.1 (p0 coord.1) coord.2.1.2 +
      c coord.1 coord.2.1.2 * Acoef2 a w coord.1 (p0 coord.1) coord.2.1.1
  map_add' w w' := by
    funext ⟨t, ⟨p, hp⟩⟩
    show c t (p0 t) * Acoef2 a (w + w') t p.1 p.2 -
        c t p.1 * Acoef2 a (w + w') t (p0 t) p.2 +
        c t p.2 * Acoef2 a (w + w') t (p0 t) p.1 = _
    rw [Acoef2_add, Acoef2_add, Acoef2_add]
    simp only [Pi.add_apply]
    ring
  map_smul' s w := by
    funext ⟨t, ⟨p, hp⟩⟩
    show c t (p0 t) * Acoef2 a (s • w) t p.1 p.2 -
        c t p.1 * Acoef2 a (s • w) t (p0 t) p.2 +
        c t p.2 * Acoef2 a (s • w) t (p0 t) p.1 = _
    rw [Acoef2_smul, Acoef2_smul, Acoef2_smul]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `Theta(w) = 0` forces every term's bracket to vanish on distinct
triples. -/
lemma bracket_eq_zero_of_ker {r : ℕ} {a : Fin r → XIdx → F}
    {c : Fin r → C → F} {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    {w : Row2Idx → F} (hw : w ∈ LinearMap.ker (theta2 a c p0))
    (t : Fin r) {P Q R : C} (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    Br a c w t P Q R = 0 := by
  rcases hp0 t with hc0 | hcz
  · have hcoord : ∀ Q R : C, Q ≠ p0 t → R ≠ p0 t → Q ≠ R →
        Br a c w t (p0 t) Q R = 0 := by
      intro Q R hQ hR hQR
      rcases pairLT_trichotomy Q R with hlt | heq | hgt
      · have h := congrFun (LinearMap.mem_ker.mp hw)
          ⟨t, ⟨(Q, R), hlt, hQ, hR⟩⟩
        simp only [theta2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
        unfold Br
        linear_combination h
      · exact absurd heq hQR
      · have h := congrFun (LinearMap.mem_ker.mp hw)
          ⟨t, ⟨(R, Q), hgt, hR, hQ⟩⟩
        simp only [theta2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
        have hBr : Br a c w t (p0 t) R Q = 0 := by
          unfold Br
          linear_combination h
        rw [Br_swap23] at hBr
        exact neg_eq_zero.mp hBr
    by_cases hP : P = p0 t
    · subst hP
      exact hcoord Q R (fun h => hPQ h.symm) (fun h => hPR h.symm) hQR
    by_cases hQ : Q = p0 t
    · subst hQ
      have e := Br_swap12 a c w t P (p0 t) R
      have hc := hcoord P R (fun h => hPQ h) (fun h => hQR h.symm)
        (fun h => hPR h)
      linear_combination e - hc
    by_cases hR : R = p0 t
    · subst hR
      have e1 := Br_swap23 a c w t P Q (p0 t)
      have e2 := Br_swap12 a c w t P (p0 t) Q
      have hc := hcoord P Q (fun h => hPR h) (fun h => hQR h) hPQ
      linear_combination hc + e1 - e2
    · have h1 := hcoord Q R hQ hR hQR
      have h2 := hcoord P R hP hR hPR
      have h3 := hcoord P Q hP hQ hPQ
      have hmul : c t (p0 t) * Br a c w t P Q R = 0 := by
        unfold Br at h1 h2 h3 ⊢
        linear_combination c t P * h1 - c t Q * h2 + c t R * h3
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hc0
      · exact h
  · unfold Br
    rw [hcz P, hcz Q, hcz R]
    simp

/-- `H_{M,N}(R,phi)`: contraction of the restricted rows at the pair
`(M,N)` with the `R`-slice of `T3` at `phi`. -/
def H2 (mu nu : C → C → F) (lam : C → YIdx → C → F) (w : Row2Idx → F)
    (M N R : C) (y : YIdx) : F :=
  ∑ T, (Aof w M N T * T3 mu nu lam (0, T) y R +
    Bof w M N T * T3 mu nu lam (2, T) y R)

/-- `U2_x(M,N,R) = beta_{M,N,(x,s+2)} mu_(x,s),R + [R=(x,s)] alpha_{M,N,R}`. -/
def U2 (mu : C → C → F) (w : Row2Idx → F) (s : Fin 5) (M N R : C)
    (x : Fin 5) : F :=
  Bof w M N (x, s + 2) * mu (x, s) R + (if R = (x, s) then Aof w M N R else 0)

/-- `V2_x(M,N,R) = alpha_{M,N,(x,s+2)} nu_(x,s),R + [R=(x,s)] beta_{M,N,R}`. -/
def V2 (nu : C → C → F) (w : Row2Idx → F) (s : Fin 5) (M N R : C)
    (x : Fin 5) : F :=
  Aof w M N (x, s + 2) * nu (x, s) R + (if R = (x, s) then Bof w M N R else 0)

lemma fin5_add_one_sub_one (x : Fin 5) : x + 1 - 1 = x := by
  revert x; decide

lemma fin5_add_two_sub_two (x : Fin 5) : x + 2 - 2 = x := by
  revert x; decide

lemma sum_mul_ite_eq (f : C → F) (b : C) (v : F) :
    (∑ i, f i * (if i = b then v else 0)) = f b * v := by
  simp [mul_ite, Finset.sum_ite_eq']

lemma sum_spike (f : C → F) (Q : C) (cond : Prop) [Decidable cond] :
    (∑ i, f i * (if i = Q ∧ cond then (1 : F) else 0)) =
      if cond then f Q else 0 := by
  by_cases h : cond <;> simp [h, mul_ite, Finset.sum_ite_eq']

/-- The cell-level identity: contracting the restricted rows at the pair
`(M,N)` with one cell `(ay,by)` of sector `s` gives
`U2_{ay-1}(M,N,R) + V2_{by-2}(M,N,R)`. -/
lemma cellSum2 (mu nu : C → C → F) (w : Row2Idx → F) (M N R : C)
    (s ay byv : Fin 5) :
    (∑ T, (Aof w M N T * cell mu nu 0 T s ay byv R +
        Bof w M N T * cell mu nu 2 T s ay byv R)) =
      U2 mu w s M N R (ay - 1) + V2 nu w s M N R (byv - 2) := by
  have hsplit :
      (∑ T, (Aof w M N T * cell mu nu 0 T s ay byv R +
          Bof w M N T * cell mu nu 2 T s ay byv R)) =
        (∑ T, Aof w M N T *
            (if T = R ∧ (s = R.2 ∧ ay = R.1 + 1) then (1 : F) else 0)) +
        (∑ T, Aof w M N T *
            (if T = (byv - 2, s + 2) then nu (byv - 2, s) R else 0)) +
        (∑ T, Bof w M N T *
            (if T = R ∧ (s = R.2 ∧ byv = R.1 + 2) then (1 : F) else 0)) +
        (∑ T, Bof w M N T *
            (if T = (ay - 1, s + 2) then mu (ay - 1, s) R else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    unfold cell
    simp only [show ¬((0 : Fin 3) = 2) by decide,
      show ¬((2 : Fin 3) = 0) by decide, ite_true, ite_false]
    ring
  rw [hsplit, sum_spike, sum_mul_ite_eq, sum_spike, sum_mul_ite_eq]
  have hU : (R = (ay - 1, s)) ↔ (s = R.2 ∧ ay = R.1 + 1) := by
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine ⟨h2.symm, ?_⟩
      calc ay = ay - 1 + 1 := (by decide : ∀ ay : Fin 5, ay = ay - 1 + 1) ay
        _ = R.1 + 1 := congrArg (· + 1) h1.symm
    · rintro ⟨h2, h1⟩
      apply Prod.ext
      · show R.1 = ay - 1
        rw [h1, fin5_add_one_sub_one]
      · exact h2.symm
  have hV : (R = (byv - 2, s)) ↔ (s = R.2 ∧ byv = R.1 + 2) := by
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine ⟨h2.symm, ?_⟩
      calc byv = byv - 2 + 2 := (by decide : ∀ byv : Fin 5, byv = byv - 2 + 2) byv
        _ = R.1 + 2 := congrArg (· + 2) h1.symm
    · rintro ⟨h2, h1⟩
      apply Prod.ext
      · show R.1 = byv - 2
        rw [h1, fin5_add_two_sub_two]
      · exact h2.symm
  unfold U2 V2
  simp only [← hU, ← hV]
  ring

/-- `H2` in closed form: the `phi` contraction is the difference of the
cell values at `(ay,by)` and at the base cell `(0,0)`. -/
lemma H2_eq (mu nu : C → C → F) (lam : C → YIdx → C → F) (w : Row2Idx → F)
    (M N R : C) (y : YIdx) :
    H2 mu nu lam w M N R y =
      (U2 mu w y.1.1 M N R (y.1.2.1 - 1) +
        V2 nu w y.1.1 M N R (y.1.2.2 - 2)) -
      (U2 mu w y.1.1 M N R (0 - 1) +
        V2 nu w y.1.1 M N R (0 - 2)) := by
  have hH : H2 mu nu lam w M N R y =
      (∑ T, (Aof w M N T * cell mu nu 0 T y.1.1 y.1.2.1 y.1.2.2 R +
          Bof w M N T * cell mu nu 2 T y.1.1 y.1.2.1 y.1.2.2 R)) -
      (∑ T, (Aof w M N T * cell mu nu 0 T y.1.1 0 0 R +
          Bof w M N T * cell mu nu 2 T y.1.1 0 0 R)) := by
    unfold H2
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    unfold T3
    dsimp only
    simp only [show ¬((0 : Fin 3) = 1) by decide, show ¬((2 : Fin 3) = 1) by decide,
      ite_false, add_zero]
    ring
  rw [hH, cellSum2, cellSum2]

/-- Under a CP decomposition, `H2_{M,N}(R,phi) = Σ_t A_t(M,N) b_t(phi) c_t(R)`. -/
lemma H2_decomp {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q)
    (w : Row2Idx → F) (M N R : C) (y : YIdx) :
    H2 mu nu lam w M N R y = ∑ t, Acoef2 a w t M N * b t y * c t R := by
  unfold H2
  have h1 : ∀ T : C,
      Aof w M N T * T3 mu nu lam (0, T) y R +
          Bof w M N T * T3 mu nu lam (2, T) y R =
        ∑ t, (Aof w M N T * (a t (0, T) * b t y * c t R) +
          Bof w M N T * (a t (2, T) * b t y * c t R)) := by
    intro T
    rw [hT (0, T) y R, hT (2, T) y R, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun T _ => h1 T), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold Acoef2
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T _
  ring

/-- The spike function `Ft` as the alternating sum of `U2`. -/
lemma Ft_eq_U2_alt (mu : C → C → F) (w : Row2Idx → F) (s : Fin 5)
    (P Q R : C) (x : Fin 5) :
    Ft mu (toW2 w) s P Q R x =
      U2 mu w s Q R P x - U2 mu w s P R Q x + U2 mu w s P Q R x := by
  have hd1 : ∀ (d : Bool) (M N : C), PairExt w d M N M = 0 :=
    fun d M N => (PairExt_diag_third w d M N).1
  have hd2 : ∀ (d : Bool) (M N : C), PairExt w d M N N = 0 :=
    fun d M N => (PairExt_diag_third w d M N).2
  unfold Ft U2 toW2 Aof Bof
  by_cases hP : (x, s) = P <;> by_cases hQ : (x, s) = Q <;>
    by_cases hR : (x, s) = R <;>
    simp only [hP, hQ, hR, ↓reduceIte] <;>
    split_ifs <;> subst_vars <;> simp_all [PairExt_diag] <;> ring

/-- The spike function `Gt` as the alternating sum of `V2`. -/
lemma Gt_eq_V2_alt (nu : C → C → F) (w : Row2Idx → F) (s : Fin 5)
    (P Q R : C) (x : Fin 5) :
    Gt nu (toW2 w) s P Q R x =
      V2 nu w s Q R P x - V2 nu w s P R Q x + V2 nu w s P Q R x := by
  have hd1 : ∀ (d : Bool) (M N : C), PairExt w d M N M = 0 :=
    fun d M N => (PairExt_diag_third w d M N).1
  have hd2 : ∀ (d : Bool) (M N : C), PairExt w d M N N = 0 :=
    fun d M N => (PairExt_diag_third w d M N).2
  unfold Gt V2 toW2 Aof Bof
  by_cases hP : (x, s) = P <;> by_cases hQ : (x, s) = Q <;>
    by_cases hR : (x, s) = R <;>
    simp only [hP, hQ, hR, ↓reduceIte] <;>
    split_ifs <;> subst_vars <;> simp_all [PairExt_diag] <;> ring

/-- `ker Theta ⊆ K2 mu nu`: the Koszul equations plus the `H2` closed
form give constancy of the spike functions. -/
lemma isKer2_of_ker {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q)
    {w : Row2Idx → F} (hw : w ∈ LinearMap.ker (theta2 a c p0)) :
    IsKer2 mu nu (toW2 w) := by
  refine ⟨fun P Q T => ?_, fun P Q T => ?_, fun P T => ?_, fun P T => ?_,
    fun P Q => ⟨?_, ?_⟩, fun P Q => ⟨?_, ?_⟩, fun s P Q R hPQ hPR hQR => ?_⟩
  · exact PairExt_antisym w false P Q T
  · exact PairExt_antisym w true P Q T
  · exact PairExt_diag w false P T
  · exact PairExt_diag w true P T
  · exact (PairExt_diag_third w false P Q).1
  · exact (PairExt_diag_third w false P Q).2
  · exact (PairExt_diag_third w true P Q).1
  · exact (PairExt_diag_third w true P Q).2
  · -- Koszul equation in sector `s`, from the bracket vanishing.
    have hkos : ∀ y : YIdx,
        H2 mu nu lam w Q R P y - H2 mu nu lam w P R Q y +
          H2 mu nu lam w P Q R y = 0 := by
      intro y
      rw [H2_decomp hT, H2_decomp hT, H2_decomp hT,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro t _
      have hbr := bracket_eq_zero_of_ker hp0 hw t hPQ hPR hQR
      unfold Br at hbr
      linear_combination b t y * hbr
    have heq : ∀ ay byv : Fin 5, byv ≠ ay + 1 →
        (Ft mu (toW2 w) s P Q R (ay - 1) + Gt nu (toW2 w) s P Q R (byv - 2)) =
        (Ft mu (toW2 w) s P Q R (0 - 1) + Gt nu (toW2 w) s P Q R (0 - 2)) := by
      intro ay byv hby
      by_cases hbase : ay = 0 ∧ byv = 0
      · rw [hbase.1, hbase.2]
      · have hk := hkos ⟨(s, ay, byv), hby, hbase⟩
        rw [H2_eq, H2_eq, H2_eq] at hk
        dsimp only at hk
        rw [Ft_eq_U2_alt, Gt_eq_V2_alt, Ft_eq_U2_alt, Gt_eq_V2_alt]
        linear_combination hk
    have hfconst : ∀ x x' : Fin 5,
        Ft mu (toW2 w) s P Q R x = Ft mu (toW2 w) s P Q R x' := by
      intro x x'
      obtain ⟨x'', hx''x, hx''x'⟩ := exists_ne_ne_fin5 x x'
      have hcond : ∀ u : Fin 5, x'' ≠ u → x'' + 2 ≠ (u + 1) + 1 := by
        intro u hu
        have hall : ∀ (u x'' : Fin 5), x'' ≠ u → x'' + 2 ≠ (u + 1) + 1 := by
          decide
        exact hall u x'' hu
      have h1 := heq (x + 1) (x'' + 2) (hcond x hx''x)
      have h2 := heq (x' + 1) (x'' + 2) (hcond x' hx''x')
      rw [fin5_add_one_sub_one, fin5_add_two_sub_two] at h1
      rw [fin5_add_one_sub_one, fin5_add_two_sub_two] at h2
      linear_combination h1 - h2
    have hgconst : ∀ x x' : Fin 5,
        Gt nu (toW2 w) s P Q R x = Gt nu (toW2 w) s P Q R x' := by
      intro x x'
      obtain ⟨z, hzx, hzx'⟩ := exists_ne_ne_fin5 x x'
      have hcond : ∀ u : Fin 5, z ≠ u → u + 2 ≠ (z + 1) + 1 := by
        intro u hu
        have hall : ∀ (u z : Fin 5), z ≠ u → u + 2 ≠ (z + 1) + 1 := by
          decide
        exact hall u z hu
      have h1 := heq (z + 1) (x + 2) (hcond x hzx)
      have h2 := heq (z + 1) (x' + 2) (hcond x' hzx')
      rw [fin5_add_one_sub_one, fin5_add_two_sub_two] at h1
      rw [fin5_add_one_sub_one, fin5_add_two_sub_two] at h2
      linear_combination h1 - h2
    exact ⟨hfconst, hgconst⟩

/-- The inclusion `ker Theta → K2 mu nu`, injective via `toW2`. -/
def kerToK2 {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q) :
    (LinearMap.ker (theta2 a c p0)) →ₗ[F] K2 mu nu where
  toFun w := ⟨toW2 w.1, isKer2_of_ker hp0 hT w.2⟩
  map_add' w w' := by
    apply Subtype.ext
    show toW2 (w.1 + w'.1) = toW2 w.1 + toW2 w'.1
    exact toW2_add w.1 w'.1
  map_smul' s w := by
    apply Subtype.ext
    show toW2 (s • w.1) = s • toW2 w.1
    exact toW2_smul s w.1

lemma kerToK2_injective {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q) :
    Function.Injective (kerToK2 hp0 hT) := by
  intro w w' h
  apply Subtype.ext
  apply toW2_injective
  have h2 := congrArg Subtype.val h
  exact h2

set_option maxRecDepth 16384 in
/-- **Bridge theorem.** For every field `F` and all parameters
`mu, nu, lambda`, the residual tensor `T3(mu,nu,lambda)` has CP rank
at least 47: any decomposition with `r` terms has `47 ≤ r`. -/
theorem cp_ge_47 (mu nu : C → C → F) (lam : C → YIdx → C → F)
    {r : ℕ} (h : CPRankLE mu nu lam r) : 47 ≤ r := by
  obtain ⟨a, b, c, hT⟩ := h
  have hchoice : ∀ t : Fin r, ∃ p : C, c t p ≠ 0 ∨ ∀ P, c t P = 0 := by
    intro t
    by_cases hex : ∃ p, c t p ≠ 0
    · obtain ⟨p, hp⟩ := hex
      exact ⟨p, Or.inl hp⟩
    · push Not at hex
      exact ⟨(0, 0), Or.inr hex⟩
  choose p0 hp0 using hchoice
  have hker : Module.finrank F (LinearMap.ker (theta2 a c p0)) ≤ 1060 :=
    le_trans
      (LinearMap.finrank_le_finrank_of_injective (f := kerToK2 hp0 hT)
        (kerToK2_injective hp0 hT))
      (finrank_K2_le_1060 mu nu)
  have hdom : Module.finrank F (Row2Idx → F) = 13800 := by
    rw [Module.finrank_fintype_fun_eq_card, card_row2Idx]
  have hcod : Module.finrank F
      ((Σ t : Fin r, {p : C × C // PairLT p.1 p.2 ∧ p.1 ≠ p0 t ∧ p.2 ≠ p0 t}) → F)
      = 276 * r := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    have hcard : ∀ t : Fin r,
        Fintype.card {p : C × C // PairLT p.1 p.2 ∧ p.1 ≠ p0 t ∧ p.2 ≠ p0 t}
          = 276 := by
      intro t
      have hall : ∀ q : C,
          Fintype.card {p : C × C // PairLT p.1 p.2 ∧ p.1 ≠ q ∧ p.2 ≠ q}
            = 276 := by
        intro q
        revert q
        decide
      exact hall (p0 t)
    simp [hcard, Finset.sum_const, Finset.card_univ, mul_comm]
  have hrange : Module.finrank F (LinearMap.range (theta2 a c p0)) ≤ 276 * r :=
    le_trans (Submodule.finrank_le (LinearMap.range (theta2 a c p0))) (le_of_eq hcod)
  have hnull := LinearMap.finrank_range_add_finrank_ker (theta2 a c p0)
  omega

end Keccak197Bridge



/-!
# Keccak197 elimination: `tCore` (125×125×100) eliminates 150 to `T3(mu,nu,lambda)`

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
`Keccak197Bridge.T3 mu nu lam` (75×95×25), so `cp_ge_47` gives
`CP(tCore) ≥ 150 + 47 = 197` over every field.
-/

namespace Keccak197Elim

open Keccak197Core Keccak197Bridge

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
(frontier197 §2): nonzero only for `x = x0`, `y = y0`, with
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

/-- **Elimination theorem.** `CP(tCore) ≥ 197` over every field:
150 eliminations land in `T3(mu,nu,lambda)`, which has CP rank
at least 46 by the bridge theorem. -/
theorem cp_tCore_ge_197 {r : ℕ} (h : CPle (tCore (F := F)) r) :
    197 ≤ r := by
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
  have h47 : 47 ≤ s5 := cp_ge_47 (muOf η) (nuOf η) (lamOf θ)
    ⟨a, b, c, hT3'⟩
  omega

/-- `CP(Wpair restricted to d12Of) ≥ 197` over every field. -/
theorem cp_Wpair_restriction_ge_197 {r : ℕ}
    (h : CPle (fun (X : X125) (Y : Y125) (Z : Z100) => Wpair F X Y
      (0, -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).1,
        -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).2)) r) :
    197 ≤ r :=
  cp_tCore_ge_197 (CPle.congr (fun X Y Z => (tCore_eq_Wpair X Y Z).symm) h)

end Keccak197Elim

/-! ## Lower bound 197 over every nontrivial commutative ring -/

lemma lower197_field {F : Type*} [Field F] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → F)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → F)
    (hcp : ∀ X Y Z, Wpair F X Y Z = ∑ t, f t X * g t Y * h t Z) :
    197 ≤ r :=
  Keccak197Elim.cp_Wpair_restriction_ge_197
    ⟨f, g, fun t Z => h t (0, -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).1,
        -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).2),
      fun X Y Z => hcp X Y (0, -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).1,
        -(d12Of Z.1.1 Z.1.2 Z.2.1 Z.2.2).2)⟩

lemma lower197 {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ}
    (f g : Fin r → (Fin 5 × Fin 5 × Fin 5) → R)
    (h : Fin r → (Fin 64 × Fin 64 × Fin 64) → R)
    (hcp : ∀ X Y Z, Wpair R X Y Z = ∑ t, f t X * g t Y * h t Z) :
    197 ≤ r := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  letI := hM
  letI := Ideal.Quotient.field M
  set φ := Ideal.Quotient.mk M with hφ
  refine lower197_field (fun t X => φ (f t X)) (fun t Y => φ (g t Y))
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
    ∃ n, 197 ≤ n ∧ n ≤ 225 ∧ ∀ r,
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
    exact lower197 f g h hcp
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
`n` with `197 ≤ n ≤ 225`, sharpening the previously merged paired
frontier `[196, 225]`, and the same minimum governs the terminal
extension `K` that sums both input depths against two independent
weight vectors, the paired evaluator form used by Keccak GKR layer
reductions.  The lower bound restricts `W` to the 100 depth-offset
pairs `d12Of x0 y0 b1 b2`; 150 narrow pivot substitutions
(50 + 25 + 25 + 50 by mode) eliminate into the residual family
`T3(mu, nu, lambda)` (75 x 95 x 25), whose p=2 Koszul-Z flattening
has rank at least 12740 (restricted kernel at most 1060 for all
parameters, on a 13800-dimensional restricted row space) while each
separable term contributes at most 276, so the residual needs at
least 47 terms and `W` at least `150 + 47 = 197` over every field,
hence over every nontrivial commutative ring by reduction modulo a
maximal ideal.  The upper end 225 is the paired three-tap
construction.  The exact minimum inside `[197, 225]` remains open. -/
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
      ∃ n, 197 ≤ n ∧ n ≤ 225 ∧ ∀ r, (cp W r ↔ n ≤ r) ∧ (cp K r ↔ n ≤ r)) := by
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
