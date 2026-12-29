import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# ComBound growth at one call: kappa 1 >= 3/|Y| for salted Merkle depth >= 2

Pinned VCVio (commit de1c84d6): `Quantum.ComBound` bounds the ordinary
commutation error `comError` and the checked-read error by `kappa t` for
`t`-query programs. PR #5142 lower-bounded every valid `kappa` by twice the
zero-call instability using zero-call witnesses and stated verbatim that
nothing is proved about growth with `t`. This file proves growth at `t = 1`:
a one-query witness (coherent call on a difference of answer states, then a
local preparation correlating the extraction tuple with the answer) has
commutation error exactly a flip average over the one-entry databases the
call creates, and for salted Merkle extraction of depth at least two that
average is at least `3 / |Y|`, above the zero-call constant `2 / |Y|`.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace Contribution
open Quantum OracleSpec

universe v w

/-- The squared norm of a combination of distinct basis vectors is the sum of the squared
coefficients. -/
theorem sum_norm_sq_sum_single {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (idx : J → ι) (hinj : Function.Injective idx) (c : J → ℂ) :
    ∑ b, ‖(∑ j, c j • (Pi.single (idx j) (1 : ℂ) : ι → ℂ)) b‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  classical
  have h1 : ∀ j, (∑ j', c j' • (Pi.single (idx j') (1 : ℂ) : ι → ℂ)) (idx j) = c j := by
    intro j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hinj.ne hj'.symm]
    · simp
  have h0 : ∀ b, b ∉ Finset.univ.image idx →
      (∑ j', c j' • (Pi.single (idx j') (1 : ℂ) : ι → ℂ)) b = 0 := by
    intro b hb
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : b ≠ idx j := fun h ↦ hb (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
    simp [this]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))
    (fun b _ hb ↦ by rw [h0 b hb]; simp), Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h1]

section lift

variable {n A R : Type*} [DecidableEq R]

/-- A vector on the factor `A`, placed at the basis state `r` of the rest `R`. -/
def lift (e : n ≃ A × R) (r : R) : (A → ℂ) →ₗ[ℂ] (n → ℂ) where
  toFun f := fun a ↦ if (e a).2 = r then f (e a).1 else 0
  map_add' f g := by
    funext a
    by_cases h : (e a).2 = r <;> simp [h]
  map_smul' c f := by
    funext a
    by_cases h : (e a).2 = r <;> simp [h]

theorem lift_apply (e : n ≃ A × R) (r : R) (f : A → ℂ) (a : n) :
    lift e r f a = if (e a).2 = r then f (e a).1 else 0 :=
  rfl

/-- A basis vector on the factor is placed at a basis vector of the register. -/
theorem lift_single [DecidableEq n] [DecidableEq A] (e : n ≃ A × R) (r : R) (a' : A) :
    lift e r (Pi.single a' (1 : ℂ)) = Pi.single (e.symm (a', r)) 1 := by
  funext a
  have h : a = e.symm (a', r) ↔ (e a).1 = a' ∧ (e a).2 = r := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
  by_cases h1 : (e a).2 = r <;> by_cases h2 : (e a).1 = a' <;>
    simp [lift_apply, Pi.single_apply, h, h1, h2]

/-- A basis vector of the register is a placed basis vector of the factor. -/
theorem single_eq_lift [DecidableEq n] [DecidableEq A] (e : n ≃ A × R) (b : n) :
    (Pi.single b (1 : ℂ) : n → ℂ) = lift e (e b).2 (Pi.single (e b).1 1) := by
  rw [lift_single, Prod.mk.eta, Equiv.symm_apply_apply]

/-- A matrix on the factor acts on a placed vector by acting on the vector. -/
theorem onFactor_mulVec_lift [Fintype n] [Fintype A] [Fintype R] (e : n ≃ A × R)
    (M : Matrix A A ℂ) (r : R) (f : A → ℂ) :
    onFactor e M *ᵥ lift e r f = lift e r (M *ᵥ f) := by
  funext a
  rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [onFactor_apply, lift_apply, Equiv.apply_symm_apply, Matrix.mulVec, dotProduct]
  by_cases h : (e a).2 = r
  · simp [h]
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
    by_cases h1 : (e a).2 = r'
    · have h2 : ¬ r' = r := fun h2 ↦ h (h1.trans h2)
      simp [h2]
    · simp [h1]

/-- A pure state next to a basis state is the pure state of the lifted vector. -/
theorem vecMulVec_kronecker_single {A B : Type} [DecidableEq B] (a : A → ℂ) (b : B) :
    kroneckerMap (fun x1 x2 ↦ x1 * x2) (vecMulVec a (star a)) (Matrix.single b b (1 : ℂ)) =
      vecMulVec (lift (Equiv.refl (A × B)) b a) (star (lift (Equiv.refl (A × B)) b a)) := by
  ext ⟨p, t⟩ ⟨p', t'⟩
  simp only [kroneckerMap_apply, vecMulVec_apply, Matrix.single_apply, lift_apply,
    Equiv.refl_apply, Pi.star_apply]
  by_cases h1 : t = b <;> by_cases h2 : t' = b
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1]

end lift

section oracle

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- **One call at an empty cell, on a difference of two answer-register states.** The cell is
filled with certainty: the part that would leave it empty cancels. -/
theorem compressedOracle_mulVec_sub {x : X} (y₁ y₂ : Y) {D : Database X Y} (h : D x = none) :
    compressedOracle X Y *ᵥ (Pi.single ((x, y₁), D) 1 - Pi.single ((x, y₂), D) 1) =
      cellAmp Y • ∑ a : Y, ((Pi.single ((x, y₁ + a), Function.update D x (some a)) 1 :
          (X × Y) × Database X Y → ℂ) -
        Pi.single ((x, y₂ + a), Function.update D x (some a)) 1) := by
  have key : ∀ y : Y, compressedOracle X Y *ᵥ Pi.single ((x, y), D) 1 =
      ((Fintype.card Y : ℂ)⁻¹ • ∑ y' : Y, (Pi.single ((x, y'), D) 1 :
          (X × Y) × Database X Y → ℂ)) +
        (cellAmp Y • ∑ a : Y, (Pi.single ((x, y + a), Function.update D x (some a)) 1 :
          (X × Y) × Database X Y → ℂ)) -
        ((Fintype.card Y : ℂ)⁻¹ * cellAmp Y) • ∑ a : Y, ∑ y' : Y,
          (Pi.single ((x, y'), Function.update D x (some a)) 1 :
            (X × Y) × Database X Y → ℂ) := by
    intro y
    rw [compressedOracle_mulVec_single_of_eq_none y h, Finset.sum_add_distrib]
    have e1 : ∑ v : Y, (Fintype.card Y : ℂ)⁻¹ •
        (Pi.single ((x, y + v), D) 1 : (X × Y) × Database X Y → ℂ) =
        (Fintype.card Y : ℂ)⁻¹ • ∑ y' : Y, (Pi.single ((x, y'), D) 1 :
          (X × Y) × Database X Y → ℂ) := by
      rw [Finset.smul_sum]
      exact Equiv.sum_comp (Equiv.addLeft y) fun y' ↦ (Fintype.card Y : ℂ)⁻¹ •
        (Pi.single ((x, y'), D) 1 : (X × Y) × Database X Y → ℂ)
    have e2 : ∑ v : Y, ∑ v'' : Y,
        (((if v'' = v then 1 else 0) - (Fintype.card Y : ℂ)⁻¹) * cellAmp Y) •
          (Pi.single ((x, y + v), Function.update D x (some v'')) 1 :
            (X × Y) × Database X Y → ℂ) =
        (cellAmp Y • ∑ a : Y, (Pi.single ((x, y + a), Function.update D x (some a)) 1 :
          (X × Y) × Database X Y → ℂ)) -
        ((Fintype.card Y : ℂ)⁻¹ * cellAmp Y) • ∑ a : Y, ∑ y' : Y,
          (Pi.single ((x, y'), Function.update D x (some a)) 1 :
            (X × Y) × Database X Y → ℂ) := by
      simp only [sub_mul, sub_smul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ite_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact Equiv.sum_comp (Equiv.addLeft y) fun y' ↦ ((Fintype.card Y : ℂ)⁻¹ * cellAmp Y) •
        (Pi.single ((x, y'), Function.update D x (some a)) 1 : (X × Y) × Database X Y → ℂ)
    rw [e1, e2, add_sub_assoc]
  rw [Matrix.mulVec_sub, key y₁, key y₂, Finset.sum_sub_distrib, smul_sub]
  abel

end oracle


section vc

variable {k : ℕ} {X Y Cm Z N : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  [Fintype N] [DecidableEq N] {Dm : Fin k → Type}

/-- The families of databases with the cell `x₀` of database `i` filled with `a`. -/
def fill (S : Fin k → Database X Y) (i : Fin k) (x₀ : X) (a : Y) : Fin k → Database X Y :=
  Function.update S i (Function.update (S i) x₀ (some a))

omit [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
theorem fill_injective (S : Fin k → Database X Y) (i : Fin k) (x₀ : X) :
    Function.Injective (fill S i x₀) := by
  intro a a' h
  have h1 := congrFun (congrFun h i) x₀
  simpa [fill] using h1

/-- One call of port `i` at an empty cell, on a difference of two answer-register states. -/
theorem vcU_mulVec_sub (i : Fin k) (x₀ : X) (y₁ y₂ : Y) (S : Fin k → Database X Y)
    (hS : S i x₀ = none) :
    onFactor (splitAt (X × Y) (Database X Y) i) (compressedOracle X Y) *ᵥ
        ((Pi.single ((x₀, y₁), S) 1 : (X × Y) × (Fin k → Database X Y) → ℂ) -
          Pi.single ((x₀, y₂), S) 1) =
      cellAmp Y • ∑ a : Y, ((Pi.single ((x₀, y₁ + a), fill S i x₀ a) 1 :
          (X × Y) × (Fin k → Database X Y) → ℂ) - Pi.single ((x₀, y₂ + a), fill S i x₀ a) 1) := by
  have hsym : ∀ (y : Y) (D' : Database X Y),
      (splitAt (X × Y) (Database X Y) i).symm (((x₀, y), D'), fun j ↦ S j.1) =
        ((x₀, y), Function.update S i D') := by
    intro y D'
    rw [Equiv.symm_apply_eq, splitAt_apply]
    refine Prod.ext (Prod.ext rfl (by simp)) (funext fun j ↦ ?_)
    simp [Function.update_of_ne j.2]
  rw [single_eq_lift (splitAt (X × Y) (Database X Y) i) ((x₀, y₁), S),
    single_eq_lift (splitAt (X × Y) (Database X Y) i) ((x₀, y₂), S)]
  simp only [splitAt_apply]
  rw [← map_sub, onFactor_mulVec_lift, compressedOracle_mulVec_sub y₁ y₂ hS, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sub, lift_single, lift_single, hsym, hsym]
  rfl

variable (X Y Cm Z N) in
/-- The output register of a P2 program and the private register of the `k` compressed oracles,
as a plain type. -/
abbrev Reg (k : ℕ) : Type :=
  (((X × Y) × (TpIC k Cm × Z)) × N) × (Fin k → Database X Y)

/-- Equality on the register is decidable (the instance search does not reach this depth). -/
instance instDecidableEqReg : DecidableEq (Reg X Y Cm Z N k) :=
  instDecidableEqProd

/-- A basis state of the register. -/
abbrev bas (x : X) (y : Y) (tic : TpIC k Cm) (z : Z) (e : N) (S : Fin k → Database X Y) :
    Reg X Y Cm Z N k :=
  ((((x, y), (tic, z)), e), S)

variable (Cm Z N) in
/-- The oracle port of the commutation defect. -/
noncomputable abbrev oPort (i : Fin k) : Matrix (Reg X Y Cm Z N k) (Reg X Y Cm Z N k) ℂ :=
  onFactor (slotFst₃ (X × Y) (TpIC k Cm × Z) N (Fin k → Database X Y))
    (onFactor (splitAt (X × Y) (Database X Y) i) (compressedOracle X Y))

omit [AddGroup Z] in
/-- The oracle port of the commutation defect, on a difference of two answer-register states
at an empty cell. -/
theorem oPort_mulVec_sub (i : Fin k) (x₀ : X) (y₁ y₂ : Y) (tic : TpIC k Cm) (z : Z)
    (e : N) (S : Fin k → Database X Y) (hS : S i x₀ = none) :
    oPort Cm Z N i *ᵥ
        ((Pi.single (bas x₀ y₁ tic z e S) 1 :
            Reg X Y Cm Z N k → ℂ) -
          Pi.single (bas x₀ y₂ tic z e S) 1) =
      cellAmp Y • ∑ a : Y, ((Pi.single (bas x₀ (y₁ + a) tic z e (fill S i x₀ a)) 1 :
            Reg X Y Cm Z N k → ℂ) -
          Pi.single (bas x₀ (y₂ + a) tic z e (fill S i x₀ a)) 1) := by
  rw [single_eq_lift (slotFst₃ (X × Y) (TpIC k Cm × Z) N (Fin k → Database X Y))
      (bas x₀ y₁ tic z e S),
    single_eq_lift (slotFst₃ (X × Y) (TpIC k Cm × Z) N (Fin k → Database X Y))
      (bas x₀ y₂ tic z e S)]
  change onFactor _ _ *ᵥ (lift _ ((tic, z), e) (Pi.single ((x₀, y₁), S) 1) -
    lift _ ((tic, z), e) (Pi.single ((x₀, y₂), S) 1)) = _
  rw [← map_sub, onFactor_mulVec_lift, vcU_mulVec_sub i x₀ y₁ y₂ S hS, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sub, lift_single, lift_single]
  rfl

variable (ME : MultiExtractor k Cm Dm (Fin k → Database X Y)) (code : TpDCode k Dm Z)

/-- The code word of the extraction of `tic` from the databases `S`. -/
def gcode (tic : TpIC k Cm) (S : Fin k → Database X Y) : Z :=
  code.enc ⟨tic.1, ME.extract tic S⟩

variable (X Y N) in
/-- The extraction port of the commutation defect. -/
noncomputable abbrev ePort : Matrix (Reg X Y Cm Z N k) (Reg X Y Cm Z N k) ℂ :=
  onFactor (slotSnd₃ (X × Y) (TpIC k Cm × Z) N (Fin k → Database X Y)) (extractUnitary ME code)

omit [AddCommGroup Y] in
/-- The extraction port of the commutation defect shifts the extraction register by the code word
of the extraction. -/
theorem ePort_mulVec_single (x : X) (y : Y) (tic : TpIC k Cm) (z : Z) (e : N)
    (S : Fin k → Database X Y) :
    ePort X Y N ME code *ᵥ
        (Pi.single (bas x y tic z e S) 1 :
            Reg X Y Cm Z N k → ℂ) =
      Pi.single (bas x y tic (z + gcode ME code tic S) e S) 1 := by
  change onFactor _ (basisMatrix (extractPerm ME code)) *ᵥ _ = _
  rw [onFactor_basisMatrix, basisMatrix_mulVec_single]
  rfl

/-- The pinned commutation defect of the `k` compressed oracles, in plain types. -/
theorem comDefect_eq (Env : QReg) (i : Fin k) :
    comDefect (compressedVCOracle k X Y) ME code Env i =
      ePort X Y Env ME code * oPort Cm Z Env i - oPort Cm Z Env i * ePort X Y Env ME code :=
  rfl

/-- **The commutation defect on a difference of two answer-register states at an empty cell.** -/
theorem defect_mulVec_sub (i : Fin k) (x₀ : X) (y₁ y₂ : Y) (tic : TpIC k Cm)
    (z : Z) (e : N) (S : Fin k → Database X Y) (hS : S i x₀ = none) :
    (ePort X Y N ME code * oPort Cm Z N i - oPort Cm Z N i * ePort X Y N ME code) *ᵥ
        ((Pi.single (bas x₀ y₁ tic z e S) 1 :
            Reg X Y Cm Z N k → ℂ) -
          Pi.single (bas x₀ y₂ tic z e S) 1) =
      cellAmp Y • ∑ a : Y,
        (((Pi.single (bas x₀ (y₁ + a) tic (z + gcode ME code tic (fill S i x₀ a)) e
              (fill S i x₀ a)) 1 :
              Reg X Y Cm Z N k → ℂ) -
            Pi.single (bas x₀ (y₂ + a) tic (z + gcode ME code tic (fill S i x₀ a)) e
              (fill S i x₀ a)) 1) -
          ((Pi.single (bas x₀ (y₁ + a) tic (z + gcode ME code tic S) e
              (fill S i x₀ a)) 1 :
              Reg X Y Cm Z N k → ℂ) -
            Pi.single (bas x₀ (y₂ + a) tic (z + gcode ME code tic S) e
              (fill S i x₀ a)) 1)) := by
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    oPort_mulVec_sub i x₀ y₁ y₂ tic z e S hS, Matrix.mulVec_sub,
    ePort_mulVec_single, ePort_mulVec_single,
    oPort_mulVec_sub i x₀ y₁ y₂ tic _ e S hS, Matrix.mulVec_smul, Matrix.mulVec_sum,
    ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mulVec_sub, ePort_mulVec_single, ePort_mulVec_single]

end vc


section vc2

variable {k : ℕ} {X Y Cm Z N : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  [Fintype N] [DecidableEq N] {Dm : Fin k → Type}
  (ME : MultiExtractor k Cm Dm (Fin k → Database X Y)) (code : TpDCode k Dm Z)

omit [DecidableEq Y] [AddCommGroup Y] in
/-- The squared amplitude of the uniform superposition. -/
theorem norm_cellAmp_sq : ‖cellAmp Y‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
  rw [cellAmp, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **The squared norm of the commutation defect on the test state**: four times the proportion
of answers that change the code word of the extraction. -/
theorem sum_norm_defect (i : Fin k) (x₀ : X) {y₁ y₂ : Y} (hy : y₁ ≠ y₂) (tic : TpIC k Cm)
    (z : Z) (e : N) (S : Fin k → Database X Y) (hS : S i x₀ = none) :
    ∑ b, ‖((ePort X Y N ME code * oPort Cm Z N i - oPort Cm Z N i * ePort X Y N ME code) *ᵥ
        ((Pi.single (bas x₀ y₁ tic z e S) 1 : Reg X Y Cm Z N k → ℂ) -
          Pi.single (bas x₀ y₂ tic z e S) 1)) b‖ ^ 2 =
      4 * ((Finset.univ.filter fun a : Y ↦
        gcode ME code tic (fill S i x₀ a) ≠ gcode ME code tic S).card : ℝ) /
          Fintype.card Y := by
  classical
  rw [defect_mulVec_sub ME code i x₀ y₁ y₂ tic z e S hS]
  set g0 := gcode ME code tic S with hg0
  set F := Finset.univ.filter fun a : Y ↦ gcode ME code tic (fill S i x₀ a) ≠ g0 with hF
  let idx : {a // a ∈ F} × Bool × Bool → Reg X Y Cm Z N k := fun j ↦
    bas x₀ ((if j.2.1 then y₁ else y₂) + j.1.1) tic
      (z + (if j.2.2 then gcode ME code tic (fill S i x₀ j.1.1) else g0)) e (fill S i x₀ j.1.1)
  let c : {a // a ∈ F} × Bool × Bool → ℂ := fun j ↦
    cellAmp Y * ((if j.2.1 then 1 else -1) * (if j.2.2 then 1 else -1))
  have hinj : Function.Injective idx := by
    rintro ⟨⟨a, ha⟩, s, r⟩ ⟨⟨a', ha'⟩, s', r'⟩ h
    simp only [idx, bas, Prod.mk.injEq] at h
    obtain ⟨⟨⟨⟨-, h1⟩, -, h2⟩, -⟩, h3⟩ := h
    have haa : a = a' := fill_injective S i x₀ h3
    subst haa
    have hne : gcode ME code tic (fill S i x₀ a) ≠ g0 := (Finset.mem_filter.mp ha).2
    have hs : s = s' := by
      have h1' := add_right_cancel h1
      cases s <;> cases s' <;> simp_all
    have hr : r = r' := by
      have h2' := add_left_cancel h2
      cases r <;> cases r' <;> simp_all
    rw [hs, hr]
  have hvec : cellAmp Y • ∑ a : Y,
      (((Pi.single (bas x₀ (y₁ + a) tic (z + gcode ME code tic (fill S i x₀ a)) e
              (fill S i x₀ a)) 1 : Reg X Y Cm Z N k → ℂ) -
            Pi.single (bas x₀ (y₂ + a) tic (z + gcode ME code tic (fill S i x₀ a)) e
              (fill S i x₀ a)) 1) -
          ((Pi.single (bas x₀ (y₁ + a) tic (z + g0) e (fill S i x₀ a)) 1 :
              Reg X Y Cm Z N k → ℂ) -
            Pi.single (bas x₀ (y₂ + a) tic (z + g0) e (fill S i x₀ a)) 1)) =
      ∑ j, c j • (Pi.single (idx j) (1 : ℂ) : Reg X Y Cm Z N k → ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ F) (fun a _ ha ↦ by
      have h : gcode ME code tic (fill S i x₀ a) = g0 := by
        by_contra hne
        exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h, sub_self]), ← Finset.sum_coe_sort F, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, c, idx, ite_true, Bool.false_eq_true,
      ite_false]
    (module)
  rw [hvec]
  refine (sum_norm_sq_sum_single idx hinj c).trans ?_
  have hc : ∀ j, ‖c j‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    rintro ⟨a, s, r⟩
    have h1 : ‖((if s then (1 : ℂ) else -1) * (if r then 1 else -1))‖ = 1 := by
      cases s <;> cases r <;> simp
    simp only [c, norm_mul, h1, mul_one, norm_cellAmp_sq]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul]
  push_cast
  ring

end vc2


section growth

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]

/-- Retained-environment type: the coherent input register itself. -/
abbrev EnvT (k : ℕ) (X Y Cm Z : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] : Type :=
  (Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) × Unit

/-- Input basis of the coherent port for oracle `i` at address `x₁`, answer `t`. -/
abbrev inBas (i : Fin k) (x₁ : X) (t : Y) :
    EnvT k X Y Cm Z :=
  (⟨Sum.inl i, (x₁, t)⟩, ())

/-- Output basis of the P2 register, with the retained input as environment. -/
abbrev outBas (x₀ : X) (ν : Y) (tic : TpIC k Cm)
    (e : EnvT k X Y Cm Z) :
    ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z :=
  (((x₀, ν), (tic, 0)), e)

/-- The commutation-defect register in pinned types. -/
abbrev ComReg (k : ℕ) (X Y Cm Z : Type) [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z]
    [DecidableEq Z] [AddGroup Z] : Type :=
  (((X × Y) × (TpIC k Cm × Z)) × (QReg.of (EnvT k X Y Cm Z)).carrier) ×
    (compressedVCOracle k X Y).S.carrier

instance instDecidableEqExtIn (p : Fin k ⊕ Unit) :
    DecidableEq (extIn k X Y Cm Z p).carrier :=
  (extIn k X Y Cm Z p).decEq

instance instFintypeExtIn (p : Fin k ⊕ Unit) :
    Fintype (extIn k X Y Cm Z p).carrier :=
  (extIn k X Y Cm Z p).fintype

instance instDecidableEqEnvT : DecidableEq (EnvT k X Y Cm Z) :=
  inferInstanceAs (DecidableEq (((mixedExtSpec k X Y Cm Z).Out (Sum.inl ())).carrier × PUnit))

instance instFintypeEnvT : Fintype (EnvT k X Y Cm Z) :=
  inferInstanceAs (Fintype (((mixedExtSpec k X Y Cm Z).Out (Sum.inl ())).carrier × PUnit))

instance instDecidableEqSigmaDbUnit :
    DecidableEq (((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) ×
      (Fin k → Database X Y)) × Unit) :=
  instDecidableEqProd

instance instFintypeResultInl :
    Fintype ((mixedExtSpec k X Y Cm Z).Result (Sum.inl ())) :=
  inferInstanceAs (Fintype Unit)

instance instUniqueResultInl :
    Unique ((mixedExtSpec k X Y Cm Z).Result (Sum.inl ())) :=
  inferInstanceAs (Unique Unit)



instance instFintypePUnitSucc : Fintype PUnit.{v + 1} where
  elems := {PUnit.unit}
  complete := by intro x; cases x; simp

/-- Preparation Kraus operator: answer basis `t` at `(i, x₁)` maps to the
difference witness with extraction tuple `tic (t - y₁)`; every other input
basis maps to a retained-environment basis vector. Columns are orthonormal. -/
noncomputable def prepK (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm) (y₁ ν₁ ν₂ : Y) :
    Matrix (((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) (EnvT k X Y Cm Z) ℂ :=
  (∑ t : Y, ((Real.sqrt 2 : ℂ)⁻¹ • Matrix.single (outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁))
      (inBas i x₁ t) 1 -
    (Real.sqrt 2 : ℂ)⁻¹ • Matrix.single (outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁))
      (inBas i x₁ t) 1)) +
  ∑ s ∈ Finset.univ \ Finset.univ.image (inBas i x₁),
    Matrix.single (outBas x₀ ν₁ (tic y₁) s) s 1


theorem inBas_injective (i : Fin k) (x₁ : X) :
    Function.Injective (fun t : Y => inBas (Cm := Cm) (Z := Z) i x₁ t) := by
  intro t t' h
  have h1 := congrArg Prod.fst h
  simp only [inBas] at h1
  have h2 := (Sigma.mk.inj_iff.mp h1).2
  exact congrArg Prod.snd (eq_of_heq h2)

theorem prepK_apply_inBas (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm) (y₁ ν₁ ν₂ : Y)
    (r : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) (t : Y) :
    prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂ r (inBas i x₁ t) =
      (Real.sqrt 2 : ℂ)⁻¹ * ((if r = outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁) then 1 else 0) -
        (if r = outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁) then 1 else 0)) := by
  classical
  have hinj := inBas_injective (Y := Y) (Cm := Cm) (Z := Z) i x₁
  unfold prepK
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul]
  have h2 : (∑ s ∈ Finset.univ \ Finset.univ.image (inBas i x₁),
      (if outBas x₀ ν₁ (tic y₁) s = r ∧ s = inBas i x₁ t then (1 : ℂ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_sdiff] at hs
    have hne : s ≠ inBas i x₁ t :=
      fun h => hs.2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h.symm⟩)
    simp [hne]
  rw [h2, add_zero, Finset.sum_eq_single t]
  · simp only [eq_self_iff_true, and_true,
      show ∀ a b : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z, (a = b) ↔ (b = a) from
        fun a b => eq_comm]
    split_ifs <;> simp only [mul_one, mul_zero, sub_zero, zero_sub, sub_self] ; ring
  · intro t' _ ht'
    have hne : inBas i x₁ t' ≠ inBas i x₁ t := fun h => ht' (hinj h)
    simp [hne]
  · simp

theorem prepK_apply_not (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm) (y₁ ν₁ ν₂ : Y)
    (r : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) {a : EnvT k X Y Cm Z}
    (ha : a ∉ Finset.univ.image (inBas i x₁)) :
    prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂ r a =
      if r = outBas x₀ ν₁ (tic y₁) a then 1 else 0 := by
  classical
  unfold prepK
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul]
  have h1 : (∑ t : Y, ((Real.sqrt 2 : ℂ)⁻¹ *
        (if outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁) = r ∧ inBas i x₁ t = a then (1 : ℂ) else 0) -
      (Real.sqrt 2 : ℂ)⁻¹ *
        (if outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁) = r ∧ inBas i x₁ t = a then (1 : ℂ) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne : inBas i x₁ t ≠ a :=
      fun h => ha (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)
    simp [hne]
  rw [h1, zero_add, Finset.sum_eq_single a]
  · by_cases hr : r = outBas x₀ ν₁ (tic y₁) a
    · simp [hr]
    · simp [hr, Ne.symm hr]
  · intro s _ hs
    simp [hs]
  · intro h
    exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩) h

theorem sum_ite_mul_ite {ι : Type} [Fintype ι] [DecidableEq ι] (p q : ι) :
    ∑ r, (if r = p then (1 : ℂ) else 0) * (if r = q then 1 else 0) =
      if p = q then 1 else 0 := by
  classical
  by_cases h : p = q
  · subst h
    simp [Finset.sum_ite_eq']
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r = p
    · subst hr
      simp [h]
    · simp [hr]

theorem prepK_kraus (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm) (htic : Function.Injective tic)
    (y₁ ν₁ ν₂ : Y) (hν : ν₁ ≠ ν₂) :
    ∑ _ : PUnit.{v + 1}, (prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂)ᴴ * prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂ = 1 := by
  classical
  rw [Fintype.sum_unique]
  ext a b
  have hc : star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← sq, inv_pow,
      ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  by_cases ha : ∃ t, a = inBas i x₁ t <;> by_cases hb : ∃ t, b = inBas i x₁ t
  · obtain ⟨t, rfl⟩ := ha
    obtain ⟨t', rfl⟩ := hb
    have hpp : (outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁) : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) =
        outBas x₀ ν₁ (tic (t' - y₁)) (inBas i x₁ y₁) ↔ t = t' := by
      constructor
      · intro h
        have h1 : tic (t - y₁) = tic (t' - y₁) := congrArg (fun e => e.1.2.1) h
        have h2 := htic h1
        exact sub_left_injective h2
      · intro h; rw [h]
    have hqq : (outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁) : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) =
        outBas x₀ ν₂ (tic (t' - y₁)) (inBas i x₁ y₁) ↔ t = t' := by
      constructor
      · intro h
        have h1 : tic (t - y₁) = tic (t' - y₁) := congrArg (fun e => e.1.2.1) h
        exact sub_left_injective (htic h1)
      · intro h; rw [h]
    have hpq : (outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁) : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) ≠
        outBas x₀ ν₂ (tic (t' - y₁)) (inBas i x₁ y₁) :=
      fun h => hν (congrArg (fun e => e.1.1.2) h)
    have hqp : (outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁) : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) ≠
        outBas x₀ ν₁ (tic (t' - y₁)) (inBas i x₁ y₁) :=
      fun h => hν (congrArg (fun e => e.1.1.2) h).symm
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prepK_apply_inBas]
    have hexp : ∀ r : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z,
        star ((Real.sqrt 2 : ℂ)⁻¹ * ((if r = outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁) then 1 else 0) -
          (if r = outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁) then 1 else 0))) *
          ((Real.sqrt 2 : ℂ)⁻¹ * ((if r = outBas x₀ ν₁ (tic (t' - y₁)) (inBas i x₁ y₁) then 1 else 0) -
            (if r = outBas x₀ ν₂ (tic (t' - y₁)) (inBas i x₁ y₁) then 1 else 0))) =
        (star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹) *
          (((if r = outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁) then (1 : ℂ) else 0) *
            (if r = outBas x₀ ν₁ (tic (t' - y₁)) (inBas i x₁ y₁) then 1 else 0) -
            (if r = outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁) then 1 else 0) *
            (if r = outBas x₀ ν₂ (tic (t' - y₁)) (inBas i x₁ y₁) then 1 else 0)) -
            ((if r = outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁) then 1 else 0) *
            (if r = outBas x₀ ν₁ (tic (t' - y₁)) (inBas i x₁ y₁) then 1 else 0) -
            (if r = outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁) then 1 else 0) *
            (if r = outBas x₀ ν₂ (tic (t' - y₁)) (inBas i x₁ y₁) then 1 else 0))) := by
      intro r
      split_ifs <;> simp [star_sub]
    rw [Finset.sum_congr rfl (fun r _ => hexp r), ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      sum_ite_mul_ite, sum_ite_mul_ite, sum_ite_mul_ite, sum_ite_mul_ite, hc,
      Matrix.one_apply]
    by_cases h : t = t'
    · subst h
      simp [hpp, hqq, hpq, hqp]
      norm_num
    · have hne : inBas i x₁ t ≠ inBas i x₁ t' :=
        fun hh => h (inBas_injective (Y := Y) (Cm := Cm) (Z := Z) i x₁ hh)
      simp [hpp, hqq, hpq, hqp, h, hne]
  · obtain ⟨t, rfl⟩ := ha
    have hb' : b ∉ Finset.univ.image (inBas i x₁) := by
      intro hmem
      obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hmem
      exact hb ⟨t', ht'.symm⟩
    have hne : inBas i x₁ t ≠ b :=
      fun h => hb' (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)
    have hp : (outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁) : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) ≠
        outBas x₀ ν₁ (tic y₁) b :=
      fun h => hb' (Finset.mem_image.mpr ⟨y₁, Finset.mem_univ _,
        (by simpa [outBas] using congrArg Prod.snd h)⟩)
    have hq : (outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁) : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) ≠
        outBas x₀ ν₁ (tic y₁) b :=
      fun h => hb' (Finset.mem_image.mpr ⟨y₁, Finset.mem_univ _,
        (by simpa [outBas] using congrArg Prod.snd h)⟩)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prepK_apply_inBas,
      prepK_apply_not _ _ _ _ _ _ _ _ hb', Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r = outBas x₀ ν₁ (tic y₁) b
    · subst hr
      simp [Ne.symm hp, Ne.symm hq]
    · simp [hr]
  · obtain ⟨t, rfl⟩ := hb
    have ha' : a ∉ Finset.univ.image (inBas i x₁) := by
      intro hmem
      obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hmem
      exact ha ⟨t', ht'.symm⟩
    have hne : a ≠ inBas i x₁ t :=
      fun h => ha' (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h.symm⟩)
    have hp : (outBas x₀ ν₁ (tic y₁) a : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) ≠
        outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁) :=
      fun h => ha' (Finset.mem_image.mpr ⟨y₁, Finset.mem_univ _,
        (by simpa [outBas] using (congrArg Prod.snd h).symm)⟩)
    have hq : (outBas x₀ ν₁ (tic y₁) a : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) ≠
        outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁) :=
      fun h => ha' (Finset.mem_image.mpr ⟨y₁, Finset.mem_univ _,
        (by simpa [outBas] using (congrArg Prod.snd h).symm)⟩)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      prepK_apply_not _ _ _ _ _ _ _ _ ha', prepK_apply_inBas, Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r = outBas x₀ ν₁ (tic y₁) a
    · subst hr
      simp [hp, hq]
    · simp [hr]
  · have ha' : a ∉ Finset.univ.image (inBas i x₁) := by
      intro hmem
      obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hmem
      exact ha ⟨t', ht'.symm⟩
    have hb' : b ∉ Finset.univ.image (inBas i x₁) := by
      intro hmem
      obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hmem
      exact hb ⟨t', ht'.symm⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      prepK_apply_not _ _ _ _ _ _ _ _ ha', prepK_apply_not _ _ _ _ _ _ _ _ hb',
      Matrix.one_apply]
    have hexp : ∀ r : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z,
        star (if r = outBas x₀ ν₁ (tic y₁) a then (1 : ℂ) else 0) *
          (if r = outBas x₀ ν₁ (tic y₁) b then 1 else 0) =
        (if r = outBas x₀ ν₁ (tic y₁) a then (1 : ℂ) else 0) *
          (if r = outBas x₀ ν₁ (tic y₁) b then 1 else 0) := by
      intro r
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun r _ => hexp r), sum_ite_mul_ite]
    by_cases h : a = b
    · subst h; simp
    · have hne : (outBas x₀ ν₁ (tic y₁) a : ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) ≠
          outBas x₀ ν₁ (tic y₁) b :=
        fun hh => h (by simpa [outBas] using congrArg Prod.snd hh)
      simp [h, hne]

/-- The one-query witness program. -/
noncomputable def prog (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm) (htic : Function.Injective tic)
    (y₁ ν₁ ν₂ : Y) (hν : ν₁ ≠ ν₂) :
    QuantumComp₂ LocalSig.instruments.{v} (mixedExtSpec k X Y Cm Z)
      (QReg.of (EnvT k X Y Cm Z))
      (ComOut k X Y Cm Z (QReg.of (EnvT k X Y Cm Z))) PUnit.{w + 1} :=
  QuantumComp₂.queryBind (Sum.inl ()) (QReg.of Unit)
    (Equiv.refl ((QReg.of (EnvT k X Y Cm Z)).carrier) :
      (QReg.of (EnvT k X Y Cm Z)).carrier ≃
        ((mixedExtSpec k X Y Cm Z).In (Sum.inl ())).carrier ×
          (QReg.of Unit).carrier) (fun _ =>
    (QComp.act (SubInstrument.ofKraus (fun _ : PUnit.{v + 1} => prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂)
      (prepK_kraus i x₁ x₀ tic htic y₁ ν₁ ν₂ hν))).bind fun _ => QuantumComp₂.pure PUnit.unit)

theorem prog_isTotalQueryBound (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm)
    (htic : Function.Injective tic) (y₁ ν₁ ν₂ : Y) (hν : ν₁ ≠ ν₂) :
    (prog (Z := Z) i x₁ x₀ tic htic y₁ ν₁ ν₂ hν).IsTotalQueryBound 1 := by
  rw [prog]
  refine (QuantumComp.isTotalQueryBound_queryBind_iff (s := mixedExtSpec k X Y Cm Z)
    (A := QReg.of (EnvT k X Y Cm Z)) (Sum.inl ()) (QReg.of Unit)
    (Equiv.refl ((QReg.of (EnvT k X Y Cm Z)).carrier) :
      (QReg.of (EnvT k X Y Cm Z)).carrier ≃
        ((mixedExtSpec k X Y Cm Z).In (Sum.inl ())).carrier ×
          (QReg.of Unit).carrier) _ 1).mpr
    ⟨by norm_num, fun r => ?_⟩
  have hact := QComp.act_bind (spec := mixedExtSpec k X Y Cm Z)
    (SubInstrument.ofKraus (fun _ : PUnit.{v + 1} => prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂)
      (prepK_kraus i x₁ x₀ tic htic y₁ ν₁ ν₂ hν) :
      SubInstrument (QReg.of (EnvT k X Y Cm Z)).carrier
        (ComOut k X Y Cm Z (QReg.of (EnvT k X Y Cm Z))).carrier PUnit.{v + 1})
    (fun _ => QuantumComp₂.pure PUnit.unit)
  simpa only [hact] using (QuantumComp.isTotalQueryBound_primBind_iff
    ⟨PUnit.{v + 1}, ⟨fun _ => ComOut k X Y Cm Z (QReg.of (EnvT k X Y Cm Z)),
      SubInstrument.ofKraus (fun _ : PUnit.{v + 1} => prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂)
        (prepK_kraus i x₁ x₀ tic htic y₁ ν₁ ν₂ hν)⟩⟩
    (fun _ => QuantumComp₂.pure PUnit.unit) (1 - 1)).mpr (fun _ =>
    QuantumComp.isTotalQueryBound_pure _ _)

variable {Dm : Fin k → Type}
  (ME : MultiExtractor k Cm Dm (compressedVCOracle k X Y).S.carrier)
  (code : TpDCode k Dm Z)

/-- Answers at `x₀` that change the code word, from databases `S`. -/
def flipsAt (i : Fin k) (tic : TpIC k Cm) (x₀ : X) (S : Fin k → Database X Y) : Finset Y :=
  Finset.univ.filter fun b : Y ↦ gcode ME code tic (fill S i x₀ b) ≠ gcode ME code tic S

/-- The joint post-state of the one-query witness, as a vector. -/
noncomputable def psi (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm) (y₁ y₂ ν₁ ν₂ : Y) :
    (ComOut k X Y Cm Z (QReg.of (EnvT k X Y Cm Z))).carrier ×
      (compressedVCOracle k X Y).S.carrier → ℂ :=
  (cellAmp Y * (1 / 2 : ℂ)) • ∑ a : Y,
    ((Pi.single (bas x₀ ν₁ (tic a) 0 (inBas i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
        Pi.single (bas x₀ ν₂ (tic a) 0 (inBas i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1) -
      (Pi.single (bas x₀ ν₁ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
          (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
        Pi.single (bas x₀ ν₂ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
          (fill (fun _ ↦ Database.empty) i x₁ a)) 1))

set_option maxHeartbeats 400000 in
/-- **Squared norm of the defect on the one-query post-state.** -/
theorem sum_norm_defect_psi (i : Fin k) {x₁ x₀ : X} (hx : x₀ ≠ x₁) (tic : Y → TpIC k Cm)
    (htic : Function.Injective tic) {y₁ y₂ ν₁ ν₂ : Y} (hy : y₁ ≠ y₂) (hν : ν₁ ≠ ν₂) :
    ∑ b : (ComOut k X Y Cm Z (QReg.of (EnvT k X Y Cm Z))).carrier ×
        (compressedVCOracle k X Y).S.carrier, ‖(comDefect (compressedVCOracle k X Y) ME code (QReg.of (EnvT k X Y Cm Z)) i *ᵥ
        psi (Z := Z) i x₁ x₀ tic y₁ y₂ ν₁ ν₂) b‖ ^ 2 =
      (∑ a : Y, (((flipsAt ME code i (tic a) x₀
            (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ) +
          ((flipsAt ME code i (tic (a + (y₂ - y₁))) x₀
            (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ))) /
        (Fintype.card Y : ℝ) ^ 2 := by
  classical
  have hδ : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hS : ∀ a : Y, (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ = none := by
    intro a
    simp [fill, Function.update_of_ne hx]
  let J := Σ a : Y, Σ s : Bool,
    {b // b ∈ flipsAt ME code i (tic (if s then a else a + (y₂ - y₁))) x₀
      (fill (fun _ ↦ Database.empty) i x₁ a)} × Bool × Bool
  let idx : J → (ComOut k X Y Cm Z (QReg.of (EnvT k X Y Cm Z))).carrier ×
      (compressedVCOracle k X Y).S.carrier := fun j ↦
    bas x₀ ((if j.2.2.2.1 then ν₁ else ν₂) + j.2.2.1.1)
      (tic (if j.2.1 then j.1 else j.1 + (y₂ - y₁)))
      (0 + (if j.2.2.2.2 then
        gcode ME code (tic (if j.2.1 then j.1 else j.1 + (y₂ - y₁)))
          (fill (fill (fun _ ↦ Database.empty) i x₁ j.1) i x₀ j.2.2.1.1)
        else gcode ME code (tic (if j.2.1 then j.1 else j.1 + (y₂ - y₁)))
          (fill (fun _ ↦ Database.empty) i x₁ j.1)))
      (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ j.1) i x₀ j.2.2.1.1)
  let c : J → ℂ := fun j ↦ cellAmp Y * (1 / 2 : ℂ) * cellAmp Y *
    ((if j.2.1 then 1 else -1) * (if j.2.2.2.1 then 1 else -1) *
      (if j.2.2.2.2 then 1 else -1))
  have hinj : Function.Injective idx := by
    rintro ⟨a, s, ⟨b, hb⟩, u, w⟩ ⟨a', s', ⟨b', hb'⟩, u', w'⟩ h
    have hνb : (if u = true then ν₁ else ν₂) + b = (if u' = true then ν₁ else ν₂) + b' :=
      congrArg (fun p => p.1.1.1.2) h
    have htic' : tic (if s = true then a else a + (y₂ - y₁)) =
        tic (if s' = true then a' else a' + (y₂ - y₁)) :=
      congrArg (fun p => p.1.1.2.1) h
    have hz : (0 : Z) + (if w = true then
          gcode ME code (tic (if s = true then a else a + (y₂ - y₁)))
            (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)
        else gcode ME code (tic (if s = true then a else a + (y₂ - y₁)))
          (fill (fun _ ↦ Database.empty) i x₁ a)) =
        0 + (if w' = true then
          gcode ME code (tic (if s' = true then a' else a' + (y₂ - y₁)))
            (fill (fill (fun _ ↦ Database.empty) i x₁ a') i x₀ b')
        else gcode ME code (tic (if s' = true then a' else a' + (y₂ - y₁)))
          (fill (fun _ ↦ Database.empty) i x₁ a')) :=
      congrArg (fun p => p.1.1.2.2) h
    have hDb : fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b =
        fill (fill (fun _ ↦ Database.empty) i x₁ a') i x₀ b' :=
      congrArg Prod.snd h
    have haa : a = a' := by
      have h1 := congrFun (congrFun hDb i) x₁
      simp only [fill, Function.update_of_ne (Ne.symm hx), Function.update_self] at h1
      exact Option.some.inj h1
    have hbb : b = b' := by
      have h1 := congrFun (congrFun hDb i) x₀
      simp only [fill, Function.update_self] at h1
      exact Option.some.inj h1
    subst haa
    subst hbb
    have hss : s = s' := by
      have hr := htic htic'
      by_cases hs : s = true <;> by_cases hs' : s' = true
      · exact hs.trans hs'.symm
      · exfalso; simp [hs, hs'] at hr; exact hδ hr
      · exfalso; simp [hs, hs'] at hr; exact hδ hr
      · rw [Bool.not_eq_true] at hs hs'; exact hs.trans hs'.symm
    subst hss
    have huu : u = u' := by
      by_cases hu : u = true <;> by_cases hu' : u' = true
      · exact hu.trans hu'.symm
      · exfalso
        simp [hu, hu'] at hνb
        exact hν hνb
      · exfalso
        simp [hu, hu'] at hνb
        exact hν hνb.symm
      · rw [Bool.not_eq_true] at hu hu'
        exact hu.trans hu'.symm
    subst huu
    have hbne : gcode ME code (tic (if s then a else a + (y₂ - y₁)))
          (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b) ≠
        gcode ME code (tic (if s then a else a + (y₂ - y₁)))
          (fill (fun _ ↦ Database.empty) i x₁ a) :=
      (Finset.mem_filter.mp hb).2
    have hww : w = w' := by
      by_cases hw : w = true <;> by_cases hw' : w' = true
      · exact hw.trans hw'.symm
      · exfalso; simp [hw, hw'] at hz; exact hbne hz
      · exfalso; simp [hw, hw'] at hz; exact hbne hz.symm
      · rw [Bool.not_eq_true] at hw hw'; exact hw.trans hw'.symm
    subst hww
    rfl
  have hvec : comDefect (compressedVCOracle k X Y) ME code (QReg.of (EnvT k X Y Cm Z)) i *ᵥ
        psi (Z := Z) i x₁ x₀ tic y₁ y₂ ν₁ ν₂ =
      ∑ j, c j • (Pi.single (idx j) (1 : ℂ) :
          ComReg k X Y Cm Z → ℂ) := by
    have hdef : ∀ a r : Y,
        comDefect (compressedVCOracle k X Y) ME code (QReg.of (EnvT k X Y Cm Z)) i *ᵥ
            ((Pi.single (bas x₀ ν₁ (tic r) 0 (inBas i x₁ y₁)
                (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
              Pi.single (bas x₀ ν₂ (tic r) 0 (inBas i x₁ y₁)
                (fill (fun _ ↦ Database.empty) i x₁ a)) 1) :
              ComReg k X Y Cm Z → ℂ) =
          cellAmp Y • ∑ b : Y,
            (((Pi.single (bas x₀ (ν₁ + b) (tic r)
                (0 + gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b))
                (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) 1 -
              Pi.single (bas x₀ (ν₂ + b) (tic r)
                (0 + gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b))
                (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) 1) -
            ((Pi.single (bas x₀ (ν₁ + b) (tic r)
                (0 + gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a))
                (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) 1 -
              Pi.single (bas x₀ (ν₂ + b) (tic r)
                (0 + gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a))
                (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) 1)))) :=
      fun a r ↦ defect_mulVec_sub (N := EnvT k X Y Cm Z) ME code i x₀ ν₁ ν₂ (tic r) 0 (inBas i x₁ y₁)
        (fill (fun _ ↦ Database.empty) i x₁ a) (hS a)
    set M := comDefect (compressedVCOracle k X Y) ME code (QReg.of (EnvT k X Y Cm Z)) i with hM
    unfold psi
    have hsmul : M *ᵥ ((cellAmp Y * (1 / 2 : ℂ)) • ∑ a : Y,
          ((Pi.single (bas x₀ ν₁ (tic a) 0 (inBas i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
              Pi.single (bas x₀ ν₂ (tic a) 0 (inBas i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1) -
            (Pi.single (bas x₀ ν₁ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
                (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
              Pi.single (bas x₀ ν₂ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
                (fill (fun _ ↦ Database.empty) i x₁ a)) 1))) =
        (cellAmp Y * (1 / 2 : ℂ)) • (M *ᵥ ∑ a : Y,
          ((Pi.single (bas x₀ ν₁ (tic a) 0 (inBas i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
              Pi.single (bas x₀ ν₂ (tic a) 0 (inBas i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1) -
            (Pi.single (bas x₀ ν₁ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
                (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
              Pi.single (bas x₀ ν₂ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
                (fill (fun _ ↦ Database.empty) i x₁ a)) 1))) :=
      Matrix.mulVec_smul M _ _
    rw [hsmul]
    have hsumv : M *ᵥ (∑ a : Y,
          ((Pi.single (bas x₀ ν₁ (tic a) 0 (inBas i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
              Pi.single (bas x₀ ν₂ (tic a) 0 (inBas i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1) -
            (Pi.single (bas x₀ ν₁ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
                (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
              Pi.single (bas x₀ ν₂ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
                (fill (fun _ ↦ Database.empty) i x₁ a)) 1))) =
        ∑ a : Y, M *ᵥ
          ((Pi.single (bas x₀ ν₁ (tic a) 0 (inBas i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
              Pi.single (bas x₀ ν₂ (tic a) 0 (inBas i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1) -
            (Pi.single (bas x₀ ν₁ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
                (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
              Pi.single (bas x₀ ν₂ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
                (fill (fun _ ↦ Database.empty) i x₁ a)) 1)) :=
      Matrix.mulVec_sum M _ _
    rw [hsumv, Finset.smul_sum]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_sigma, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [Matrix.mulVec_sub, hdef a a, hdef a (a + (y₂ - y₁))]
    have hrestrict : ∀ r : Y,
        (∑ b : Y, (((Pi.single (bas x₀ (ν₁ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b))
              (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) (1 : ℂ) :
                ComReg k X Y Cm Z → ℂ) -
            Pi.single (bas x₀ (ν₂ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b))
              (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) 1) -
          (Pi.single (bas x₀ (ν₁ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a))
              (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) 1 -
            Pi.single (bas x₀ (ν₂ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a))
              (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) 1))) =
        ∑ b : {b // b ∈ flipsAt ME code i (tic r) x₀ (fill (fun _ ↦ Database.empty) i x₁ a)},
          ((Pi.single (bas x₀ (ν₁ + b.1) (tic r)
              (0 + gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b.1))
              (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b.1)) 1 -
            Pi.single (bas x₀ (ν₂ + b.1) (tic r)
              (0 + gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b.1))
              (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b.1)) 1) -
          (Pi.single (bas x₀ (ν₁ + b.1) (tic r)
              (0 + gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a))
              (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b.1)) 1 -
            Pi.single (bas x₀ (ν₂ + b.1) (tic r)
              (0 + gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a))
              (inBas i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b.1)) 1)) := by
      intro r
      rw [← Finset.sum_coe_sort, ← Finset.sum_subset (Finset.subset_univ _)]
      intro b _ hb
      have hg : gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b) =
          gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a) := by
        by_contra hne
        exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hg, sub_self]
    rw [hrestrict a, hrestrict (a + (y₂ - y₁))]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, c, idx, ite_true, Bool.false_eq_true,
      ite_false, Finset.smul_sum, smul_smul]
    (module)
  rw [hvec, sum_norm_sq_sum_single idx hinj c]
  have hc : ∀ j, ‖c j‖ ^ 2 = 1 / (4 * (Fintype.card Y : ℝ) ^ 2) := by
    rintro ⟨a, s, b, u, w⟩
    have hsign : ‖((if s then (1 : ℂ) else -1) * (if u then 1 else -1) *
        (if w then 1 else -1))‖ = 1 := by
      cases s <;> cases u <;> cases w <;> simp
    simp only [c, norm_mul, hsign, mul_one]
    have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by
      have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp [norm_div]
      rw [h1]
      norm_num
    rw [mul_pow, mul_pow, norm_cellAmp_sq, hhalf]
    field_simp
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card J =
      ∑ a : Y, ((flipsAt ME code i (tic a) x₀ (fill (fun _ ↦ Database.empty) i x₁ a)).card * 4 +
        (flipsAt ME code i (tic (a + (y₂ - y₁))) x₀
          (fill (fun _ ↦ Database.empty) i x₁ a)).card * 4) := by
    show Fintype.card (Σ a : Y, Σ s : Bool,
        {b // b ∈ flipsAt ME code i (tic (if s then a else a + (y₂ - y₁))) x₀
          (fill (fun _ ↦ Database.empty) i x₁ a)} × Bool × Bool) = _
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.card_sigma, Fintype.sum_bool]
    simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
  have hN : (Fintype.card Y : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨ν₁⟩).ne'
  rw [hcard]
  push_cast
  have hsum4 : (∑ a : Y, ((flipsAt ME code i (tic a) x₀
          (fill (fun _ ↦ Database.empty) i x₁ a)).card * 4 +
        (flipsAt ME code i (tic (a + (y₂ - y₁))) x₀
          (fill (fun _ ↦ Database.empty) i x₁ a)).card * 4 : ℝ)) =
      4 * ∑ a : Y, (((flipsAt ME code i (tic a) x₀
          (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ) +
        ((flipsAt ME code i (tic (a + (y₂ - y₁))) x₀
          (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
  rw [hsum4]
  field_simp [hN]
  ring_nf


/-- Coherent extraction unitary. -/
noncomputable abbrev cohU
    (ME : MultiExtractor k Cm Dm (compressedVCOracle k X Y).S.carrier)
    (code : TpDCode k Dm Z) :
    Matrix ((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) ×
        (Fin k → Database X Y))
      ((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) ×
        (Fin k → Database X Y)) ℂ :=
  ((compressedVCOracle k X Y).withExtract ME code).coherent.U ()

theorem cohU_mulVec_sub (i : Fin k) (x₁ : X) (y₁ y₂ : Y) :
    cohU ME code *ᵥ
        ((Pi.single (⟨Sum.inl i, (x₁, y₁)⟩, fun _ ↦ Database.empty) 1) -
          Pi.single (⟨Sum.inl i, (x₁, y₂)⟩, fun _ ↦ Database.empty) 1) =
      cellAmp Y • ∑ a : Y,
        ((Pi.single (⟨Sum.inl i, (x₁, y₁ + a)⟩, fill (fun _ ↦ Database.empty) i x₁ a) 1) -
          Pi.single (⟨Sum.inl i, (x₁, y₂ + a)⟩, fill (fun _ ↦ Database.empty) i x₁ a) 1) := by
  classical
  ext ⟨⟨p, xy⟩, S'⟩
  simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply,
    Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul]
  cases p with
  | inr u =>
    rw [show cohU ME code (⟨Sum.inr u, xy⟩, S')
          (⟨Sum.inl i, (x₁, y₁)⟩, fun _ ↦ Database.empty) = 0 from
        EmulatedOracle.coherent_U_apply_of_ne (i := Sum.inr u) (i' := Sum.inl i)
          ((compressedVCOracle k X Y).withExtract ME code) (by simp) xy (x₁, y₁) S'
          (fun _ ↦ Database.empty),
      show cohU ME code (⟨Sum.inr u, xy⟩, S')
          (⟨Sum.inl i, (x₁, y₂)⟩, fun _ ↦ Database.empty) = 0 from
        EmulatedOracle.coherent_U_apply_of_ne (i := Sum.inr u) (i' := Sum.inl i)
          ((compressedVCOracle k X Y).withExtract ME code) (by simp) xy (x₁, y₂) S'
          (fun _ ↦ Database.empty)]
    rw [Finset.sum_eq_zero (fun x _ ↦ by
      simp only [Pi.single_apply, Prod.mk.injEq]
      by_cases h1 : (⟨Sum.inr u, xy⟩ : Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) =
          ⟨Sum.inl i, (x₁, y₁ + x)⟩ ∧ S' = fill (fun _ ↦ Database.empty) i x₁ x
      · exfalso; exact absurd (Sigma.mk.inj_iff.mp h1.1).1 (by simp)
      by_cases h2 : (⟨Sum.inr u, xy⟩ : Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) =
          ⟨Sum.inl i, (x₁, y₂ + x)⟩ ∧ S' = fill (fun _ ↦ Database.empty) i x₁ x
      · exfalso; exact absurd (Sigma.mk.inj_iff.mp h2.1).1 (by simp)
      simp [h1, h2]), mul_zero, sub_self]
  | inl i' =>
    by_cases hi : i' = i
    · subst hi
      have h := congrFun (vcU_mulVec_sub i' x₁ y₁ y₂ (fun _ ↦ Database.empty) rfl)
        (xy, S')
      simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply,
        Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul] at h
      rw [show cohU ME code (⟨Sum.inl i', xy⟩, S')
            (⟨Sum.inl i', (x₁, y₁)⟩, fun _ ↦ Database.empty) =
          onFactor (splitAt (X × Y) (Database X Y) i') (compressedOracle X Y)
            (xy, S') ((x₁, y₁), fun _ ↦ Database.empty) from
          EmulatedOracle.coherent_U_apply_self _ _ _ _ _ _,
        show cohU ME code (⟨Sum.inl i', xy⟩, S')
            (⟨Sum.inl i', (x₁, y₂)⟩, fun _ ↦ Database.empty) =
          onFactor (splitAt (X × Y) (Database X Y) i') (compressedOracle X Y)
            (xy, S') ((x₁, y₂), fun _ ↦ Database.empty) from
          EmulatedOracle.coherent_U_apply_self _ _ _ _ _ _]
      refine h.trans ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.single_apply, Prod.mk.injEq]
      congr 1 <;> congr 1 <;> simp only [Prod.ext_iff, Sigma.ext_iff, eq_comm, true_and]
      · congr 1
        exact propext ⟨fun h ↦ heq_of_eq h, fun h ↦ eq_of_heq h⟩
      · congr 1
        exact propext ⟨fun h ↦ heq_of_eq h, fun h ↦ eq_of_heq h⟩
    · rw [show cohU ME code (⟨Sum.inl i', xy⟩, S')
            (⟨Sum.inl i, (x₁, y₁)⟩, fun _ ↦ Database.empty) = 0 from
          EmulatedOracle.coherent_U_apply_of_ne (i := Sum.inl i') (i' := Sum.inl i)
            ((compressedVCOracle k X Y).withExtract ME code) (by simp [hi]) xy (x₁, y₁) S'
            (fun _ ↦ Database.empty),
        show cohU ME code (⟨Sum.inl i', xy⟩, S')
            (⟨Sum.inl i, (x₁, y₂)⟩, fun _ ↦ Database.empty) = 0 from
          EmulatedOracle.coherent_U_apply_of_ne (i := Sum.inl i') (i' := Sum.inl i)
            ((compressedVCOracle k X Y).withExtract ME code) (by simp [hi]) xy (x₁, y₂) S'
            (fun _ ↦ Database.empty)]
      rw [Finset.sum_eq_zero (fun x _ ↦ by
        simp only [Pi.single_apply, Prod.mk.injEq]
        by_cases h1 : (⟨Sum.inl i', xy⟩ : Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) =
            ⟨Sum.inl i, (x₁, y₁ + x)⟩ ∧ S' = fill (fun _ ↦ Database.empty) i x₁ x
        · exfalso; exact hi (Sum.inl.inj (Sigma.mk.inj_iff.mp h1.1).1)
        by_cases h2 : (⟨Sum.inl i', xy⟩ : Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) =
            ⟨Sum.inl i, (x₁, y₂ + x)⟩ ∧ S' = fill (fun _ ↦ Database.empty) i x₁ x
        · exfalso; exact hi (Sum.inl.inj (Sigma.mk.inj_iff.mp h2.1).1)
        simp [h1, h2]), mul_zero, sub_self]

/-- The matrix of the coherent call step of the witness, framed by the unit remainder. -/
noncomputable abbrev queryMat
    (ME : MultiExtractor k Cm Dm (compressedVCOracle k X Y).S.carrier)
    (code : TpDCode k Dm Z) :
    Matrix (EnvT k X Y Cm Z × (Fin k → Database X Y))
      (EnvT k X Y Cm Z × (Fin k → Database X Y)) ℂ :=
  (basisMatrix (QuantumRuntime.queryEquivOut
      (Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier)
      (Fin k → Database X Y) Unit) :
    Matrix (((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) × Unit) ×
        (Fin k → Database X Y))
      (((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) ×
        (Fin k → Database X Y)) × Unit) ℂ) *
    (((cohU ME code ⊗ₖ (1 : Matrix Unit Unit ℂ)) :
      Matrix (((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) ×
          (Fin k → Database X Y)) × Unit)
        (((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) ×
          (Fin k → Database X Y)) × Unit) ℂ) *
    (basisMatrix (QuantumRuntime.queryEquivIn
      (Equiv.refl ((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) × Unit) :
        EnvT k X Y Cm Z ≃ (Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) × Unit)
      (Fin k → Database X Y)) :
    Matrix (((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) ×
        (Fin k → Database X Y)) × Unit)
      (EnvT k X Y Cm Z × (Fin k → Database X Y)) ℂ))

/-- The Kraus operator of the whole witness program. -/
noncomputable abbrev progMat (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm)
    (y₁ ν₁ ν₂ : Y) (ME : MultiExtractor k Cm Dm (compressedVCOracle k X Y).S.carrier)
    (code : TpDCode k Dm Z) :
    Matrix ((((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z) × (Fin k → Database X Y))
      (EnvT k X Y Cm Z × (Fin k → Database X Y)) ℂ :=
  (prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂ ⊗ₖ
    (1 : Matrix (Fin k → Database X Y) (Fin k → Database X Y) ℂ)) * queryMat ME code

theorem prog_branch (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm)
    (htic : Function.Injective tic) (y₁ ν₁ ν₂ : Y) (hν : ν₁ ≠ ν₂) :
    (((compressedVCOracle k X Y).mixedExtractRuntime ME code).run₂ .instruments
      (prog (Z := Z) i x₁ x₀ tic htic y₁ ν₁ ν₂ hν)).branch PUnit.unit =
      MatrixMap.conj (progMat i x₁ x₀ tic y₁ ν₁ ν₂ ME code) := by
  classical
  have hstep : (((compressedVCOracle k X Y).mixedExtractRuntime ME code).step
      (Sum.inl ())).branch () = MatrixMap.conj (cohU ME code) := by
    rfl
  have hquery := QuantumRuntime.queryStep_branch_eq_conj
    ((compressedVCOracle k X Y).mixedExtractRuntime ME code) hstep (QReg.of Unit)
    (A := QReg.of (EnvT k X Y Cm Z))
    (Equiv.refl ((QReg.of (EnvT k X Y Cm Z)).carrier) :
      (QReg.of (EnvT k X Y Cm Z)).carrier ≃
        ((mixedExtSpec k X Y Cm Z).In (Sum.inl ())).carrier ×
          (QReg.of Unit).carrier)
  have hqb := QuantumRuntime.run₂_queryBind
    ((compressedVCOracle k X Y).mixedExtractRuntime ME code) LocalSig.Interp.instruments
    (Sum.inl ()) (QReg.of Unit)
    (Equiv.refl ((QReg.of (EnvT k X Y Cm Z)).carrier) :
      (QReg.of (EnvT k X Y Cm Z)).carrier ≃
        ((mixedExtSpec k X Y Cm Z).In (Sum.inl ())).carrier × (QReg.of Unit).carrier)
    (fun _ : (mixedExtSpec k X Y Cm Z).Result (Sum.inl ()) =>
      (QComp.act (SubInstrument.ofKraus (fun _ : PUnit.{v + 1} =>
        prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂)
        (prepK_kraus i x₁ x₀ tic htic y₁ ν₁ ν₂ hν))).bind fun _ =>
        QuantumComp₂.pure PUnit.unit)
  have hactb := QuantumRuntime.run₂_act_bind
    ((compressedVCOracle k X Y).mixedExtractRuntime ME code)
    (SubInstrument.ofKraus (fun _ : PUnit.{v + 1} => prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂)
      (prepK_kraus i x₁ x₀ tic htic y₁ ν₁ ν₂ hν) :
      SubInstrument (QReg.of (EnvT k X Y Cm Z)).carrier
        (ComOut k X Y Cm Z (QReg.of (EnvT k X Y Cm Z))).carrier PUnit.{v + 1})
    (fun _ => QuantumComp₂.pure PUnit.unit)
  show ((((compressedVCOracle k X Y).mixedExtractRuntime ME code).run₂
      LocalSig.Interp.instruments
      (QuantumComp₂.queryBind (Sum.inl ()) (QReg.of Unit)
        (Equiv.refl ((QReg.of (EnvT k X Y Cm Z)).carrier) :
          (QReg.of (EnvT k X Y Cm Z)).carrier ≃
            ((mixedExtSpec k X Y Cm Z).In (Sum.inl ())).carrier × (QReg.of Unit).carrier)
        (fun _ : (mixedExtSpec k X Y Cm Z).Result (Sum.inl ()) =>
          (QComp.act (SubInstrument.ofKraus (fun _ : PUnit.{v + 1} =>
            prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂)
            (prepK_kraus i x₁ x₀ tic htic y₁ ν₁ ν₂ hν))).bind fun _ =>
            QuantumComp₂.pure PUnit.unit))).branch PUnit.unit) = _
  rw [hqb]
  simp only [DSubInstrument.branch_bind_apply_univ, Fintype.sum_unique, hactb,
    DSubInstrument.branch_bind_apply_univ]
  simp only [QuantumRuntime.run₂_pure, SubInstrument.branch_pure_self, LinearMap.id_comp,
    DSubInstrument.branch_frame_apply, DSubInstrument.branch_ofKraus_apply,
    MatrixMap.amplify_conj, hquery, ← MatrixMap.conj_mul]
  rfl

theorem prog_branch_of_ne (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm)
    (htic : Function.Injective tic) (y₁ ν₁ ν₂ : Y) (hν : ν₁ ≠ ν₂)
    {a : PUnit.{w + 1}} (ha : a ≠ PUnit.unit) :
    (((compressedVCOracle k X Y).mixedExtractRuntime ME code).run₂ .instruments
      (prog (Z := Z) i x₁ x₀ tic htic y₁ ν₁ ν₂ hν)).branch a = 0 :=
  absurd (Subsingleton.elim a PUnit.unit) ha

theorem kronecker_one_mulVec_single {A B S : Type} [Fintype A] [DecidableEq A]
    [Fintype S] [DecidableEq S] (M : Matrix B A ℂ) (p : A) (s : S) :
    (M ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (Pi.single (p, s) (1 : ℂ) : A × S → ℂ) =
      lift (Equiv.refl (B × S)) s (M *ᵥ Pi.single p 1) := by
  classical
  ext ⟨b, s'⟩
  by_cases hs : s' = s
  · subst hs
    simp [Matrix.mulVec_single_one, Matrix.col_apply, kroneckerMap_apply, lift_apply]
  · simp [Matrix.mulVec_single_one, Matrix.col_apply, kroneckerMap_apply,
      Matrix.one_apply_ne hs, lift_apply, hs]

theorem prepK_mulVec_single (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm)
    (y₁ ν₁ ν₂ t : Y) :
    prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂ *ᵥ
        (Pi.single (inBas i x₁ t) (1 : ℂ) : EnvT k X Y Cm Z → ℂ) =
      (Real.sqrt 2 : ℂ)⁻¹ • ((Pi.single (outBas x₀ ν₁ (tic (t - y₁)) (inBas i x₁ y₁)) 1 :
          ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z → ℂ) -
        Pi.single (outBas x₀ ν₂ (tic (t - y₁)) (inBas i x₁ y₁)) 1) := by
  classical
  ext r
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, prepK_apply_inBas, Pi.smul_apply, Pi.sub_apply,
    Pi.single_apply, smul_eq_mul]

theorem queryMat_mulVec (i : Fin k) (x₁ : X) (y₁ y₂ : Y) :
    queryMat ME code *ᵥ
        ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁, fun _ ↦ Database.empty) (1 : ℂ) :
            EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) -
          Pi.single (inBas i x₁ y₂, fun _ ↦ Database.empty) 1) =
      cellAmp Y • ∑ a : Y,
        ((Pi.single (inBas i x₁ (y₁ + a), fill (fun _ ↦ Database.empty) i x₁ a) (1 : ℂ) :
            EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) -
          Pi.single (inBas i x₁ (y₂ + a), fill (fun _ ↦ Database.empty) i x₁ a) 1) := by
  classical
  have h1 : ∀ y : Y, basisMatrix (QuantumRuntime.queryEquivIn
        (Equiv.refl ((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) × Unit) :
          EnvT k X Y Cm Z ≃ (Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) × Unit)
        (Fin k → Database X Y)) *ᵥ
        (Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y, fun _ ↦ Database.empty) (1 : ℂ) :
          EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) =
        Pi.single ((⟨Sum.inl i, (x₁, y)⟩, fun _ ↦ Database.empty), ()) 1 := by
    intro y
    rw [basisMatrix_mulVec_single]
    rfl
  have h2 : ∀ (t : Y) (S : Fin k → Database X Y),
      basisMatrix (QuantumRuntime.queryEquivOut
        (Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier)
        (Fin k → Database X Y) Unit) *ᵥ
        (Pi.single ((⟨Sum.inl i, (x₁, t)⟩, S), ()) (1 : ℂ) :
          ((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) ×
            (Fin k → Database X Y)) × Unit → ℂ) =
        Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ t, S) 1 := by
    intro t S
    rw [basisMatrix_mulVec_single]
    rfl
  have hstep1 : queryMat ME code *ᵥ
        ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁, fun _ ↦ Database.empty) (1 : ℂ) :
            EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) -
          Pi.single (inBas i x₁ y₂, fun _ ↦ Database.empty) 1) =
      basisMatrix (QuantumRuntime.queryEquivOut
          (Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier)
          (Fin k → Database X Y) Unit) *ᵥ
        ((cohU ME code ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ
          (basisMatrix (QuantumRuntime.queryEquivIn
              (Equiv.refl ((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) × Unit) :
                EnvT k X Y Cm Z ≃ (Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) × Unit)
              (Fin k → Database X Y)) *ᵥ
            ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁, fun _ ↦ Database.empty) (1 : ℂ) :
                EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) -
              Pi.single (inBas i x₁ y₂, fun _ ↦ Database.empty) 1))) := by
    show (basisMatrix (QuantumRuntime.queryEquivOut
          (Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier)
          (Fin k → Database X Y) Unit) *
        ((cohU ME code ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
          basisMatrix (QuantumRuntime.queryEquivIn
            (Equiv.refl ((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) × Unit) :
              EnvT k X Y Cm Z ≃ (Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) × Unit)
            (Fin k → Database X Y)))) *ᵥ _ = _
    simp only [Matrix.mulVec_mulVec]
  rw [hstep1, Matrix.mulVec_sub, h1, h1]
  have h3 : (cohU ME code ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ
        ((Pi.single ((⟨Sum.inl i, (x₁, y₁)⟩, fun _ ↦ Database.empty), ()) (1 : ℂ) :
            ((Σ p : Fin k ⊕ Unit, (extIn k X Y Cm Z p).carrier) ×
              (Fin k → Database X Y)) × Unit → ℂ) -
          Pi.single ((⟨Sum.inl i, (x₁, y₂)⟩, fun _ ↦ Database.empty), ()) 1) =
      lift (Equiv.refl _) () (cohU ME code *ᵥ
        ((Pi.single (⟨Sum.inl i, (x₁, y₁)⟩, fun _ ↦ Database.empty) (1 : ℂ)) -
          Pi.single (⟨Sum.inl i, (x₁, y₂)⟩, fun _ ↦ Database.empty) 1)) := by
    rw [Matrix.mulVec_sub, kronecker_one_mulVec_single, kronecker_one_mulVec_single,
      ← map_sub, ← Matrix.mulVec_sub]
  rw [h3, cohU_mulVec_sub, map_smul, map_sum, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_sub, lift_single, Matrix.mulVec_sub, Equiv.refl_symm, Equiv.refl_apply, h2]

theorem progMat_mulVec (i : Fin k) {x₁ x₀ : X} (tic : Y → TpIC k Cm)
    {y₁ y₂ ν₁ ν₂ : Y} :
    progMat i x₁ x₀ tic y₁ ν₁ ν₂ ME code *ᵥ
        ((Real.sqrt 2 : ℂ)⁻¹ • ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁,
              fun _ ↦ Database.empty) (1 : ℂ) :
            EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) -
          Pi.single (inBas i x₁ y₂, fun _ ↦ Database.empty) 1)) =
      psi (Z := Z) i x₁ x₀ tic y₁ y₂ ν₁ ν₂ := by
  classical
  have hhalf : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hterm : ∀ (t : Y) (S : Fin k → Database X Y),
      (prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂ ⊗ₖ
          (1 : Matrix (Fin k → Database X Y) (Fin k → Database X Y) ℂ)) *ᵥ
          (Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ t, S) (1 : ℂ) :
            EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) =
        (Real.sqrt 2 : ℂ)⁻¹ • ((Pi.single (bas x₀ ν₁ (tic (t - y₁)) 0 (inBas i x₁ y₁) S) 1 :
            ComReg k X Y Cm Z → ℂ) -
          Pi.single (bas x₀ ν₂ (tic (t - y₁)) 0 (inBas i x₁ y₁) S) 1) := by
    intro t S
    rw [kronecker_one_mulVec_single, prepK_mulVec_single, map_smul, map_sub,
      lift_single, lift_single]
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    rfl
  rw [progMat, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, queryMat_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sum]
  have hsum : (∑ a : Y, (prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂ ⊗ₖ
          (1 : Matrix (Fin k → Database X Y) (Fin k → Database X Y) ℂ)) *ᵥ
          ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ (y₁ + a),
              fill (fun _ ↦ Database.empty) i x₁ a) (1 : ℂ) :
            EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) -
            Pi.single (inBas i x₁ (y₂ + a), fill (fun _ ↦ Database.empty) i x₁ a) 1)) =
      ∑ a : Y, (Real.sqrt 2 : ℂ)⁻¹ •
        ((Pi.single (bas x₀ ν₁ (tic a) 0 (inBas i x₁ y₁)
            (fill (fun _ ↦ Database.empty) i x₁ a)) 1 :
          ComReg k X Y Cm Z → ℂ) -
          Pi.single (bas x₀ ν₂ (tic a) 0 (inBas i x₁ y₁)
            (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
          (Pi.single (bas x₀ ν₁ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
              (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
            Pi.single (bas x₀ ν₂ (tic (a + (y₂ - y₁))) 0 (inBas i x₁ y₁)
              (fill (fun _ ↦ Database.empty) i x₁ a)) 1)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mulVec_sub, hterm, hterm]
    have ht1 : y₁ + a - y₁ = a := by abel
    have ht2 : y₂ + a - y₁ = a + (y₂ - y₁) := by abel
    rw [ht1, ht2]
    exact (smul_sub _ _ _).symm
  rw [hsum]
  simp only [← Finset.smul_sum, psi, smul_smul]
  rw [smul_smul]
  congr 1
  linear_combination (cellAmp Y) * hhalf

/-- **Exact commutation error of the one-query witness.** -/
theorem comError_prog_eq (i : Fin k) {x₁ x₀ : X} (hx : x₀ ≠ x₁)
    (tic : Y → TpIC k Cm) (htic : Function.Injective tic)
    {y₁ y₂ ν₁ ν₂ : Y} (hy : y₁ ≠ y₂) (hν : ν₁ ≠ ν₂) :
    ∃ ρ : SubState (QReg.of (EnvT k X Y Cm Z)),
      comError (compressedVCOracle k X Y) ME code i
          (prog (Z := Z) i x₁ x₀ tic htic y₁ ν₁ ν₂ hν) ρ =
        ENNReal.ofReal ((∑ a : Y,
          (((flipsAt ME code i (tic a) x₀ (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ) +
            ((flipsAt ME code i (tic (a + (y₂ - y₁))) x₀
              (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ))) /
            (Fintype.card Y : ℝ) ^ 2) := by
  classical
  set a₀ : EnvT k X Y Cm Z → ℂ := (Real.sqrt 2 : ℂ)⁻¹ •
    ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (1 : ℂ)) -
      Pi.single (inBas i x₁ y₂) 1) with ha₀
  have hne : inBas (Cm := Cm) (Z := Z) i x₁ y₁ ≠ inBas i x₁ y₂ :=
    fun h ↦ hy (inBas_injective (Y := Y) (Cm := Cm) (Z := Z) i x₁ h)
  have hnorm : ∑ p, ‖a₀ p‖ ^ 2 = 1 := by
    have hsum : ∑ p, ‖(((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (1 : ℂ) :
        EnvT k X Y Cm Z → ℂ) - Pi.single (inBas i x₁ y₂) 1 :
        EnvT k X Y Cm Z → ℂ) p)‖ ^ 2 = 2 := by
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ (inBas (Cm := Cm) (Z := Z) i x₁ y₁)),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem
          (i := inBas (Cm := Cm) (Z := Z) i x₁ y₂)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [Finset.mem_singleton]
            exact fun h => hne h.symm⟩)]
      have hzero : ∑ p ∈ (Finset.univ \ {inBas (Cm := Cm) (Z := Z) i x₁ y₁}) \
            {inBas (Cm := Cm) (Z := Z) i x₁ y₂},
          ‖(((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (1 : ℂ) :
              EnvT k X Y Cm Z → ℂ) - Pi.single (inBas i x₁ y₂) 1 :
              EnvT k X Y Cm Z → ℂ) p)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hp
        simp [Pi.sub_apply, Pi.single_apply, hp.1.2, hp.2]
      rw [hzero]
      simp only [Pi.sub_apply, Pi.single_apply, hne, Ne.symm hne, ite_true, ite_false,
        sub_zero, zero_sub, norm_one, norm_neg, one_pow, add_zero]
      norm_num
    have h1 : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [ha₀]
    simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, hsum, h1]
    norm_num
  have htr : (vecMulVec a₀ (star a₀)).trace.re ≤ 1 := by
    have h : (vecMulVec a₀ (star a₀)).trace.re = ∑ p, ‖a₀ p‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply,
        Complex.re_sum, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [h, hnorm]
  refine ⟨⟨vecMulVec a₀ (star a₀), posSemidef_vecMulVec_self_star a₀, htr⟩, ?_⟩
  have hv : (⟨vecMulVec a₀ (star a₀), posSemidef_vecMulVec_self_star a₀, htr⟩ :
        SubState (QReg.of (EnvT k X Y Cm Z))).matrix ⊗ₖ
        (compressedVCOracle k X Y).init.matrix =
      vecMulVec ((Real.sqrt 2 : ℂ)⁻¹ •
        ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁, fun _ ↦ Database.empty) (1 : ℂ) :
            EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) -
          Pi.single (inBas i x₁ y₂, fun _ ↦ Database.empty) 1))
        (star ((Real.sqrt 2 : ℂ)⁻¹ •
          ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁, fun _ ↦ Database.empty) (1 : ℂ) :
              EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) -
            Pi.single (inBas i x₁ y₂, fun _ ↦ Database.empty) 1))) := by
    change kroneckerMap (fun x1 x2 ↦ x1 * x2) (vecMulVec a₀ (star a₀))
        (Matrix.single (fun _ ↦ Database.empty) (fun _ ↦ Database.empty) (1 : ℂ)) = _
    rw [vecMulVec_kronecker_single]
    congr 1 <;> simp only [ha₀, map_smul, map_sub, lift_single, Equiv.refl_symm,
      Equiv.refl_apply, Pi.star_def] <;> rfl
  have hcom := comError_of_pure (compressedVCOracle k X Y) ME code PUnit.unit
    (progMat i x₁ x₀ tic y₁ ν₁ ν₂ ME code)
    (prog_branch ME code i x₁ x₀ tic htic y₁ ν₁ ν₂ hν)
    (fun a ha ↦ prog_branch_of_ne ME code i x₁ x₀ tic htic y₁ ν₁ ν₂ hν ha)
    ((Real.sqrt 2 : ℂ)⁻¹ •
      ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁, fun _ ↦ Database.empty) (1 : ℂ) :
          EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) -
        Pi.single (inBas i x₁ y₂, fun _ ↦ Database.empty) 1)) hv
  rw [hcom]
  have hmul : (comDefect (compressedVCOracle k X Y) ME code
        (QReg.of (EnvT k X Y Cm Z)) i *
      progMat i x₁ x₀ tic y₁ ν₁ ν₂ ME code) *ᵥ
      ((Real.sqrt 2 : ℂ)⁻¹ •
        ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁, fun _ ↦ Database.empty) (1 : ℂ) :
            EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) -
          Pi.single (inBas i x₁ y₂, fun _ ↦ Database.empty) 1)) =
      comDefect (compressedVCOracle k X Y) ME code (QReg.of (EnvT k X Y Cm Z)) i *ᵥ
        psi (Z := Z) i x₁ x₀ tic y₁ y₂ ν₁ ν₂ := by
    rw [Matrix.mulVec_mulVec, progMat_mulVec ME code i tic]
  rw [hmul]
  exact congrArg ENNReal.ofReal
    (sum_norm_defect_psi ME code i hx tic htic hy hν)

/-- Every valid `κ` dominates the one-query flip average. -/
theorem flips_le_of_comBound {κ : ℕ → ℝ≥0∞}
    (hκ : ComBound.{v, w} (compressedVCOracle k X Y) ME code κ)
    (i : Fin k) {x₁ x₀ : X} (hx : x₀ ≠ x₁)
    (tic : Y → TpIC k Cm) (htic : Function.Injective tic)
    {y₁ y₂ ν₁ ν₂ : Y} (hy : y₁ ≠ y₂) (hν : ν₁ ≠ ν₂) :
    ENNReal.ofReal ((∑ a : Y,
      (((flipsAt ME code i (tic a) x₀ (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ) +
        ((flipsAt ME code i (tic (a + (y₂ - y₁))) x₀
          (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ))) /
        (Fintype.card Y : ℝ) ^ 2) ≤ κ 1 := by
  obtain ⟨ρ, hρ⟩ := comError_prog_eq ME code i hx tic htic hy hν
  rw [← hρ]
  exact hκ.1 i 1 _ ρ (prog_isTotalQueryBound i x₁ x₀ tic htic y₁ ν₁ ν₂ hν)

end growth


section merkle2

open BinaryTree MerkleTreeHashing MerkleTreeExtractor

variable {X Y Msg Salt : Type} [DecidableEq X] [LinearOrder Y] [Fintype Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Salt] [LinearOrder Salt]

/-- Labels that `treeWith` places at internal positions. -/
def intT (R : Y → Option (Y × Y)) : Skeleton → Y → List Y
  | .leaf, _ => []
  | .internal l r, u => u :: (match R u with
      | none => []
      | some (a, b) => intT R l a ++ intT R r b)

theorem intT_none (R : Y → Option (Y × Y)) {l r : Skeleton} {u : Y} (h : R u = none) :
    intT R (.internal l r) u = [u] := by
  simp only [intT, h]

theorem intT_some (R : Y → Option (Y × Y)) {l r : Skeleton} {u a b : Y} (h : R u = some (a, b)) :
    intT R (.internal l r) u = u :: (intT R l a ++ intT R r b) := by
  simp only [intT, h]

theorem mem_intT_self (R : Y → Option (Y × Y)) {l r : Skeleton} (u : Y) :
    u ∈ intT R (.internal l r) u := by
  cases h : R u with
  | none => rw [intT_none R h]; exact List.mem_cons_self
  | some p => obtain ⟨a, b⟩ := p; rw [intT_some R h]; exact List.mem_cons_self

theorem tw_none (R : Y → Option (Y × Y)) {l r : Skeleton}
    (key : SkeletonInternalIndex (.internal l r) → Unit) {u : Y} (h : R u = none) :
    treeWith (fun _ => R) (.internal l r) key u = .internal (some u)
      (populateDown l (fun _ : Option Y => (none, none)) none)
      (populateDown r (fun _ : Option Y => (none, none)) none) := by
  simp only [treeWith, h]

theorem tw_some (R : Y → Option (Y × Y)) {l r : Skeleton}
    (key : SkeletonInternalIndex (.internal l r) → Unit) {u a b : Y} (h : R u = some (a, b)) :
    treeWith (fun _ => R) (.internal l r) key u = .internal (some u)
      (treeWith (fun _ => R) l (fun p => key (.ofLeft p)) a)
      (treeWith (fun _ => R) r (fun p => key (.ofRight p)) b) := by
  simp only [treeWith, h]

theorem tw_congr (R R' : Y → Option (Y × Y)) :
    ∀ (s : Skeleton) (key : SkeletonInternalIndex s → Unit) (u : Y),
      (∀ v ∈ intT R s u, R' v = R v) →
        treeWith (fun _ => R') s key u = treeWith (fun _ => R) s key u
  | .leaf, _, _, _ => rfl
  | .internal l r, key, u, h => by
    have hu : R' u = R u := h u (mem_intT_self R u)
    cases hc : R u with
    | none => rw [tw_none R' key (hu.trans hc), tw_none R key hc]
    | some p =>
      obtain ⟨a, b⟩ := p
      have hs := intT_some R (l := l) (r := r) hc
      rw [tw_some R' key (hu.trans hc), tw_some R key hc,
        tw_congr R R' l _ a (fun v hv => h v (by rw [hs]; simp [hv])),
        tw_congr R R' r _ b (fun v hv => h v (by rw [hs]; simp [hv]))]

theorem pd_get : ∀ (s : Skeleton) (i : SkeletonNodeIndex s),
    (populateDown s (fun _ : Option Y => (none, none)) none).get i = none
  | .leaf, .ofLeaf => rfl
  | .internal _ _, .ofInternal => rfl
  | .internal l _, .ofLeft i => pd_get l i
  | .internal _ r, .ofRight i => pd_get r i

theorem pd_root (s : Skeleton) :
    (populateDown s (fun _ : Option Y => (none, none)) none).getRootValue = none := by
  cases s <;> rfl

theorem internal_ne_left {l r : Skeleton} {a a' : Option Y} {L L' : FullData (Option Y) l}
    {Rt Rt' : FullData (Option Y) r} (h : L ≠ L') :
    (FullData.internal a L Rt : FullData (Option Y) (.internal l r)) ≠ .internal a' L' Rt' := by
  intro he
  injection he with _ _ _ h2 _
  exact h h2

theorem internal_ne_right {l r : Skeleton} {a a' : Option Y} {L L' : FullData (Option Y) l}
    {Rt Rt' : FullData (Option Y) r} (h : Rt ≠ Rt') :
    (FullData.internal a L Rt : FullData (Option Y) (.internal l r)) ≠ .internal a' L' Rt' := by
  intro he
  injection he with _ _ _ _ h3
  exact h h3

theorem ne_of_root_ne {s : Skeleton} {T T' : FullData (Option Y) s}
    (h : T.getRootValue ≠ T'.getRootValue) : T ≠ T' := fun he => h (he ▸ rfl)

theorem tw_ne (R R' : Y → Option (Y × Y)) (y : Y) (hoff : ∀ v, v ≠ y → R' v = R v)
    (hy : R' y ≠ R y) :
    ∀ (s : Skeleton) (key : SkeletonInternalIndex s → Unit) (u : Y),
      y ∈ intT R s u → treeWith (fun _ => R') s key u ≠ treeWith (fun _ => R) s key u
  | .leaf, _, _, h => by cases h
  | .internal l r, key, u, h => by
    by_cases hu : u = y
    · subst hu
      cases hc : R u with
      | none =>
        cases hc' : R' u with
        | none => exact absurd (hc'.trans hc.symm) hy
        | some p =>
          obtain ⟨a, b⟩ := p
          rw [tw_some R' key hc', tw_none R key hc]
          refine internal_ne_left (ne_of_root_ne ?_)
          rw [treeWith_getRootValue, pd_root]
          simp
      | some p =>
        obtain ⟨a, b⟩ := p
        cases hc' : R' u with
        | none =>
          rw [tw_none R' key hc', tw_some R key hc]
          refine internal_ne_left (ne_of_root_ne ?_)
          rw [treeWith_getRootValue, pd_root]
          simp
        | some p' =>
          obtain ⟨a', b'⟩ := p'
          rw [tw_some R' key hc', tw_some R key hc]
          by_cases ha : a' = a
          · subst ha
            have hb : b' ≠ b := by
              intro hb; subst hb; exact hy (hc'.trans hc.symm)
            refine internal_ne_right (ne_of_root_ne ?_)
            rw [treeWith_getRootValue, treeWith_getRootValue]
            simpa using hb
          · refine internal_ne_left (ne_of_root_ne ?_)
            rw [treeWith_getRootValue, treeWith_getRootValue]
            simpa using ha
    · have hR : R' u = R u := hoff u hu
      cases hc : R u with
      | none =>
        rw [intT_none R hc] at h
        exact absurd (List.mem_singleton.mp h).symm hu
      | some p =>
        obtain ⟨a, b⟩ := p
        rw [intT_some R hc] at h
        rw [tw_some R' key (hR.trans hc), tw_some R key hc]
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hu
        rcases List.mem_append.mp h with h | h
        · exact internal_ne_left (tw_ne R R' y hoff hy l _ a h)
        · exact internal_ne_right (tw_ne R R' y hoff hy r _ b h)

theorem rp_update_of_not_range {A B : Type} [Fintype A] [LinearOrder A] [Fintype B] [LinearOrder B]
    (encode : A × B → X) {D : X → Option Y} {x : X} {y : Y} (hn : ∀ p, encode p ≠ x) (u : Y) :
    resolvePair encode (Function.update D x (some y)) u = resolvePair encode D u := by
  change (leastPre (fun p : Lex (A × B) => encode (ofLex p)) (Function.update D x (some y)) u).map
      ofLex = (leastPre (fun p : Lex (A × B) => encode (ofLex p)) D u).map ofLex
  congr 1
  change leastOf _ = leastOf _
  congr 1
  refine Finset.filter_congr fun b _ => ?_
  rw [Function.update_of_ne (hn _)]

theorem rp_least {A B : Type} [Fintype A] [LinearOrder A] [Fintype B] [LinearOrder B]
    (encode : A × B → X) (D : X → Option Y) (x0 : A × B)
    (hmin : ∀ q : A × B, toLex x0 ≤ toLex q) {u : Y} (hD : D (encode x0) = some u) :
    resolvePair encode D u = some x0 := by
  have h : leastPre (fun p : Lex (A × B) => encode (ofLex p)) D u = some (toLex x0) := by
    change (Finset.univ.filter fun a : Lex (A × B) => D (encode (ofLex a)) = some u).min =
      ((toLex x0 : Lex (A × B)) : WithTop (Lex (A × B)))
    refine le_antisymm (Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩))
      (Finset.le_min fun b _ => WithTop.coe_le_coe.mpr (hmin (ofLex b)))
  change (leastPre (fun p : Lex (A × B) => encode (ofLex p)) D u).map ofLex = some x0
  rw [h]
  rfl

theorem lex_min {A B : Type} [LinearOrder A] [LinearOrder B] {a0 : A} {b0 : B}
    (ha : ∀ a, a0 ≤ a) (hb : ∀ b, b0 ≤ b) (q : A × B) : toLex (a0, b0) ≤ toLex q := by
  rcases (ha q.1).lt_or_eq with h | h
  · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl h)
  · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨h, hb q.2⟩)

variable (enc : QueryEncoding X Unit Unit (Msg × Salt) Y)

theorem ext_eq_of {d : ℕ} {rt : Y} {D D' : Database X Y}
    (ht : treeWith (fun _ : Unit => resolvePair (enc.node ()) D') (Skeleton.perfect d)
      (fun _ => ()) rt =
      treeWith (fun _ : Unit => resolvePair (enc.node ()) D) (Skeleton.perfect d) (fun _ => ()) rt)
    (hl : ∀ i, SaltedMerkle.extLeaf enc d rt D' i = SaltedMerkle.extLeaf enc d rt D i) :
    SaltedMerkle.extract enc d rt D' = SaltedMerkle.extract enc d rt D := by
  simp only [SaltedMerkle.extract, ht, hl]

open scoped Classical in
/-- Flips at the least node address are exactly the internal labels. -/
theorem flips_eq_intT (hsep : ∀ c p, enc.node () c ≠ enc.leaf () p) (d : ℕ) (rt : Y)
    {D : Database X Y} {y0 : Y} (hy0 : ∀ y, y0 ≤ y) (hx : D (enc.node () (y0, y0)) = none) :
    (Finset.univ.filter fun b : Y =>
      SaltedMerkle.extract enc d rt (Function.update D (enc.node () (y0, y0)) (some b)) ≠
        SaltedMerkle.extract enc d rt D) =
      (intT (resolvePair (enc.node ()) D) (Skeleton.perfect d) rt).toFinset := by
  classical
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · intro hb
    by_contra hn
    apply hb
    have ht := tw_congr (resolvePair (enc.node ()) D)
      (resolvePair (enc.node ()) (Function.update D (enc.node () (y0, y0)) (some b)))
      (Skeleton.perfect d) (fun _ => ()) rt
      (fun v hv => resolvePair_update _ hx (fun h => hn (h ▸ hv)))
    refine ext_eq_of enc ht fun i => ?_
    have hr : resolvePair (enc.leaf ()) (Function.update D (enc.node () (y0, y0)) (some b)) =
        resolvePair (enc.leaf ()) D :=
      funext (rp_update_of_not_range _ fun p h => hsep (y0, y0) p h.symm)
    simp only [SaltedMerkle.extLeaf, ht, hr]
  · intro hb he
    have ht := congrArg (fun e => e.2.2) he
    have hnew : resolvePair (enc.node ())
        (Function.update D (enc.node () (y0, y0)) (some b)) b = some (y0, y0) :=
      rp_least _ _ _ (lex_min hy0 hy0) (Function.update_self _ _ _)
    have hold : resolvePair (enc.node ()) D b ≠ some (y0, y0) := by
      intro h
      have hspec := resolvePair_spec h
      rw [hx] at hspec
      cases hspec
    exact tw_ne (resolvePair (enc.node ()) D)
      (resolvePair (enc.node ()) (Function.update D (enc.node () (y0, y0)) (some b))) b
      (fun v hv => resolvePair_update _ hx hv) (by rw [hnew]; exact Ne.symm hold)
      (Skeleton.perfect d) (fun _ => ()) rt hb ht

/-- Resolver of a one-entry node database. -/
theorem resolvePair_single_entry (u v a w : Y) :
    resolvePair (enc.node ()) (Function.update Database.empty (enc.node () (u, v)) (some a)) w =
      if w = a then some (u, v) else none := by
  classical
  by_cases h : w = a
  · subst h
    simp only [ite_true]
    refine resolvePair_eq_some (by simp) fun q hq => ?_
    by_cases hq' : enc.node () q = enc.node () (u, v)
    · exact enc.node_injective () hq'
    · rw [Function.update_of_ne hq'] at hq
      simp [Database.empty] at hq
  · simp only [h, ite_false]
    cases hr : resolvePair (enc.node ())
        (Function.update Database.empty (enc.node () (u, v)) (some a)) w with
    | none => rfl
    | some p =>
      have hspec := resolvePair_spec hr
      by_cases hp : enc.node () p = enc.node () (u, v)
      · rw [hp, Function.update_self] at hspec
        exact absurd (Option.some.inj hspec).symm h
      · rw [Function.update_of_ne hp] at hspec
        simp [Database.empty] at hspec

theorem intT_subset {u v a : Y} :
    ∀ (s : Skeleton) (w : Y), w = a ∨ w = u ∨ w = v →
      ∀ z ∈ intT (fun w => if w = a then some (u, v) else none) s w, z = a ∨ z = u ∨ z = v
  | .leaf, _, _, z, hz => by cases hz
  | .internal l r, w, hw, z, hz => by
    by_cases hwa : w = a
    · rw [hwa] at hz
      rw [intT_some _ (show (fun w => if w = a then some (u, v) else none) a = some (u, v) by simp)] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl rfl
      rcases List.mem_append.mp hz with hz | hz
      · exact intT_subset l u (Or.inr (Or.inl rfl)) z hz
      · exact intT_subset r v (Or.inr (Or.inr rfl)) z hz
    · rw [intT_none _ (by simp [hwa])] at hz
      rw [List.mem_singleton.mp hz]
      exact hw

end merkle2


section salted

open BinaryTree MerkleTreeHashing MerkleTreeExtractor

variable {k : ℕ} {X Y Msg Salt Z : Type} [DecidableEq X] [LinearOrder Y] [Fintype Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Salt] [LinearOrder Salt]
  [Fintype Z] [DecidableEq Z] [AddGroup Z] [Fintype X] [AddCommGroup Y]
  (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) (d : Fin k → ℕ)
  (code : TpDCode k (DmOf (fun i ↦ 2 ^ d i) Msg fun i ↦ SaltedMerkle.Td Y Salt (d i)) Z)

/-- The index tuple with the single position `(i, c)`. -/
def tic1 (i : Fin k) (c : Y) : TpIC k Y :=
  ⟨TupleLen.ofNat 1 Nat.one_pos i.pos, fun _ ↦ (i, c)⟩

theorem tic1_injective (i : Fin k) : Function.Injective (fun r : Y ↦ tic1 i r) := by
  intro r r' h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  have h3 := congrFun (eq_of_heq h2) ⟨0, Nat.one_pos⟩
  exact congrArg Prod.snd h3

theorem tic1_idx_injective (i : Fin k) (c : Y) : Function.Injective (tic1 i c).idx :=
  fun p q _ ↦ (show Subsingleton (Fin 1) from inferInstance).elim p q

/-- Salted flips at the least node address, from a one-entry node database. -/
theorem salted_flips_card {hk : 0 < k} (hd : 2 ≤ d ⟨0, hk⟩)
    (hsep : ∀ c p, enc.node () c ≠ enc.leaf () p)
    {y0 v : Y} (hy0 : ∀ y, y0 ≤ y) (hv : v ≠ y0) (r a : Y) :
    (flipsAt (SaltedMerkle.multiExtract enc d) code ⟨0, hk⟩ (tic1 ⟨0, hk⟩ r)
        (enc.node () (y0, y0))
        (fill (fun _ ↦ Database.empty) ⟨0, hk⟩ (enc.node () (y0, v)) a)).card =
      if r = a then (if a = y0 ∨ a = v then 2 else 3) else 1 := by
  classical
  set i : Fin k := ⟨0, hk⟩ with hi
  set D : Database X Y := Function.update Database.empty (enc.node () (y0, v)) (some a) with hD
  have hx1 : enc.node () (y0, v) ≠ enc.node () (y0, y0) :=
    fun h ↦ hv (congrArg Prod.snd (enc.node_injective () h))
  have hDx0 : D (enc.node () (y0, y0)) = none := by
    rw [hD, Function.update_of_ne (Ne.symm hx1)]
    rfl
  have hfill : ∀ b : Y, fill (fill (fun _ ↦ Database.empty) i (enc.node () (y0, v)) a) i
        (enc.node () (y0, y0)) b =
      Function.update (fun _ ↦ Database.empty) i
        (Function.update D (enc.node () (y0, y0)) (some b)) := by
    intro b
    funext j
    by_cases hj : j = i
    · subst hj
      simp [fill, hD]
    · simp [fill, Function.update_of_ne hj]
  have hbase : fill (fun _ ↦ Database.empty) i (enc.node () (y0, v)) a =
      Function.update (fun _ ↦ Database.empty) i D := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [fill, hD]
    · simp [fill, Function.update_of_ne hj]
  have hiff : ∀ b : Y,
      gcode (SaltedMerkle.multiExtract enc d) code (tic1 i r)
          (fill (fill (fun _ ↦ Database.empty) i (enc.node () (y0, v)) a) i
            (enc.node () (y0, y0)) b) ≠
        gcode (SaltedMerkle.multiExtract enc d) code (tic1 i r)
          (fill (fun _ ↦ Database.empty) i (enc.node () (y0, v)) a) ↔
      SaltedMerkle.extract enc (d i) r
          (Function.update D (enc.node () (y0, y0)) (some b)) ≠
        SaltedMerkle.extract enc (d i) r D := by
    intro b
    rw [hfill, hbase]
    constructor
    · intro h he
      apply h
      rw [gcode, gcode]
      congr 1
      refine Sigma.ext rfl ?_
      refine heq_of_eq ?_
      funext j
      have hj : j = ⟨0, Nat.one_pos⟩ := by
        apply Fin.ext
        have hjlen : j.val < 1 := j.isLt
        simp
        omega
      subst hj
      have hinj : Function.Injective (tic1 i r).idx := tic1_idx_injective i r
      simp only [SaltedMerkle.multiExtract, hinj, ite_true]
      exact he
    · intro h he
      apply h
      have h0 := congrFun (eq_of_heq (Sigma.mk.inj (code.enc_injective he)).2)
        ⟨0, Nat.one_pos⟩
      exact h0
  have hset : flipsAt (SaltedMerkle.multiExtract enc d) code i (tic1 i r)
        (enc.node () (y0, y0)) (fill (fun _ ↦ Database.empty) i (enc.node () (y0, v)) a) =
      (intT (resolvePair (enc.node ()) D) (Skeleton.perfect (d i)) r).toFinset := by
    unfold flipsAt
    rw [← flips_eq_intT enc hsep (d i) r hy0 hDx0]
    exact Finset.filter_congr fun b _ ↦ hiff b
  rw [hset]
  have hR : resolvePair (enc.node ()) D =
      fun w ↦ if w = a then some (y0, v) else none :=
    funext fun w ↦ resolvePair_single_entry enc y0 v a w
  obtain ⟨m, hm⟩ : ∃ m, d i = m + 2 := ⟨d i - 2, by omega⟩
  by_cases hr : r = a
  · subst hr
    simp only [ite_true]
    rw [hR, hm]
    have hsub : ∀ z ∈ intT (fun w ↦ if w = r then some (y0, v) else none)
        (Skeleton.perfect (m + 2)) r, z = r ∨ z = y0 ∨ z = v :=
      fun z hz ↦ intT_subset (Skeleton.perfect (m + 2)) r (Or.inl rfl) z hz
    have hmem : ∀ z ∈ ({r, y0, v} : Finset Y),
        z ∈ intT (fun w ↦ if w = r then some (y0, v) else none)
          (Skeleton.perfect (m + 2)) r := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have hperf : Skeleton.perfect (m + 2) =
          .internal (Skeleton.perfect (m + 1)) (Skeleton.perfect (m + 1)) := rfl
      rw [hperf, intT_some _ (show (fun w ↦ if w = r then some (y0, v) else none) r = some (y0, v) by simp)]
      rcases hz with rfl | rfl | rfl
      · exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
        have hperf1 : Skeleton.perfect (m + 1) =
            .internal (Skeleton.perfect m) (Skeleton.perfect m) := rfl
        rw [hperf1]
        exact mem_intT_self _ _
      · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        have hperf1 : Skeleton.perfect (m + 1) =
            .internal (Skeleton.perfect m) (Skeleton.perfect m) := rfl
        rw [hperf1]
        exact mem_intT_self _ _
    have hfin : (intT (fun w ↦ if w = r then some (y0, v) else none)
        (Skeleton.perfect (m + 2)) r).toFinset = {r, y0, v} := by
      ext z
      simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz ↦ hsub z hz, fun hz ↦ hmem z (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hz)⟩
    rw [hfin]
    by_cases ha : r = y0 ∨ r = v
    · simp only [ha, ite_true]
      rcases ha with rfl | rfl
      · simp [Finset.card_insert_of_notMem, hv, Ne.symm hv]
      · simp [Finset.card_insert_of_notMem, hv, Ne.symm hv]
    · simp only [ha, ite_false]
      rw [not_or] at ha
      simp [ha.1, ha.2, Ne.symm hv, Finset.card_insert_of_notMem]
  · simp only [hr, ite_false]
    rw [hR, hm]
    have hperf : Skeleton.perfect (m + 2) =
        .internal (Skeleton.perfect (m + 1)) (Skeleton.perfect (m + 1)) := rfl
    rw [hperf, intT_none _ (by simp [hr])]
    simp

/-- **Salted Merkle growth at one call**: depth at least two at oracle `0` forces
`κ 1 ≥ 3 / |Y|`, above the zero-call constant `2 / |Y|`. -/
theorem salted_kappa_one_ge {hk : 0 < k} (hd : 2 ≤ d ⟨0, hk⟩)
    (hsep : ∀ c p, enc.node () c ≠ enc.leaf () p)
    (hY : 2 ≤ Fintype.card Y) {κ : ℕ → ℝ≥0∞}
    (hκ : ComBound.{v, w} (compressedVCOracle k X Y)
      (SaltedMerkle.multiExtract enc d) code κ) :
    3 / (Fintype.card Y : ℝ≥0∞) ≤ κ 1 := by
  classical
  obtain ⟨y0, hy0⟩ : ∃ y0 : Y, ∀ y, y0 ≤ y := by
    have hne : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
    exact ⟨Finset.min' Finset.univ (Finset.univ_nonempty), fun y ↦
      Finset.min'_le _ _ (Finset.mem_univ y)⟩
  obtain ⟨v, hv⟩ : ∃ v : Y, v ≠ y0 := by
    by_contra h
    rw [not_exists] at h
    have : Fintype.card Y ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      exact fun a b ↦ by rw [not_not.mp (h a), not_not.mp (h b)]
    omega
  obtain ⟨y₁, y₂, hy⟩ : ∃ y₁ y₂ : Y, y₁ ≠ y₂ := by
    refine ⟨y0, v, Ne.symm hv⟩
  have hx : enc.node () (y0, y0) ≠ enc.node () (y0, v) :=
    fun h ↦ hv (congrArg Prod.snd (enc.node_injective () h)).symm
  have hbound := flips_le_of_comBound (SaltedMerkle.multiExtract enc d) code hκ
    ⟨0, hk⟩ hx (fun r : Y ↦ tic1 ⟨0, hk⟩ r) (tic1_injective ⟨0, hk⟩) hy hy
  have hsum : (∑ a : Y,
      (((flipsAt (SaltedMerkle.multiExtract enc d) code ⟨0, hk⟩ (tic1 ⟨0, hk⟩ a)
          (enc.node () (y0, y0))
          (fill (fun _ ↦ Database.empty) ⟨0, hk⟩ (enc.node () (y0, v)) a)).card : ℝ) +
        ((flipsAt (SaltedMerkle.multiExtract enc d) code ⟨0, hk⟩
            (tic1 ⟨0, hk⟩ (a + (y₂ - y₁))) (enc.node () (y0, y0))
            (fill (fun _ ↦ Database.empty) ⟨0, hk⟩ (enc.node () (y0, v)) a)).card : ℝ))) =
      4 * Fintype.card Y - 2 := by
    have hterm : ∀ a : Y,
        ((flipsAt (SaltedMerkle.multiExtract enc d) code ⟨0, hk⟩ (tic1 ⟨0, hk⟩ a)
            (enc.node () (y0, y0))
            (fill (fun _ ↦ Database.empty) ⟨0, hk⟩ (enc.node () (y0, v)) a)).card : ℝ) +
          ((flipsAt (SaltedMerkle.multiExtract enc d) code ⟨0, hk⟩
              (tic1 ⟨0, hk⟩ (a + (y₂ - y₁))) (enc.node () (y0, y0))
              (fill (fun _ ↦ Database.empty) ⟨0, hk⟩ (enc.node () (y0, v)) a)).card : ℝ) =
        4 - (if a = y0 ∨ a = v then 1 else 0) := by
      intro a
      rw [salted_flips_card enc d code hd hsep hy0 hv a a,
        salted_flips_card enc d code hd hsep hy0 hv (a + (y₂ - y₁)) a]
      have hδ : a + (y₂ - y₁) ≠ a := by
        intro h
        have : y₂ - y₁ = 0 := by
          have h1 := add_left_cancel (a := a) (b := y₂ - y₁) (c := 0) (by simpa using h)
          exact h1
        exact hy (sub_eq_zero.mp this).symm
      simp only [ite_true, hδ, ite_false]
      by_cases ha : a = y0 ∨ a = v <;> simp [ha] <;> norm_num
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcount : (∑ a : Y, (if a = y0 ∨ a = v then (1 : ℝ) else 0)) = 2 := by
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ y0),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hv]⟩)]
      have hzero : ∑ a ∈ (Finset.univ \ {y0}) \ {v},
          (if a = y0 ∨ a = v then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at ha
        simp [ha.1.2, ha.2]
      rw [hzero]
      simp only [hv, Ne.symm hv, or_true, true_or, ite_true, add_zero]
      norm_num
    rw [hcount]
    ring
  rw [hsum] at hbound
  refine le_trans ?_ hbound
  have hN : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
  have hpos : (0 : ℝ) < Fintype.card Y := by linarith
  have hreal : 3 / (Fintype.card Y : ℝ) ≤
      (4 * Fintype.card Y - 2) / (Fintype.card Y : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have hENN : (3 : ℝ≥0∞) / Fintype.card Y =
      ENNReal.ofReal (3 / (Fintype.card Y : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [hENN]
  exact ENNReal.ofReal_le_ofReal hreal

end salted


open BinaryTree MerkleTreeHashing MerkleTreeExtractor

/-- **ComBound growth at one call.**  (1) For every multi-extractor, code, oracle
`i`, distinct addresses `x₁ ≠ x₀`, injective extraction-tuple family `tic` and
distinct answers, a one-query witness (coherent call at `x₁` on a difference of
answer states, then a local preparation correlating the extraction tuple with
the answer) has ordinary commutation error exactly the flip average
`(1 / |Y|²) ∑ a, (F (tic a) a + F (tic (a + δ)) a)`, where `F t a` counts the
answers at `x₀` that change the extraction code word from the one-entry database
`{x₁ ↦ a}` and `δ = y₂ - y₁ ≠ 0`; hence every valid `κ` dominates that average
at `t = 1`.  (2) For the pinned salted Merkle extractor of depth at least two at
oracle `0`, domain-separated, every valid `κ` satisfies `κ 1 ≥ 3 / |Y|`: growth
above the zero-call constant `2 / |Y|` of PR #5142, answering its stated open
question on growth with `t` at `t = 1` for depth at least two. -/
theorem result :
    (∀ {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
      {Dm : Fin k → Type}
      (ME : MultiExtractor k Cm Dm (Fin k → Database X Y)) (code : TpDCode k Dm Z)
      (i : Fin k) {x₁ x₀ : X}, x₀ ≠ x₁ →
      ∀ (tic : Y → TpIC k Cm), Function.Injective tic →
      ∀ {y₁ y₂ ν₁ ν₂ : Y}, y₁ ≠ y₂ → ν₁ ≠ ν₂ →
      ∀ (κ : ℕ → ℝ≥0∞), ComBound.{v, w} (compressedVCOracle k X Y) ME code κ →
      ENNReal.ofReal (((∑ a : Y,
        (((Finset.univ.filter fun b : Y ↦
          code.enc ⟨(tic a).1, ME.extract (tic a)
              (Function.update (fun _ ↦ Database.empty) i
                (Function.update (Function.update Database.empty x₁ (some a)) x₀
                  (some b)))⟩ ≠
            code.enc ⟨(tic a).1, ME.extract (tic a)
              (Function.update (fun _ ↦ Database.empty) i
                (Function.update Database.empty x₁ (some a)))⟩).card : ℝ) +
          ((Finset.univ.filter fun b : Y ↦
            code.enc ⟨(tic (a + (y₂ - y₁))).1, ME.extract (tic (a + (y₂ - y₁)))
                (Function.update (fun _ ↦ Database.empty) i
                  (Function.update (Function.update Database.empty x₁ (some a)) x₀
                    (some b)))⟩ ≠
              code.enc ⟨(tic (a + (y₂ - y₁))).1, ME.extract (tic (a + (y₂ - y₁)))
                (Function.update (fun _ ↦ Database.empty) i
                  (Function.update Database.empty x₁ (some a)))⟩).card : ℝ))) /
          (Fintype.card Y : ℝ) ^ 2)) ≤ κ 1) ∧
    (∀ {X Y Msg Salt Z : Type} [DecidableEq X] [LinearOrder Y] [Fintype Y]
      [Fintype Msg] [LinearOrder Msg] [Fintype Salt] [LinearOrder Salt]
      [Fintype Z] [DecidableEq Z] [AddGroup Z] [Fintype X] [AddCommGroup Y]
      (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) {k : ℕ} (d : Fin k → ℕ)
      (code : TpDCode k (DmOf (fun i ↦ 2 ^ d i) Msg fun i ↦ SaltedMerkle.Td Y Salt (d i)) Z)
      {hk : 0 < k}, 2 ≤ d ⟨0, hk⟩ →
      (∀ c p, enc.node () c ≠ enc.leaf () p) → 2 ≤ Fintype.card Y →
      ∀ (κ : ℕ → ℝ≥0∞),
        ComBound.{v, w} (compressedVCOracle k X Y) (SaltedMerkle.multiExtract enc d)
          code κ →
        3 / (Fintype.card Y : ℝ≥0∞) ≤ κ 1) := by
  refine ⟨fun ME code i x₁ x₀ hx tic htic y₁ y₂ ν₁ ν₂ hy hν κ hκ ↦ ?_,
    fun enc k d code hk hd hsep hY κ hκ ↦
      salted_kappa_one_ge enc d code hd hsep hY hκ⟩
  have h := flips_le_of_comBound ME code hκ i hx tic htic hy hν
  refine h.trans_eq' ?_
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  apply congrArg₂ (· + ·) <;> congr 1 <;> congr 1 <;> ext b
  ·
    simp only [flipsAt, Finset.mem_filter, Finset.mem_univ, true_and, gcode, Finset.mem_coe,
      Set.mem_ofPred_eq]
    have hDb : fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b =
        Function.update (fun _ ↦ Database.empty) i
          (Function.update (Function.update Database.empty x₁ (some a)) x₀ (some b)) := by
      funext j
      by_cases hj : j = i <;> simp [fill, hj, Function.update_of_ne]
    have hBase : fill (fun _ ↦ Database.empty) i x₁ a =
        Function.update (fun _ ↦ Database.empty) i
          (Function.update Database.empty x₁ (some a)) := by
      funext j
      by_cases hj : j = i <;> simp [fill, hj, Function.update_of_ne]
    constructor <;> intro h <;> simpa [fill, hDb, hBase] using h
  · simp only [flipsAt, Finset.mem_filter, Finset.mem_univ, true_and, gcode, Finset.mem_coe,
      Set.mem_ofPred_eq]
    have hDb : fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b =
        Function.update (fun _ ↦ Database.empty) i
          (Function.update (Function.update Database.empty x₁ (some a)) x₀ (some b)) := by
      funext j
      by_cases hj : j = i <;> simp [fill, hj, Function.update_of_ne]
    have hBase : fill (fun _ ↦ Database.empty) i x₁ a =
        Function.update (fun _ ↦ Database.empty) i
          (Function.update Database.empty x₁ (some a)) := by
      funext j
      by_cases hj : j = i <;> simp [fill, hj, Function.update_of_ne]
    constructor <;> intro h <;> simpa [fill, hDb, hBase] using h

end Contribution

#print axioms Contribution.result
