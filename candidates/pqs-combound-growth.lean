import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# ComBound growth at one call: kappa 1 >= 3/|Y| for salted Merkle depth >= 1
(DRAFT reserve, not submitted)
-/

open Matrix
open scoped Kronecker

namespace Contribution
open Quantum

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

end Contribution

open Matrix
open scoped Kronecker

namespace Contribution
open Quantum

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

end Contribution

open Matrix
open scoped Kronecker

namespace Contribution
open Quantum

section vc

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
  rw [hvec, sum_norm_sq_sum_single idx hinj c]
  have hc : ∀ j, ‖c j‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    rintro ⟨a, s, r⟩
    have h1 : ‖((if s then (1 : ℂ) else -1) * (if r then 1 else -1))‖ = 1 := by
      cases s <;> cases r <;> simp
    simp only [c, norm_mul, h1, mul_one, norm_cellAmp_sq]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul]
  push_cast
  ring

end vc

end Contribution

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace Contribution
open Quantum OracleSpec

universe v w

section growth

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]

/-- Retained-environment type: the coherent input register itself. -/
abbrev EnvT (k : ℕ) (X Y Cm Z : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] : Type :=
  ((mixedExtSpec k X Y Cm Z).In (Sum.inl ())).carrier × Unit

/-- Input basis of the coherent port for oracle `i` at address `x₁`, answer `t`. -/
abbrev inBas (i : Fin k) (x₁ : X) (t : Y) :
    EnvT k X Y Cm Z :=
  (⟨Sum.inl i, (x₁, t)⟩, ())

/-- Output basis of the P2 register, with the retained input as environment. -/
abbrev outBas (x₀ : X) (ν : Y) (tic : TpIC k Cm)
    (e : EnvT k X Y Cm Z) :
    ((X × Y) × (TpIC k Cm × Z)) × EnvT k X Y Cm Z :=
  (((x₀, ν), (tic, 0)), e)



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
  QuantumComp₂.queryBind (Sum.inl ()) (QReg.of Unit) (Equiv.refl _) (fun _ =>
    (QComp.act (SubInstrument.ofKraus (fun _ : PUnit.{v + 1} => prepK (Z := Z) i x₁ x₀ tic y₁ ν₁ ν₂)
      (prepK_kraus i x₁ x₀ tic htic y₁ ν₁ ν₂ hν))).bind fun _ => QuantumComp₂.pure PUnit.unit)

theorem prog_isTotalQueryBound (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm)
    (htic : Function.Injective tic) (y₁ ν₁ ν₂ : Y) (hν : ν₁ ≠ ν₂) :
    (prog (Z := Z) i x₁ x₀ tic htic y₁ ν₁ ν₂ hν).IsTotalQueryBound 1 := by
  rw [prog]
  refine (QuantumComp.isTotalQueryBound_queryBind_iff (s := mixedExtSpec k X Y Cm Z)
    (A := QReg.of (EnvT k X Y Cm Z)) (Sum.inl ()) (QReg.of Unit) (Equiv.refl _) _ 1).mpr
    ⟨by norm_num, fun r => ?_⟩
  unfold QuantumComp.IsTotalQueryBound QComp.act QuantumComp₂.primBind QuantumComp.primBind
    IPFunctor.IFreeM.IsChargeBound
  constructor
  · rfl
  · intro y
    trivial

variable {Dm : Fin k → Type} (ME : MultiExtractor k Cm Dm (Fin k → Database X Y))
  (code : TpDCode k Dm Z)

/-- Answers at `x₀` that change the code word, from databases `S`. -/
def flipsAt (i : Fin k) (tic : TpIC k Cm) (x₀ : X) (S : Fin k → Database X Y) : Finset Y :=
  Finset.univ.filter fun b : Y ↦ gcode ME code tic (fill S i x₀ b) ≠ gcode ME code tic S

/-- The joint post-state of the one-query witness, as a vector. -/
noncomputable def psi (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm) (y₁ y₂ ν₁ ν₂ : Y) :
    Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ :=
  (cellAmp Y * (1 / 2 : ℂ)) • ∑ a : Y,
    ((Pi.single (bas x₀ ν₁ (tic a) 0 (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
        Pi.single (bas x₀ ν₂ (tic a) 0 (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fun _ ↦ Database.empty) i x₁ a)) 1) -
      (Pi.single (bas x₀ ν₁ (tic (a + (y₂ - y₁))) 0 (inBas (Cm := Cm) (Z := Z) i x₁ y₁)
          (fill (fun _ ↦ Database.empty) i x₁ a)) 1 -
        Pi.single (bas x₀ ν₂ (tic (a + (y₂ - y₁))) 0 (inBas (Cm := Cm) (Z := Z) i x₁ y₁)
          (fill (fun _ ↦ Database.empty) i x₁ a)) 1))

/-- **Squared norm of the defect on the one-query post-state.** -/
theorem sum_norm_defect_psi (i : Fin k) {x₁ x₀ : X} (hx : x₀ ≠ x₁) (tic : Y → TpIC k Cm)
    (htic : Function.Injective tic) {y₁ y₂ ν₁ ν₂ : Y} (hy : y₁ ≠ y₂) (hν : ν₁ ≠ ν₂) :
    ∑ b, ‖(comDefect (compressedVCOracle k X Y) ME code (QReg.of (EnvT k X Y Cm Z)) i *ᵥ
        psi (Z := Z) i x₁ x₀ tic y₁ y₂ ν₁ ν₂) b‖ ^ 2 =
      (∑ a : Y, (((flipsAt ME code i (tic a) x₀ (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ) +
        ((flipsAt ME code i (tic (a + (y₂ - y₁))) x₀
          (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ))) / (Fintype.card Y : ℝ) ^ 2 := by
  classical
  classical
  have hδ : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hS : ∀ a : Y, (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ = none := by
    intro a
    simp [fill, Function.update_of_ne hx]
  let J := Σ a : Y, Σ s : Bool,
    {b // b ∈ flipsAt ME code i (tic (if s then a else a + (y₂ - y₁))) x₀
      (fill (fun _ ↦ Database.empty) i x₁ a)} × Bool × Bool
  let idx : J → Reg X Y Cm Z (EnvT k X Y Cm Z) k := fun j ↦
    bas x₀ ((if j.2.2.2.1 then ν₁ else ν₂) + j.2.2.1.1)
      (tic (if j.2.1 then j.1 else j.1 + (y₂ - y₁)))
      (0 + (if j.2.2.2.2 then
        gcode ME code (tic (if j.2.1 then j.1 else j.1 + (y₂ - y₁)))
          (fill (fill (fun _ ↦ Database.empty) i x₁ j.1) i x₀ j.2.2.1.1)
        else gcode ME code (tic (if j.2.1 then j.1 else j.1 + (y₂ - y₁)))
          (fill (fun _ ↦ Database.empty) i x₁ j.1)))
      (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ j.1) i x₀ j.2.2.1.1)
  let c : J → ℂ := fun j ↦ cellAmp Y * (1 / 2 : ℂ) * cellAmp Y *
    ((if j.2.1 then 1 else -1) * (if j.2.2.2.1 then 1 else -1) *
      (if j.2.2.2.2 then 1 else -1))
  have hinj : Function.Injective idx := by
    rintro ⟨a, s, ⟨b, hb⟩, u, w⟩ ⟨a', s', ⟨b', hb'⟩, u', w'⟩ h
    have hνb : (if u then ν₁ else ν₂) + b = (if u' then ν₁ else ν₂) + b' :=
      congrArg (fun p => p.1.1.1.2) h
    have htic' : tic (if s then a else a + (y₂ - y₁)) =
        tic (if s' then a' else a' + (y₂ - y₁)) :=
      congrArg (fun p => p.1.1.2.1) h
    have hz : 0 + (if w then
          gcode ME code (tic (if s then a else a + (y₂ - y₁)))
            (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)
        else gcode ME code (tic (if s then a else a + (y₂ - y₁)))
          (fill (fun _ ↦ Database.empty) i x₁ a)) =
        0 + (if w' then
          gcode ME code (tic (if s' then a' else a' + (y₂ - y₁)))
            (fill (fill (fun _ ↦ Database.empty) i x₁ a') i x₀ b')
        else gcode ME code (tic (if s' then a' else a' + (y₂ - y₁)))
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
    rw [hbb] at hνb
    have hss : s = s' := by
      have hr := htic htic'
      rw [← haa] at hr
      by_cases hs : s = true <;> by_cases hs' : s' = true
      · rw [hs, hs']
      · exfalso
        simp [hs, hs'] at hr
        exact hδ hr
      · exfalso
        simp [hs, hs'] at hr
        exact hδ (add_left_cancel (a := a) (by simpa using hr))
      · rw [Bool.not_eq_true] at hs hs'
        rw [hs, hs']
    have huu : u = u' := by
      by_cases hu : u = true <;> by_cases hu' : u' = true
      · rw [hu, hu']
      · exfalso
        simp [hu, hu'] at hνb
        exact hν hνb
      · exfalso
        simp [hu, hu'] at hνb
        exact hν hνb.symm
      · rw [Bool.not_eq_true] at hu hu'
        rw [hu, hu']
    have hbne : gcode ME code (tic (if s then a else a + (y₂ - y₁)))
          (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b) ≠
        gcode ME code (tic (if s then a else a + (y₂ - y₁)))
          (fill (fun _ ↦ Database.empty) i x₁ a) :=
      (Finset.mem_filter.mp hb).2
    rw [← haa, ← hbb, ← hss] at hz
    have hww : w = w' := by
      by_cases hw : w = true <;> by_cases hw' : w' = true
      · rw [hw, hw']
      · exfalso
        simp [hw, hw'] at hz
        exact hbne hz
      · exfalso
        simp [hw, hw'] at hz
        exact hbne hz.symm
      · rw [Bool.not_eq_true] at hw hw'
        rw [hw, hw']
    clear h hνb htic' hz hDb hbne
    subst haa
    subst hbb
    subst hss
    subst huu
    subst hww
    rfl
  have hvec : (ePort X Y (EnvT k X Y Cm Z) ME code * oPort Cm Z (EnvT k X Y Cm Z) i -
        oPort Cm Z (EnvT k X Y Cm Z) i * ePort X Y (EnvT k X Y Cm Z) ME code) *ᵥ
        psi (Z := Z) i x₁ x₀ tic y₁ y₂ ν₁ ν₂ =
      ∑ j, c j • (Pi.single (idx j) (1 : ℂ) :
          Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ) := by
    unfold psi
    rw [Matrix.mulVec_smul, Matrix.mulVec_sum, Finset.smul_sum]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_sigma, Fintype.sum_bool]
    have hrestrict : ∀ r : Y,
        (∑ b : Y, (((Pi.single (bas x₀ (ν₁ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b))
              (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) (1 : ℂ) : Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ) -
            (Pi.single (bas x₀ (ν₂ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b))
              (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) (1 : ℂ) : Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ)) -
          ((Pi.single (bas x₀ (ν₁ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a))
              (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) (1 : ℂ) : Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ) -
            (Pi.single (bas x₀ (ν₂ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a))
              (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) (1 : ℂ) : Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ)))) =
        ∑ b ∈ flipsAt ME code i (tic r) x₀ (fill (fun _ ↦ Database.empty) i x₁ a),
          (((Pi.single (bas x₀ (ν₁ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b))
              (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) (1 : ℂ) : Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ) -
            (Pi.single (bas x₀ (ν₂ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b))
              (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) (1 : ℂ) : Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ)) -
          ((Pi.single (bas x₀ (ν₁ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a))
              (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) (1 : ℂ) : Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ) -
            (Pi.single (bas x₀ (ν₂ + b) (tic r)
              (0 + gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a))
              (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b)) (1 : ℂ) : Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ))) := by
      intro r
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro b _ hb
      have hg : gcode ME code (tic r) (fill (fill (fun _ ↦ Database.empty) i x₁ a) i x₀ b) =
          gcode ME code (tic r) (fill (fun _ ↦ Database.empty) i x₁ a) := by
        by_contra hne
        exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hg, sub_self]
    have h1 := defect_mulVec_sub ME code i x₀ ν₁ ν₂ (tic a) 0
      (inBas (Cm := Cm) (Z := Z) i x₁ y₁)
      (fill (fun _ ↦ Database.empty) i x₁ a) (hS a)
    have h2 := defect_mulVec_sub ME code i x₀ ν₁ ν₂ (tic (a + (y₂ - y₁))) 0
      (inBas (Cm := Cm) (Z := Z) i x₁ y₁)
      (fill (fun _ ↦ Database.empty) i x₁ a) (hS a)
    rw [Matrix.mulVec_sub, h1, h2, hrestrict a, hrestrict (a + (y₂ - y₁))]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, c, idx, ite_true, Bool.false_eq_true,
      ite_false, Finset.smul_sum, smul_smul, zero_add]
    conv_lhs => (enter [2]; rw [← Finset.sum_coe_sort]; arg 2; rw [← Finset.sum_coe_sort])
    rw [smul_sub]
    simp only [Finset.smul_sum, smul_smul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (fun u v : Reg X Y Cm Z (EnvT k X Y Cm Z) k → ℂ ↦ u + v) ?_ ?_ <;>
      refine Finset.sum_congr rfl fun x _ ↦ ?_ <;> (module)
  refine (Fintype.sum_equiv (Equiv.refl (Reg X Y Cm Z (EnvT k X Y Cm Z) k))
    (fun b ↦ ‖(comDefect (compressedVCOracle k X Y) ME code (QReg.of (EnvT k X Y Cm Z)) i *ᵥ
      psi (Z := Z) i x₁ x₀ tic y₁ y₂ ν₁ ν₂) b‖ ^ 2)
    (fun b ↦ ‖((ePort X Y (EnvT k X Y Cm Z) ME code * oPort Cm Z (EnvT k X Y Cm Z) i -
      oPort Cm Z (EnvT k X Y Cm Z) i * ePort X Y (EnvT k X Y Cm Z) ME code) *ᵥ
      psi (Z := Z) i x₁ x₀ tic y₁ y₂ ν₁ ν₂) b‖ ^ 2)
    fun b ↦ rfl).trans ?_
  refine (congrArg (fun v ↦ ∑ x, ‖v x‖ ^ 2) hvec).trans ?_
  rw [sum_norm_sq_sum_single idx hinj c]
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
  rw [hcard]
  push_cast
  simp only [Finset.sum_add_distrib]
  field_simp
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  ring


/-- Coherent extraction unitary. -/
noncomputable abbrev cohU (ME : MultiExtractor k Cm Dm (Fin k → Database X Y))
    (code : TpDCode k Dm Z) :=
  ((compressedVCOracle k X Y).withExtract ME code).coherent.U ()

theorem cohU_mulVec_sub (i : Fin k) (x₁ y₁ y₂ : Y) :
    cohU ME code *ᵥ
        ((Pi.single (⟨Sum.inl i, (x₁, y₁)⟩, fun _ ↦ Database.empty) 1) -
          Pi.single (⟨Sum.inl i, (x₁, y₂)⟩, fun _ ↦ Database.empty) 1) =
      cellAmp Y • ∑ a : Y,
        ((Pi.single (⟨Sum.inl i, (x₁, y₁ + a)⟩, fill (fun _ ↦ Database.empty) i x₁ a) 1) -
          Pi.single (⟨Sum.inl i, (x₁, y₂ + a)⟩, fill (fun _ ↦ Database.empty) i x₁ a) 1) := by
  classical
  ext ⟨⟨p, xy⟩, S'⟩
  cases p with
  | inr u =>
    simp [cohU, EmulatedOracle.coherent, Matrix.mulVec_sub, Matrix.mulVec_single_one,
      Matrix.col_apply, reindex_apply, blockDiagonal'_apply]
  | inl i' =>
    by_cases hi : i' = i
    · subst hi
      have h := congrFun (vcU_mulVec_sub i x₁ y₁ y₂ (fun _ ↦ Database.empty) rfl) (xy, S')
      simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply] at h ⊢
      simp only [cohU, EmulatedOracle.coherent, reindex_apply, Matrix.submatrix_apply,
        blockDiagonal'_apply, dif_pos rfl]
      convert h using 2 <;> simp [Pi.single_apply]
    · simp [cohU, EmulatedOracle.coherent, Matrix.mulVec_sub, Matrix.mulVec_single_one,
        Matrix.col_apply, reindex_apply, blockDiagonal'_apply, hi]

/-- The matrix of the coherent call step of the witness, framed by the unit remainder. -/
noncomputable abbrev queryMat (ME : MultiExtractor k Cm Dm (Fin k → Database X Y))
    (code : TpDCode k Dm Z) :
    Matrix (EnvT k X Y Cm Z × (Fin k → Database X Y))
      (EnvT k X Y Cm Z × (Fin k → Database X Y)) ℂ :=
  basisMatrix (QuantumRuntime.queryEquivOut _ (Fin k → Database X Y) Unit) *
    (cohU ME code ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
    basisMatrix (QuantumRuntime.queryEquivIn (Equiv.refl (EnvT k X Y Cm Z))
      (Fin k → Database X Y))

/-- The Kraus operator of the whole witness program. -/
noncomputable abbrev progMat (i : Fin k) (x₁ x₀ : X) (tic : Y → TpIC k Cm)
    (y₁ ν₁ ν₂ : Y) (ME : MultiExtractor k Cm Dm (Fin k → Database X Y))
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
      (Sum.inl ())).branch () = MatrixMap.conj (cohU ME code) := rfl
  have hquery := QuantumRuntime.queryStep_branch_eq_conj
    ((compressedVCOracle k X Y).mixedExtractRuntime ME code) hstep (QReg.of Unit)
    (Equiv.refl (EnvT k X Y Cm Z))
  rw [prog, QuantumRuntime.run₂_queryBind, DSubInstrument.branch_bind_apply_univ,
    Fintype.sum_unique, QuantumRuntime.run₂_act_bind, DSubInstrument.branch_bind_apply_univ,
    Fintype.sum_unique]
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
    simp [Matrix.mulVec, dotProduct, kroneckerMap_apply, lift_apply]
  · simp [Matrix.mulVec, dotProduct, kroneckerMap_apply, lift_apply, hs,
      Finset.sum_eq_zero]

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
  split_ifs <;> simp

theorem queryMat_mulVec (i : Fin k) (x₁ y₁ y₂ : Y) :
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
        (Equiv.refl (EnvT k X Y Cm Z)) (Fin k → Database X Y)) *ᵥ
        (Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y, fun _ ↦ Database.empty) (1 : ℂ) :
          EnvT k X Y Cm Z × (Fin k → Database X Y) → ℂ) =
        Pi.single ((⟨Sum.inl i, (x₁, y)⟩, fun _ ↦ Database.empty), ()) 1 := by
    intro y
    rw [basisMatrix_mulVec_single]
    rfl
  have h2 : ∀ (t : Y) (S : Fin k → Database X Y),
      basisMatrix (QuantumRuntime.queryEquivOut _ (Fin k → Database X Y) Unit) *ᵥ
        (Pi.single ((⟨Sum.inl i, (x₁, t)⟩, S), ()) (1 : ℂ) :
          ((Σ p : Fin k ⊕ Unit, extIn k X Y Cm Z p) × (Fin k → Database X Y)) × Unit → ℂ) =
        Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ t, S) 1 := by
    intro t S
    rw [basisMatrix_mulVec_single]
    rfl
  rw [queryMat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
    h1, h1, ← Matrix.mulVec_sub]
  have h3 : (cohU ME code ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ
        ((Pi.single ((⟨Sum.inl i, (x₁, y₁)⟩, fun _ ↦ Database.empty), ()) (1 : ℂ) :
            ((Σ p : Fin k ⊕ Unit, extIn k X Y Cm Z p) × (Fin k → Database X Y)) × Unit → ℂ) -
          Pi.single ((⟨Sum.inl i, (x₁, y₂)⟩, fun _ ↦ Database.empty), ()) 1) =
      lift (Equiv.refl _) () (cohU ME code *ᵥ
        ((Pi.single (⟨Sum.inl i, (x₁, y₁)⟩, fun _ ↦ Database.empty) (1 : ℂ)) -
          Pi.single (⟨Sum.inl i, (x₁, y₂)⟩, fun _ ↦ Database.empty) 1)) := by
    rw [Matrix.mulVec_sub, kronecker_one_mulVec_single, kronecker_one_mulVec_single,
      ← map_sub]
  rw [h3, cohU_mulVec_sub, map_smul, map_sum, Matrix.mulVec_smul, Matrix.mulVec_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sub, lift_single, lift_single, Matrix.mulVec_sub, h2, h2]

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
            ((ComOut k X Y Cm Z (QReg.of (EnvT k X Y Cm Z))).carrier ×
              (compressedVCOracle k X Y).S.carrier) → ℂ) -
          Pi.single (bas x₀ ν₂ (tic (t - y₁)) 0 (inBas i x₁ y₁) S) 1) := by
    intro t S
    rw [kronecker_one_mulVec_single, prepK_mulVec_single, map_smul, map_sub,
      lift_single, lift_single]
    rfl
  rw [progMat, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, queryMat_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_sum, Finset.smul_sum, psi]
  rw [smul_smul, smul_smul]
  congr 1
  · rw [mul_comm (cellAmp Y), ← mul_assoc, hhalf]
    ring
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mulVec_sub, hterm, hterm]
  have ht1 : y₁ + a - y₁ = a := by abel
  have ht2 : y₂ + a - y₁ = a + (y₂ - y₁) := by abel
  rw [ht1, ht2, smul_sub, smul_sub]
  module

/-- **Exact commutation error of the one-query witness.** -/
theorem comError_prog_eq (i : Fin k) {x₁ x₀ : X} (hx : x₀ ≠ x₁)
    (tic : Y → TpIC k Cm) (htic : Function.Injective tic)
    {y₁ y₂ ν₁ ν₂ : Y} (hy : y₁ ≠ y₂) (hν : ν₁ ≠ ν₂) :
    ∃ ρ : SubState (QReg.of (EnvT k X Y Cm Z)),
      comError (compressedVCOracle k X Y) ME code i
          (prog (Z := Z) i x₁ x₀ tic htic y₁ ν₁ ν₂ hν) ρ =
        ENNReal.ofReal ((∑ a : Y,
          ((flipsAt ME code i (tic a) x₀ (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ) +
            ((flipsAt ME code i (tic (a + (y₂ - y₁))) x₀
              (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ)) /
            (Fintype.card Y : ℝ) ^ 2) := by
  classical
  set a₀ : EnvT k X Y Cm Z → ℂ := (Real.sqrt 2 : ℂ)⁻¹ •
    ((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (1 : ℂ)) -
      Pi.single (inBas i x₁ y₂) 1) with ha₀
  have hne : inBas (Cm := Cm) (Z := Z) i x₁ y₁ ≠ inBas i x₁ y₂ :=
    fun h ↦ hy (inBas_injective (Y := Y) (Cm := Cm) (Z := Z) i x₁ h)
  have hnorm : ∑ p, ‖a₀ p‖ ^ 2 = 1 := by
    have hsum : ∑ p, ‖((Pi.single (inBas (Cm := Cm) (Z := Z) i x₁ y₁) (1 : ℂ) :
        EnvT k X Y Cm Z → ℂ) - Pi.single (inBas i x₁ y₂) 1) p‖ ^ 2 = 2 := by
      rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ (inBas i x₁ y₁)),
        Finset.sum_eq_add_sum_diff_singleton
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp [hne]⟩)]
      simp [Pi.single_apply, hne, Ne.symm hne]
    rw [ha₀]
    simp only [Pi.smul_apply, norm_smul]
    rw [← Finset.mul_sum, hsum]
    have h1 : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h1]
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
    ext ⟨p, S⟩ ⟨p', S'⟩
    by_cases hS : S = fun _ ↦ Database.empty <;> by_cases hS' : S' = fun _ ↦ Database.empty <;>
      simp [ha₀, kroneckerMap_apply, vecMulVec_apply, Pi.single_apply, hS, hS',
        SubState.basis, Matrix.single_apply]
  rw [comError_of_pure (compressedVCOracle k X Y) ME code PUnit.unit
    (progMat i x₁ x₀ tic y₁ ν₁ ν₂ ME code)
    (prog_branch ME code i x₁ x₀ tic htic y₁ ν₁ ν₂ hν)
    (fun a ha ↦ prog_branch_of_ne ME code i x₁ x₀ tic htic y₁ ν₁ ν₂ hν ha) _ hv,
    ← Matrix.mulVec_mulVec, progMat_mulVec ME code i tic]
  exact congrArg ENNReal.ofReal
    (sum_norm_defect_psi ME code i hx tic htic hy hν)

/-- Every valid `κ` dominates the one-query flip average. -/
theorem flips_le_of_comBound {κ : ℕ → ℝ≥0∞}
    (hκ : ComBound.{v, w} (compressedVCOracle k X Y) ME code κ)
    (i : Fin k) {x₁ x₀ : X} (hx : x₀ ≠ x₁)
    (tic : Y → TpIC k Cm) (htic : Function.Injective tic)
    {y₁ y₂ ν₁ ν₂ : Y} (hy : y₁ ≠ y₂) (hν : ν₁ ≠ ν₂) :
    ENNReal.ofReal ((∑ a : Y,
      ((flipsAt ME code i (tic a) x₀ (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ) +
        ((flipsAt ME code i (tic (a + (y₂ - y₁))) x₀
          (fill (fun _ ↦ Database.empty) i x₁ a)).card : ℝ)) /
        (Fintype.card Y : ℝ) ^ 2) ≤ κ 1 := by
  obtain ⟨ρ, hρ⟩ := comError_prog_eq ME code i hx tic htic hy hν
  rw [← hρ]
  exact hκ.1 i 1 _ ρ (prog_isTotalQueryBound i x₁ x₀ tic htic y₁ ν₁ ν₂ hν)


end growth

end Contribution
