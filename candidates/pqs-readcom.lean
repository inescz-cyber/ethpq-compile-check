import VCVio.Quantum.VC.Proof.Commutativity
import VCVio.Quantum.Oracle.Compressed.Action
import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# The checked-read half of P2 at zero calls: exact defect, read-only converse

Pinned VCVio (commit de1c84d6): `Quantum.ComBound` is the conjunction of the
ordinary commutation clause (`comError`) and the checked-read clause
(`readComError`, summed over the optional answers of a classical read whose
address may depend on the retained outcome).  PR #5142 bounded every valid
`κ` below by twice the zero-call instability, using only the ordinary clause,
and stated verbatim that only the ordinary commutation error is bounded
below, not its checked-read form.

This file closes that stated gap.  The witness program makes no call: it
holds a fixed extraction tuple and the empty databases, and the read address
is fixed.  The summed checked-read defect of that witness is computed
exactly: `2 * (1 - 1 / |Y|) * p`, where `p` is the proportion of answers at
the read address that change the extraction code word.  The factor
`(1 - 1 / |Y|)` is the checked-read correction to the ordinary clause's
`2 * p`: the missing-answer branch contributes nothing, and each present
answer is weighted by the compression projector.  Consequently the
checked-read clause alone, without the ordinary clause, already forces
`κ t ≥ 2 * (1 - 1 / |Y|)` times the zero-call instability, and for the
pinned salted Merkle extractor `κ t ≥ 2 * (1 - 1 / |Y|) / |Y|` at every `t`.
-/

namespace Contribution

open Matrix Quantum OracleSpec
open scoped Kronecker ENNReal ComplexOrder

universe v w

/-- The squared norm of a combination of distinct basis vectors is the sum of
the squared coefficients. -/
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

/-- A pure state next to a basis state is the pure state of the lifted vector. -/
theorem vecMulVec_kronecker_single {A B : Type} [DecidableEq B] (a : A → ℂ) (b : B) :
    kroneckerMap (fun x1 x2 ↦ x1 * x2) (vecMulVec a (star a)) (Matrix.single b b (1 : ℂ)) =
      vecMulVec (lift (Equiv.refl (A × B)) b a) (star (lift (Equiv.refl (A × B)) b a)) := by
  ext ⟨p, s⟩ ⟨p', s'⟩
  simp only [kroneckerMap_apply, vecMulVec_apply, Matrix.single_apply, lift_apply,
    Equiv.refl_apply, Pi.star_apply]
  by_cases h1 : s = b <;> by_cases h2 : s' = b
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1]

end lift

section vc

variable {k : ℕ} {X Y Cm Z N : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  [Fintype N] [DecidableEq N] {Dm : Fin k → Type}
  (ME : MultiExtractor k Cm Dm (Fin k → Database X Y)) (code : TpDCode k Dm Z)

/-- The families of databases with the cell `x₀` of database `i` filled with `a`. -/
def fill (S : Fin k → Database X Y) (i : Fin k) (x₀ : X) (a : Y) : Fin k → Database X Y :=
  Function.update S i (Function.update (S i) x₀ (some a))

theorem fill_injective (S : Fin k → Database X Y) (i : Fin k) (x₀ : X) :
    Function.Injective (fill S i x₀) := by
  intro a a' h
  have h1 := congrFun (congrFun h i) x₀
  simpa [fill] using h1

/-- The code word of the extraction of `tic` from the databases `S`. -/
def gcode (tic : TpIC k Cm) (S : Fin k → Database X Y) : Z :=
  code.enc ⟨tic.1, ME.extract tic S⟩

/-- The answers at `x₀` that change the code word of the extraction from the
empty databases. -/
def flips (i : Fin k) (tic : TpIC k Cm) (x₀ : X) : Finset Y :=
  Finset.univ.filter fun a : Y ↦
    gcode ME code tic (fill (fun _ ↦ Database.empty) i x₀ a) ≠
      gcode ME code tic fun _ ↦ Database.empty

variable (X Y Cm Z N) in
/-- The output register of a checked-read comparison and the private register
of the `k` compressed oracles, as a plain type. -/
abbrev RegR (k : ℕ) : Type :=
  ((TpIC k Cm × Z) × N) × (Fin k → Database X Y)

instance instDecidableEqRegR : DecidableEq (RegR X Y Cm Z N k) :=
  instDecidableEqProd

/-- A basis state of the read register. -/
abbrev basR (tic : TpIC k Cm) (z : Z) (e : N) (S : Fin k → Database X Y) :
    RegR X Y Cm Z N k :=
  (((tic, z), e), S)

variable (Cm Z N) in
/-- The extraction unitary placed on the read register. -/
noncomputable abbrev uPort : Matrix (RegR X Y Cm Z N k) (RegR X Y Cm Z N k) ℂ :=
  onFactor (slotFst (TpIC k Cm × Z) N (Fin k → Database X Y)) (extractUnitary ME code)

variable (Cm Z N) in
/-- The checked-read projector placed on the read register. -/
noncomputable abbrev jPort (i : Fin k) (x₀ : X) (a : Option Y) :
    Matrix (RegR X Y Cm Z N k) (RegR X Y Cm Z N k) ℂ :=
  (1 : Matrix ((TpIC k Cm × Z) × N) ((TpIC k Cm × Z) × N) ℂ) ⊗ₖ
    compressedReadProjector k X Y (i, x₀) a

/-- The extraction port shifts the extraction register by the code word. -/
theorem uPort_mulVec_single (tic : TpIC k Cm) (z : Z) (e : N)
    (S : Fin k → Database X Y) :
    uPort Cm Z N ME code *ᵥ
        (Pi.single (basR tic z e S) 1 : RegR X Y Cm Z N k → ℂ) =
      Pi.single (basR tic (z + gcode ME code tic S) e S) 1 := by
  change onFactor _ (basisMatrix (extractPerm ME code)) *ᵥ _ = _
  rw [onFactor_basisMatrix, basisMatrix_mulVec_single]
  rfl

/-- **Entry of the checked-read projector against the empty databases.**  Only
the read cell may be populated, with amplitude the one-cell compression. -/
theorem compressedReadProjector_apply_empty (i : Fin k) (x₀ : X) (a : Option Y)
    (S : Fin k → Database X Y) :
    compressedReadProjector k X Y (i, x₀) a S (fun _ ↦ Database.empty) =
      if (∀ j, j ≠ i → S j = Database.empty) ∧
          (∀ x, x ≠ x₀ → S i x = none) then
        cellCompress Y (S i x₀) a * cellCompress Y a none
      else 0 := by
  have hstep : compressedReadProjector k X Y (i, x₀) a S (fun _ ↦ Database.empty) =
      ∏ j, ∑ z, (if j = i then (if z x₀ = a then (1 : ℂ) else 0) else 1) *
        (compressAll X Y (S j) z * compressAll X Y z Database.empty) := by
    rw [compressedReadProjector, Matrix.mul_apply]
    simp only [mul_diagonal]
    simpa only [compressDatabases, mul_left_comm, mul_assoc] using
      sum_mul_piKron_mul_piKron (fun _ : Fin k ↦ compressAll X Y)
        (fun _ : Fin k ↦ compressAll X Y) i (fun z ↦ if z x₀ = a then 1 else 0) S
        (fun _ ↦ Database.empty)
  have hcell : ∀ d : Database X Y,
      (∑ z, (if z x₀ = a then (1 : ℂ) else 0) *
        (compressAll X Y d z * compressAll X Y z Database.empty)) =
        if (∀ x, x ≠ x₀ → d x = none) then
          cellCompress Y (d x₀) a * cellCompress Y a none else 0 := by
    intro d
    have he : (∑ z, (if z x₀ = a then (1 : ℂ) else 0) *
          (compressAll X Y d z * compressAll X Y z Database.empty)) =
        ∏ x, ∑ u, (if x = x₀ then (if u = a then (1 : ℂ) else 0) else 1) *
          (cellCompress Y (d x) u * cellCompress Y u none) := by
      simpa only [compressAll, Database.empty, mul_left_comm, mul_assoc] using
        sum_mul_piKron_mul_piKron (fun _ : X ↦ cellCompress Y)
          (fun _ : X ↦ cellCompress Y) x₀ (fun u ↦ if u = a then 1 else 0) d
          Database.empty
    rw [he, Fintype.prod_eq_mul_prod_subtype_ne _ x₀]
    simp only [ite_true]
    have hmain : (∑ u, (if u = a then (1 : ℂ) else 0) *
        (cellCompress Y (d x₀) u * cellCompress Y u none)) =
        cellCompress Y (d x₀) a * cellCompress Y a none := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro u _ hu
        simp [hu]
      · simp
    rw [hmain]
    have hrest : (∏ x : {x // x ≠ x₀}, ∑ u,
        (if x.1 = x₀ then (if u = a then (1 : ℂ) else 0) else 1) *
          (cellCompress Y (d x.1) u * cellCompress Y u none)) =
        if (∀ x, x ≠ x₀ → d x = none) then 1 else 0 := by
      have hs (x : {x // x ≠ x₀}) : (∑ u,
          (if x.1 = x₀ then (if u = a then (1 : ℂ) else 0) else 1) *
            (cellCompress Y (d x.1) u * cellCompress Y u none)) =
          if d x.1 = none then 1 else 0 := by
        simp only [x.2, ite_false, one_mul, ← Matrix.mul_apply,
          cellCompress_mul_self, Matrix.one_apply]
      simp_rw [hs]
      rw [Fintype.prod_boole]
      simp [funext_iff]
    rw [hrest]
    split_ifs <;> simp
  rw [hstep, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [ite_true, hcell]
  have hrest : (∏ j : {j // j ≠ i}, ∑ z,
      (if j.1 = i then (if z x₀ = a then (1 : ℂ) else 0) else 1) *
        (compressAll X Y (S j.1) z * compressAll X Y z Database.empty)) =
      if (∀ j, j ≠ i → S j = Database.empty) then 1 else 0 := by
    have hs (j : {j // j ≠ i}) : (∑ z,
        (if j.1 = i then (if z x₀ = a then (1 : ℂ) else 0) else 1) *
          (compressAll X Y (S j.1) z * compressAll X Y z Database.empty)) =
        if S j.1 = Database.empty then 1 else 0 := by
      simp only [j.2, ite_false, one_mul, ← Matrix.mul_apply,
        compressAll_mul_self, Matrix.one_apply]
    simp_rw [hs]
    rw [Fintype.prod_boole]
    simp
  rw [hrest]
  split_ifs with h1 h2 h2 <;> simp_all

/-- Entry of a placed projector on a basis vector with empty databases. -/
theorem jPort_mulVec_single_apply (i : Fin k) (x₀ : X) (a : Option Y)
    (tic : TpIC k Cm) (z : Z) (e : N) (tic' : TpIC k Cm) (z' : Z) (e' : N)
    (S : Fin k → Database X Y) :
    (jPort Cm Z N i x₀ a *ᵥ
        (Pi.single (basR tic z e fun _ ↦ Database.empty) 1 :
          RegR X Y Cm Z N k → ℂ)) (basR tic' z' e' S) =
      (if (tic', z', e') = (tic, z, e) then
        compressedReadProjector k X Y (i, x₀) a S (fun _ ↦ Database.empty) else 0) := by
  simp only [Matrix.mulVec, dotProduct, jPort, kroneckerMap_apply, Matrix.one_apply,
    Pi.single_apply]
  rw [Finset.sum_eq_single (basR tic z e fun _ ↦ Database.empty)]
  · simp only [basR, Prod.mk.injEq, ite_true, mul_one]
    by_cases h : (tic', z', e') = (tic, z, e)
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h
      simp
    · have hne : ¬ ((tic' = tic ∧ z' = z) ∧ e' = e) :=
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ h (by simp [h1, h2, h3])
      rw [ite_eq_right hne, zero_mul,
        ite_eq_right (fun h' ↦ hne ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩)]
  · intro b _ hb
    simp [hb]
  · simp

/-- The missing-answer projector annihilates the empty databases. -/
theorem jPort_none_mulVec_single (i : Fin k) (x₀ : X) (tic : TpIC k Cm) (z : Z) (e : N) :
    jPort Cm Z N i x₀ none *ᵥ
        (Pi.single (basR tic z e fun _ ↦ Database.empty) 1 : RegR X Y Cm Z N k → ℂ) = 0 := by
  funext ⟨⟨⟨tic', z'⟩, e'⟩, S⟩
  rw [jPort_mulVec_single_apply]
  split_ifs
  · rw [compressedReadProjector_apply_empty]
    split_ifs <;> simp
  · rfl

/-- **The present-answer projector on the empty databases**: a uniform part
plus one filled cell for every answer, weighted by the compression. -/
theorem jPort_some_mulVec_single (i : Fin k) (x₀ : X) (y : Y) (tic : TpIC k Cm)
    (z : Z) (e : N) :
    jPort Cm Z N i x₀ (some y) *ᵥ
        (Pi.single (basR tic z e fun _ ↦ Database.empty) 1 : RegR X Y Cm Z N k → ℂ) =
      cellAmp Y • ((cellAmp Y •
          (Pi.single (basR tic z e fun _ ↦ Database.empty) 1 :
            RegR X Y Cm Z N k → ℂ)) +
        ∑ y' : Y, (((if y' = y then (1 : ℂ) else 0) - (Fintype.card Y : ℂ)⁻¹) •
          (Pi.single (basR tic z e (fill (fun _ ↦ Database.empty) i x₀ y')) 1 :
            RegR X Y Cm Z N k → ℂ))) := by
  have hsum : ∀ S : Fin k → Database X Y,
      (∑ y' : Y, ((if y' = y then (1 : ℂ) else 0) - (Fintype.card Y : ℂ)⁻¹) *
        (if S = fill (fun _ ↦ Database.empty) i x₀ y' then (1 : ℂ) else 0)) =
      if (∀ j, j ≠ i → S j = Database.empty) ∧
          (∀ x, x ≠ x₀ → S i x = none) ∧ S i x₀ ≠ none then
        cellCompress Y (S i x₀) (some y) else 0 := by
    intro S
    by_cases hS : (∀ j, j ≠ i → S j = Database.empty) ∧
        (∀ x, x ≠ x₀ → S i x = none) ∧ S i x₀ ≠ none
    · obtain ⟨y'', hy''⟩ := Option.ne_none_iff_exists'.mp hS.2.2
      have hSeq : S = fill (fun _ ↦ Database.empty) i x₀ y'' := by
        funext j
        by_cases hj : j = i
        · subst hj
          funext x
          by_cases hx : x = x₀
          · subst hx
            simp [fill, hy'']
          · simp [fill, Function.update_of_ne hx, hS.2.1 x hx, Database.empty]
        · simp [fill, Function.update_of_ne hj, hS.1 j hj]
      rw [Finset.sum_eq_single y'', ite_eq_left hS]
      · have hcell : fill (fun _ ↦ Database.empty) i x₀ y'' i x₀ = some y'' := by
          simp [fill]
        rw [ite_eq_left hSeq, hSeq, hcell, cellCompress_some_some]
        simp
      · intro y' _ hy'
        have hne : S ≠ fill (fun _ ↦ Database.empty) i x₀ y' := by
          rw [hSeq]
          exact fun h ↦ hy' (fill_injective _ i x₀ h).symm
        simp [hne]
      · simp
    · simp only [hS, ite_false]
      refine Finset.sum_eq_zero fun y' _ ↦ ?_
      by_cases hSeq : S = fill (fun _ ↦ Database.empty) i x₀ y'
      · exfalso
        apply hS
        subst hSeq
        refine ⟨fun j hj ↦ by simp [fill, Function.update_of_ne hj], fun x hx ↦ ?_, ?_⟩
        · simp [fill, Function.update_of_ne hx, Database.empty]
        · have hcell : fill (fun _ ↦ Database.empty) i x₀ y' i x₀ = some y' := by
            simp [fill]
          rw [hcell]
          exact Option.some_ne_none y'
      · simp [hSeq]
  funext ⟨⟨⟨tic', z'⟩, e'⟩, S⟩
  rw [jPort_mulVec_single_apply]
  by_cases hout : (tic', z', e') = (tic, z, e)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hout
    rw [ite_eq_left rfl, compressedReadProjector_apply_empty]
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply,
      basR, Prod.mk.injEq, and_self, true_and]
    by_cases hcond : (∀ j, j ≠ i → S j = Database.empty) ∧
        (∀ x, x ≠ x₀ → S i x = none)
    · rw [ite_eq_left hcond]
      by_cases hcell : S i x₀ = none
      · have hSeq : S = fun _ ↦ Database.empty := by
          funext j
          by_cases hj : j = i
          · subst hj
            funext x
            by_cases hx : x = x₀
            · subst hx
              simp [hcell, Database.empty]
            · simp [hcond.2 x hx, Database.empty]
          · exact hcond.1 j hj
        subst hSeq
        rw [hsum]
        simp only [Database.empty, ne_eq, not_true_eq_false, and_false, ite_false,
          cellCompress_none_some, cellCompress_some_none, true_and, ite_true, mul_one,
          add_zero]
      · have hSne : S ≠ fun _ ↦ Database.empty := by
          intro h
          apply hcell
          rw [h]
          rfl
        rw [hsum, ite_eq_left (show (∀ j, j ≠ i → S j = Database.empty) ∧
            (∀ x, x ≠ x₀ → S i x = none) ∧ S i x₀ ≠ none from
          ⟨hcond.1, hcond.2, hcell⟩)]
        simp only [hSne, ite_false, mul_zero, zero_add, cellCompress_some_none]
        exact mul_comm _ _
    · have hSne : S ≠ fun _ ↦ Database.empty := by
        intro h
        apply hcond
        subst h
        exact ⟨fun j _ ↦ rfl, fun x _ ↦ rfl⟩
      rw [ite_eq_right hcond, hsum,
        ite_eq_right (show ¬ ((∀ j, j ≠ i → S j = Database.empty) ∧
            (∀ x, x ≠ x₀ → S i x = none) ∧ S i x₀ ≠ none) from
          fun h ↦ hcond ⟨h.1, h.2.1⟩)]
      simp only [hSne, ite_false, mul_zero, add_zero, mul_zero]
  · simp only [hout, ite_false]
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply,
      basR, Prod.mk.injEq]
    have hout' : ¬ ((tic' = tic ∧ z' = z) ∧ e' = e) :=
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ hout (Prod.ext h1 (Prod.ext h2 h3))
    simp only [hout', false_and, ite_false, mul_zero, Finset.sum_const_zero, add_zero,
      mul_zero]

/-- **The checked-read defect on the zero-call witness, present answer.** -/
theorem defect_some_mulVec_single (i : Fin k) (x₀ : X) (y : Y) (tic : TpIC k Cm)
    (e : N) :
    (jPort Cm Z N i x₀ (some y) * uPort Cm Z N ME code -
        uPort Cm Z N ME code * jPort Cm Z N i x₀ (some y)) *ᵥ
        (Pi.single (basR tic 0 e fun _ ↦ Database.empty) 1 : RegR X Y Cm Z N k → ℂ) =
      cellAmp Y • ∑ y' : Y,
        (((if y' = y then (1 : ℂ) else 0) - (Fintype.card Y : ℂ)⁻¹) •
          ((Pi.single (basR tic (gcode ME code tic fun _ ↦ Database.empty) e
              (fill (fun _ ↦ Database.empty) i x₀ y')) 1 :
              RegR X Y Cm Z N k → ℂ) -
            Pi.single (basR tic
              (gcode ME code tic (fill (fun _ ↦ Database.empty) i x₀ y')) e
              (fill (fun _ ↦ Database.empty) i x₀ y')) 1)) := by
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    uPort_mulVec_single, jPort_some_mulVec_single, jPort_some_mulVec_single,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [zero_add, uPort_mulVec_single, Matrix.mulVec_smul]
  rw [← smul_sub]
  congr 1
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [smul_sub]

/-- The missing-answer defect vanishes on the zero-call witness. -/
theorem defect_none_mulVec_single (i : Fin k) (x₀ : X) (tic : TpIC k Cm) (e : N) :
    (jPort Cm Z N i x₀ none * uPort Cm Z N ME code -
        uPort Cm Z N ME code * jPort Cm Z N i x₀ none) *ᵥ
        (Pi.single (basR tic 0 e fun _ ↦ Database.empty) 1 : RegR X Y Cm Z N k → ℂ) = 0 := by
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    uPort_mulVec_single, jPort_none_mulVec_single, jPort_none_mulVec_single,
    Matrix.mulVec_zero, sub_zero]

theorem norm_cellAmp_sq : ‖cellAmp Y‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
  rw [cellAmp, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Squared norm of the defect for one present answer. -/
theorem sum_norm_defect_some (i : Fin k) (x₀ : X) (y : Y) (tic : TpIC k Cm) (e : N)
    (hY : 0 < Fintype.card Y) :
    ∑ b, ‖((jPort Cm Z N i x₀ (some y) * uPort Cm Z N ME code -
        uPort Cm Z N ME code * jPort Cm Z N i x₀ (some y)) *ᵥ
        (Pi.single (basR tic 0 e fun _ ↦ Database.empty) 1 :
          RegR X Y Cm Z N k → ℂ)) b‖ ^ 2 =
      2 * (Fintype.card Y : ℝ)⁻¹ *
        ∑ y' ∈ flips ME code i tic x₀,
          ((if y' = y then (1 : ℝ) else 0) - (Fintype.card Y : ℝ)⁻¹) ^ 2 := by
  classical
  rw [defect_some_mulVec_single]
  set F := flips ME code i tic x₀ with hF
  have hvec : cellAmp Y • ∑ y' : Y,
        (((if y' = y then (1 : ℂ) else 0) - (Fintype.card Y : ℂ)⁻¹) •
          ((Pi.single (basR tic (gcode ME code tic fun _ ↦ Database.empty) e
              (fill (fun _ ↦ Database.empty) i x₀ y')) 1 :
              RegR X Y Cm Z N k → ℂ) -
            Pi.single (basR tic
              (gcode ME code tic (fill (fun _ ↦ Database.empty) i x₀ y')) e
              (fill (fun _ ↦ Database.empty) i x₀ y')) 1)) =
      ∑ j : {y' // y' ∈ F} × Bool,
        (cellAmp Y * (((if j.1.1 = y then (1 : ℂ) else 0) - (Fintype.card Y : ℂ)⁻¹) *
          (if j.2 then 1 else -1))) •
          (Pi.single (basR tic
            (if j.2 then gcode ME code tic fun _ ↦ Database.empty
             else gcode ME code tic (fill (fun _ ↦ Database.empty) i x₀ j.1.1)) e
            (fill (fun _ ↦ Database.empty) i x₀ j.1.1)) (1 : ℂ) :
            RegR X Y Cm Z N k → ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ F) (fun y' _ hy' ↦ by
      have h : gcode ME code tic (fill (fun _ ↦ Database.empty) i x₀ y') =
          gcode ME code tic fun _ ↦ Database.empty := by
        by_contra hne
        exact hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h, sub_self, smul_zero]), ← Finset.sum_coe_sort F, Finset.smul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    simp only [mul_one, mul_neg, neg_smul]
    rw [smul_smul, smul_sub, sub_eq_add_neg, add_comm]
  rw [hvec, sum_norm_sq_sum_single]
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [← Finset.sum_coe_sort F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    have hcoeff : ‖cellAmp Y * (((if y' = y then (1 : ℂ) else 0) -
        (Fintype.card Y : ℂ)⁻¹) * 1)‖ ^ 2 =
        (Fintype.card Y : ℝ)⁻¹ *
          ((if y' = y then (1 : ℝ) else 0) - (Fintype.card Y : ℝ)⁻¹) ^ 2 := by
      rw [mul_one, norm_mul, mul_pow, norm_cellAmp_sq]
      congr 1
      by_cases hy : (↑y' : Y) = y
      · simp only [hy, ite_true]
        rw [show (1 - (Fintype.card Y : ℂ)⁻¹) =
            ((1 - (Fintype.card Y : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp only [hy, ite_false, zero_sub, norm_neg, norm_inv, Complex.norm_natCast,
          inv_pow]
        ring
    have hcoeff' : ‖cellAmp Y * (((if y' = y then (1 : ℂ) else 0) -
        (Fintype.card Y : ℂ)⁻¹) * -1)‖ ^ 2 =
        (Fintype.card Y : ℝ)⁻¹ *
          ((if y' = y then (1 : ℝ) else 0) - (Fintype.card Y : ℝ)⁻¹) ^ 2 := by
      rw [show cellAmp Y * (((if y' = y then (1 : ℂ) else 0) -
          (Fintype.card Y : ℂ)⁻¹) * -1) =
          -(cellAmp Y * (((if y' = y then (1 : ℂ) else 0) -
            (Fintype.card Y : ℂ)⁻¹) * 1)) by ring, norm_neg]
      exact hcoeff
    rw [hcoeff, hcoeff']
    ring
  · rintro ⟨⟨a, ha⟩, s⟩ ⟨⟨a', ha'⟩, s'⟩ h
    simp only [basR, Prod.mk.injEq] at h
    obtain ⟨⟨⟨-, h1⟩, -⟩, h3⟩ := h
    have haa : a = a' := fill_injective _ i x₀ h3
    subst haa
    have hne : gcode ME code tic (fill (fun _ ↦ Database.empty) i x₀ a) ≠
        gcode ME code tic fun _ ↦ Database.empty := (Finset.mem_filter.mp ha).2
    have hs : s = s' := by
      cases s <;> cases s' <;> simp_all
    rw [hs]

/-- **Exact summed checked-read defect of the zero-call witness**:
`2 * (1 - 1 / |Y|)` times the proportion of answers changing the code word. -/
theorem sum_norm_readDefect (i : Fin k) (x₀ : X) (tic : TpIC k Cm) (e : N)
    (hY : 0 < Fintype.card Y) :
    ∑ a : Option Y, ∑ b, ‖((jPort Cm Z N i x₀ a * uPort Cm Z N ME code -
        uPort Cm Z N ME code * jPort Cm Z N i x₀ a) *ᵥ
        (Pi.single (basR tic 0 e fun _ ↦ Database.empty) 1 :
          RegR X Y Cm Z N k → ℂ)) b‖ ^ 2 =
      2 * (1 - (Fintype.card Y : ℝ)⁻¹) *
        ((flips ME code i tic x₀).card : ℝ) / Fintype.card Y := by
  classical
  rw [Fintype.sum_option]
  simp only [defect_none_mulVec_single, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add]
  simp_rw [sum_norm_defect_some ME code i x₀ _ tic e hY]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hN : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have hinner : ∀ y' : Y, ∑ y : Y,
      ((if y' = y then (1 : ℝ) else 0) - (Fintype.card Y : ℝ)⁻¹) ^ 2 =
      1 - (Fintype.card Y : ℝ)⁻¹ := by
    intro y'
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y')]
    have hrest : ∑ y ∈ Finset.univ.erase y',
        ((if y' = y then (1 : ℝ) else 0) - (Fintype.card Y : ℝ)⁻¹) ^ 2 =
        ((Fintype.card Y : ℝ) - 1) * ((Fintype.card Y : ℝ)⁻¹) ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ : Y ↦ ((Fintype.card Y : ℝ)⁻¹) ^ 2)
        (fun y hy ↦ by
          have hne : y' ≠ y := by
            intro h
            subst h
            simp at hy
          simp [hne]), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y'),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hY, Nat.cast_one]
    rw [hrest]
    simp only [ite_true]
    field_simp
    ring
  simp_rw [hinner]
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

end vc

section readBound

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  {Dm : Fin k → Type}
  (ME : MultiExtractor k Cm Dm (Fin k → Database X Y)) (code : TpDCode k Dm Z)

/-- Decidable equality on the joint read register. -/
noncomputable instance instDecidableEqJointR (Env : QReg) :
    DecidableEq ((ReadComOut k Cm Z Env).carrier × (compressedVCOracle k X Y).S.carrier) :=
  instDecidableEqProd

/-- The pinned checked-read defect, in plain types. -/
theorem readComDefect_eq (Env : QReg) (i : Fin k) (x₀ : X) (a : Option Y) :
    readComDefect (compressedVCOracle k X Y) ME code Env (i, x₀) a =
      jPort Cm Z Env i x₀ a * uPort Cm Z Env ME code -
        uPort Cm Z Env ME code * jPort Cm Z Env i x₀ a :=
  rfl

/-- **The checked-read error of the zero-call witness**, exactly. -/
theorem readError_witness_eq (i : Fin k) (x₀ : X) (tic : TpIC k Cm)
    (hY : 0 < Fintype.card Y) :
    ∃ ρ : SubState (ReadComOut k Cm Z (QReg.of Unit)),
      readComError (compressedVCOracle k X Y) ME code
          (QuantumComp₂.pure PUnit.unit : QuantumComp₂ LocalSig.instruments.{v}
            (mixedExtSpec k X Y Cm Z) (ReadComOut k Cm Z (QReg.of Unit))
            (ReadComOut k Cm Z (QReg.of Unit)) PUnit.{w + 1}) ρ (fun _ ↦ (i, x₀)) =
        ENNReal.ofReal (2 * (1 - (Fintype.card Y : ℝ)⁻¹) *
          ((flips ME code i tic x₀).card : ℝ) / Fintype.card Y) := by
  classical
  set a : ReadComOut k Cm Z (QReg.of Unit) → ℂ :=
    Pi.single ((tic, 0), ()) 1 with ha
  have hnorm : ∑ p, ‖a p‖ ^ 2 ≤ 1 := by
    have h1 : ∑ p, ‖a p‖ ^ 2 = 1 := by
      simp only [ha, Pi.single_apply, apply_ite (‖·‖ ^ 2), norm_one, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    rw [h1]
  have htr : (vecMulVec a (star a)).trace.re ≤ 1 := by
    have h : (vecMulVec a (star a)).trace.re = ∑ p, ‖a p‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, Complex.re_sum,
        RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h]
    exact hnorm
  refine ⟨⟨vecMulVec a (star a), posSemidef_vecMulVec_self_star a, htr⟩, ?_⟩
  have hjoint : ∀ l : PUnit.{w + 1},
      (((compressedVCOracle k X Y).mixedExtractRuntime ME code).jointPost₂ .instruments
        (QuantumComp₂.pure PUnit.unit : QuantumComp₂ LocalSig.instruments.{v}
          (mixedExtSpec k X Y Cm Z) (ReadComOut k Cm Z (QReg.of Unit))
          (ReadComOut k Cm Z (QReg.of Unit)) PUnit.{w + 1})
        ⟨vecMulVec a (star a), posSemidef_vecMulVec_self_star a, htr⟩ l).matrix =
      vecMulVec (Pi.single (basR tic 0 () fun _ ↦ Database.empty) 1)
        (star (Pi.single (basR tic 0 () fun _ ↦ Database.empty) 1)) := by
    intro l
    obtain ⟨⟩ := l
    rw [QuantumRuntime.matrix_jointPost₂, QuantumRuntime.run₂_pure,
      SubInstrument.branch_pure_self]
    simp only [LinearMap.id_apply]
    change kroneckerMap (fun x1 x2 ↦ x1 * x2) (vecMulVec a (star a))
        (Matrix.single (fun _ ↦ Database.empty) (fun _ ↦ Database.empty) (1 : ℂ)) = _
    rw [vecMulVec_kronecker_single]
    congr 1 <;> simp [ha, lift_single, basR]
  unfold readComError
  rw [tsum_fintype, Fintype.sum_unique]
  simp only [hjoint]
  have hENN : (∑ a' : Option Y, ENNReal.ofReal (readComDefect (compressedVCOracle k X Y) ME code (QReg.of Unit) (i, x₀) a' *
          vecMulVec (Pi.single (basR tic 0 () fun _ ↦ Database.empty) 1) (star (Pi.single (basR tic 0 () fun _ ↦ Database.empty) 1)) *
          (readComDefect (compressedVCOracle k X Y) ME code (QReg.of Unit) (i, x₀) a')ᴴ).trace.re) =
      ENNReal.ofReal (∑ a' : Option Y, (readComDefect (compressedVCOracle k X Y) ME code (QReg.of Unit) (i, x₀) a' *
          vecMulVec (Pi.single (basR tic 0 () fun _ ↦ Database.empty) 1) (star (Pi.single (basR tic 0 () fun _ ↦ Database.empty) 1)) *
          (readComDefect (compressedVCOracle k X Y) ME code (QReg.of Unit) (i, x₀) a')ᴴ).trace.re) :=
    (ENNReal.ofReal_sum_of_nonneg (fun a' _ ↦
      ((posSemidef_vecMulVec_self_star _).mul_mul_conjTranspose_same
        _).trace_re_nonneg)).symm
  refine hENN.trans ?_
  congr 1
  dsimp only
  refine (Finset.sum_congr rfl (g := fun a' : Option Y ↦ ∑ b,
      ‖(readComDefect (compressedVCOracle k X Y) ME code (QReg.of Unit) (i, x₀) a' *ᵥ
        (Pi.single (basR tic 0 () fun _ ↦ Database.empty) 1 :
          RegR X Y Cm Z Unit k → ℂ)) b‖ ^ 2) fun a' _ ↦ ?_).trans ?_
  · exact Matrix.trace_mul_vecMulVec_mul_conjTranspose_re _ _
  · simp_rw [readComDefect_eq]
    exact sum_norm_readDefect ME code i x₀ tic () hY

/-- The checked-read clause alone, as a hypothesis. -/
def ReadBound (κ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (t : ℕ) {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (mixedExtSpec k X Y Cm Z) A
      (ReadComOut k Cm Z Env) α) (ρ : SubState A) (c : α → Fin k × X),
    x.IsTotalQueryBound t →
      readComError (compressedVCOracle k X Y) ME code x ρ c ≤ κ t

/-- A bound for the checked-read clause alone dominates the witness value. -/
theorem ofReal_flips_le_of_readBound {κ : ℕ → ℝ≥0∞}
    (hκ : ReadBound.{v, w} ME code κ) (i : Fin k) (tic : TpIC k Cm) (x₀ : X)
    (hY : 0 < Fintype.card Y) (t : ℕ) :
    ENNReal.ofReal (2 * (1 - (Fintype.card Y : ℝ)⁻¹) *
      ((flips ME code i tic x₀).card : ℝ) / Fintype.card Y) ≤ κ t := by
  obtain ⟨ρ, hρ⟩ := readError_witness_eq.{v, w} ME code i x₀ tic hY
  rw [← hρ]
  exact hκ t _ ρ _ (QuantumComp.isTotalQueryBound_pure _ _)

theorem onlineLabel_ne_iff (i : Fin k) (tic : TpIC k Cm) (x₀ : X) (u : Y) :
    onlineLabel ME ![tic] (fun _ ↦ Database.empty) i
          (Function.update Database.empty x₀ (some u)) ≠
        onlineLabel ME ![tic] (fun _ ↦ Database.empty) i Database.empty ↔
      gcode ME code tic (fill (fun _ ↦ Database.empty) i x₀ u) ≠
        gcode ME code tic fun _ ↦ Database.empty := by
  have hS : Function.update (fun _ : Fin k ↦ (Database.empty : Database X Y)) i
      Database.empty = fun _ ↦ Database.empty := Function.update_eq_self i _
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : ME.extract tic (fill (fun _ ↦ Database.empty) i x₀ u) =
        ME.extract tic (Function.update (fun _ ↦ Database.empty) i Database.empty) :=
      congrFun h 0
    rw [hS] at h0
    rw [gcode, gcode, h0]
  · have h0 : ME.extract tic (fill (fun _ ↦ Database.empty) i x₀ u) =
        ME.extract tic fun _ ↦ Database.empty :=
      eq_of_heq (Sigma.mk.inj (code.enc_injective h)).2
    funext a
    obtain rfl : a = 0 := Subsingleton.elim _ _
    change ME.extract tic (fill (fun _ ↦ Database.empty) i x₀ u) =
      ME.extract tic (Function.update (fun _ ↦ Database.empty) i Database.empty)
    rw [hS, h0]

theorem eq_empty_of_size_lt_one {D : Database X Y} (h : D.size < 1) :
    D = Database.empty := by
  funext x
  by_contra hx
  have hmem : x ∈ Finset.univ.filter fun x ↦ (D x).isSome = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hx⟩
  have hpos : 0 < D.size := Finset.card_pos.mpr ⟨x, hmem⟩
  omega

/-- The checked-read correction factor, as an `ENNReal.ofReal`. -/
theorem ennFactor_eq (hY : 0 < Fintype.card Y) :
    2 * (1 - (Fintype.card Y : ℝ≥0∞)⁻¹) =
      ENNReal.ofReal (2 * (1 - (Fintype.card Y : ℝ)⁻¹)) := by
  have h1 : (Fintype.card Y : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    exact_mod_cast hY
  rw [ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_sub 1 (inv_nonneg.mpr (by positivity)), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hY), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]

/-- **Read-only converse of Lemma 9.2 at zero calls**: the checked-read clause
alone forces `κ` to be at least `2 * (1 - 1 / |Y|)` times the instability. -/
theorem readBound_instability_le [UniformAnswerMeasure (X →ₒ Y)]
    (hY : 2 ≤ Fintype.card Y) {κ : ℕ → ℝ≥0∞}
    (hκ : ReadBound.{v, w} ME code κ) (i : Fin k) (tic : TpIC k Cm) (t : ℕ) :
    2 * (1 - (Fintype.card Y : ℝ≥0∞)⁻¹) *
        Database.instability (onlineLabel ME ![tic] (fun _ ↦ Database.empty) i) 1 ≤ κ t := by
  classical
  have hpos : 0 < Fintype.card Y := by omega
  have hfactor : (0 : ℝ) ≤ 2 * (1 - (Fintype.card Y : ℝ)⁻¹) := by
    have h1 : (Fintype.card Y : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < Fintype.card Y)]
      have h2 : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
      linarith
    linarith
  rw [Database.instability_eq_iSup, ENNReal.mul_iSup]
  refine iSup_le fun l ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun D ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hl ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hD ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun _ ↦ ?_
  subst hl
  obtain rfl := eq_empty_of_size_lt_one hD
  have hset : (Finset.univ.filter fun u : Y ↦
      onlineLabel ME ![tic] (fun _ ↦ Database.empty) i
          (Function.update Database.empty x (some u)) ≠
        onlineLabel ME ![tic] (fun _ ↦ Database.empty) i Database.empty) =
      flips ME code i tic x :=
    Finset.filter_congr fun u _ ↦ onlineLabel_ne_iff ME code i tic x u
  rw [hset, ennFactor_eq hpos,
    show ((flips ME code i tic x).card : ℝ≥0∞) / Fintype.card Y =
      ENNReal.ofReal (((flips ME code i tic x).card : ℝ) / Fintype.card Y) by
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hpos), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul hfactor]
  refine le_trans (le_of_eq ?_)
    (ofReal_flips_le_of_readBound.{v, w} ME code hκ i tic x hpos t)
  congr 1
  ring

end readBound

section merkle

open BinaryTree MerkleTreeHashing MerkleTreeExtractor

variable {k : ℕ} {Cm : Type} {X Y Msg Salt : Type} [DecidableEq X] [LinearOrder Y] [Fintype Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Salt] [LinearOrder Salt]

/-- The index tuple with the single position `(i, c)`. -/
def tic1 (i : Fin k) (c : Cm) : TpIC k Cm :=
  ⟨TupleLen.ofNat 1 Nat.one_pos i.pos, fun _ ↦ (i, c)⟩

theorem tic1_idx_injective (i : Fin k) (c : Cm) : Function.Injective (tic1 i c).idx :=
  fun p q _ ↦ (show Subsingleton (Fin 1) from inferInstance).elim p q

theorem resolvePair_empty {A B : Type} [Fintype A] [LinearOrder A] [Fintype B] [LinearOrder B]
    (encode : A × B → X) (u : Y) :
    resolvePair encode (Database.empty : Database X Y) u = none := by
  cases h : resolvePair encode (Database.empty : Database X Y) u with
  | none => rfl
  | some p => exact absurd (resolvePair_spec h) (by simp [Database.empty])

theorem resolvePair_single {A B : Type} [Fintype A] [LinearOrder A] [Fintype B] [LinearOrder B]
    (encode : A × B → X) (hinj : Function.Injective encode) (p : A × B) (u : Y) :
    resolvePair encode (Function.update (Database.empty : Database X Y) (encode p) (some u)) u =
      some p := by
  refine resolvePair_eq_some (by simp) fun q hq ↦ ?_
  by_contra hne
  have hx : encode q ≠ encode p := fun h ↦ hne (hinj h)
  rw [Function.update_of_ne hx] at hq
  simp [Database.empty] at hq

variable (enc : QueryEncoding X Unit Unit (Msg × Salt) Y)

/-- **One entry changes the salted Merkle extraction**, at every depth. -/
theorem extract_single_ne [Nonempty Msg] [Nonempty Salt] (d : ℕ) (rt : Y) :
    ∃ x : X, SaltedMerkle.extract enc d rt (Function.update Database.empty x (some rt)) ≠
      SaltedMerkle.extract enc d rt Database.empty := by
  cases d with
  | zero =>
    refine ⟨enc.leaf () (Classical.arbitrary Msg, Classical.arbitrary Salt), fun h ↦ ?_⟩
    have h1 := congrFun (congrArg Prod.fst h) ⟨0, by simp⟩
    have key : ∀ idx : SkeletonNodeIndex (Skeleton.perfect 0),
        (FullData.leaf (some rt) : FullData (Option Y) (Skeleton.perfect 0)).get idx =
          some rt :=
      fun idx ↦ by cases idx; rfl
    simp only [SaltedMerkle.extract, SaltedMerkle.extLeaf, recoverLeaf, Skeleton.perfect_zero,
      treeWith, key, Option.bind_some,
      resolvePair_single (enc.leaf ()) (enc.leaf_injective ()),
      resolvePair_empty, Option.map_some, Option.map_none] at h1
    exact absurd h1 (by simp)
  | succ d =>
    refine ⟨enc.node () (rt, rt), fun h ↦ ?_⟩
    have h2 := congrArg (fun p ↦ p.2.2) h
    simp only [SaltedMerkle.extract, Skeleton.perfect_succ, treeWith,
      resolvePair_single (enc.node ()) (enc.node_injective ()),
      resolvePair_empty] at h2
    have h3 := congrArg (fun t ↦ t.leftSubtree.getRootValue) h2
    simp only [FullData.leftSubtree_internal, treeWith_getRootValue,
      populateDown_getRootValue] at h3
    exact absurd h3 (by simp)

variable {Z : Type} [Fintype Z] [DecidableEq Z] [AddGroup Z] (d : Fin k → ℕ)
  (code : TpDCode k (DmOf (fun i ↦ 2 ^ d i) Msg fun i ↦ SaltedMerkle.Td Y Salt (d i)) Z)
  [Fintype X] [AddCommGroup Y]

/-- **Salted Merkle, checked-read clause alone**: every `κ` bounding only the
checked-read error is at least `2 * (1 - 1 / |Y|) / |Y|` at every `t`. -/
theorem merkle_readBound_le [Nonempty Msg] [Nonempty Salt] (hY : 2 ≤ Fintype.card Y)
    (hk : 0 < k) {κ : ℕ → ℝ≥0∞}
    (hκ : ReadBound.{v, w} (SaltedMerkle.multiExtract enc d) code κ) (t : ℕ) :
    2 * (1 - (Fintype.card Y : ℝ≥0∞)⁻¹) / (Fintype.card Y : ℝ≥0∞) ≤ κ t := by
  classical
  have hpos : 0 < Fintype.card Y := by omega
  obtain ⟨rt⟩ : Nonempty Y := Fintype.card_pos_iff.mp hpos
  obtain ⟨x, hx⟩ := extract_single_ne enc (d ⟨0, hk⟩) rt
  have h := ofReal_flips_le_of_readBound.{v, w} (SaltedMerkle.multiExtract enc d) code hκ
    ⟨0, hk⟩ (tic1 ⟨0, hk⟩ rt) x hpos t
  have hmem : rt ∈ flips (SaltedMerkle.multiExtract enc d) code ⟨0, hk⟩
      (tic1 ⟨0, hk⟩ rt) x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hg ↦ hx ?_⟩
    have h0 := congrFun (eq_of_heq (Sigma.mk.inj (code.enc_injective hg)).2)
      ⟨0, Nat.one_pos⟩
    simp only [SaltedMerkle.multiExtract, tic1_idx_injective, ite_true] at h0
    exact h0
  have hcard : (1 : ℝ) ≤ (flips (SaltedMerkle.multiExtract enc d) code ⟨0, hk⟩
      (tic1 ⟨0, hk⟩ rt) x).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨rt, hmem⟩
  have hposR : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hpos
  have hfactor : (0 : ℝ) ≤ 2 * (1 - (Fintype.card Y : ℝ)⁻¹) := by
    have h1 : (Fintype.card Y : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      exact_mod_cast hpos
    linarith
  calc 2 * (1 - (Fintype.card Y : ℝ≥0∞)⁻¹) / (Fintype.card Y : ℝ≥0∞)
      = ENNReal.ofReal (2 * (1 - (Fintype.card Y : ℝ)⁻¹) * 1 / Fintype.card Y) := by
        rw [ennFactor_eq hpos, ENNReal.ofReal_div_of_pos hposR,
          ENNReal.ofReal_mul hfactor, ENNReal.ofReal_one, ENNReal.ofReal_natCast, mul_one]
    _ ≤ ENNReal.ofReal (2 * (1 - (Fintype.card Y : ℝ)⁻¹) *
          ((flips (SaltedMerkle.multiExtract enc d) code ⟨0, hk⟩
            (tic1 ⟨0, hk⟩ rt) x).card : ℝ) / Fintype.card Y) :=
        ENNReal.ofReal_le_ofReal (by gcongr)
    _ ≤ κ t := h

end merkle

open BinaryTree MerkleTreeHashing MerkleTreeExtractor

/-- **The checked-read half of P2 at zero calls.**  (1) The summed
checked-read defect of the zero-call witness is exactly
`2 * (1 - 1 / |Y|)` times the proportion of answers at the read address that
change the extraction code word, and the checked-read clause alone (without
the ordinary commutation clause) forces every valid `κ` to be at least
`2 * (1 - 1 / |Y|)` times the zero-call instability of the online label.
(2) For the pinned salted Merkle extractor, the checked-read clause alone
forces `κ t ≥ 2 * (1 - 1 / |Y|) / |Y|` at every `t`, against the pinned
upper bound `SaltedMerkle.comErrorBound 0 = min 4 (24 / |Y|)`. -/
theorem result :
    (∀ {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
      {Dm : Fin k → Type} [UniformAnswerMeasure (X →ₒ Y)]
      (ME : MultiExtractor k Cm Dm (Fin k → Database X Y)) (code : TpDCode k Dm Z)
      (i : Fin k) (tic : TpIC k Cm) (x₀ : X), 2 ≤ Fintype.card Y →
      (∃ ρ : SubState (ReadComOut k Cm Z (QReg.of Unit)),
        readComError (compressedVCOracle k X Y) ME code
            (QuantumComp₂.pure PUnit.unit : QuantumComp₂ LocalSig.instruments.{v}
              (mixedExtSpec k X Y Cm Z) (ReadComOut k Cm Z (QReg.of Unit))
              (ReadComOut k Cm Z (QReg.of Unit)) PUnit.{w + 1}) ρ (fun _ ↦ (i, x₀)) =
          ENNReal.ofReal (2 * (1 - (Fintype.card Y : ℝ)⁻¹) *
            ((Finset.univ.filter fun a : Y ↦
              code.enc ⟨tic.1, ME.extract tic
                  (Function.update (fun _ ↦ Database.empty) i
                    (Function.update Database.empty x₀ (some a)))⟩ ≠
                code.enc ⟨tic.1, ME.extract tic fun _ ↦ Database.empty⟩).card : ℝ) /
              Fintype.card Y)) ∧
      ∀ (κ : ℕ → ℝ≥0∞),
        (∀ (t : ℕ) {A Env : QReg} {α : Type w}
          (x : QuantumComp₂ LocalSig.instruments.{v} (mixedExtSpec k X Y Cm Z) A
            (ReadComOut k Cm Z Env) α) (ρ : SubState A) (c : α → Fin k × X),
          x.IsTotalQueryBound t →
            readComError (compressedVCOracle k X Y) ME code x ρ c ≤ κ t) →
        ∀ t, 2 * (1 - (Fintype.card Y : ℝ≥0∞)⁻¹) *
            Database.instability (onlineLabel ME ![tic] (fun _ ↦ Database.empty) i) 1 ≤
          κ t) ∧
    (∀ {X Y Msg Salt Z : Type} [DecidableEq X] [LinearOrder Y] [Fintype Y] [Fintype Msg]
      [LinearOrder Msg] [Fintype Salt] [LinearOrder Salt] [Fintype Z] [DecidableEq Z]
      [AddGroup Z] [Fintype X] [AddCommGroup Y] [Nonempty Msg] [Nonempty Salt]
      (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) {k : ℕ} (d : Fin k → ℕ)
      (code : TpDCode k (DmOf (fun i ↦ 2 ^ d i) Msg fun i ↦ SaltedMerkle.Td Y Salt (d i)) Z)
      (κ : ℕ → ℝ≥0∞), 2 ≤ Fintype.card Y → 0 < k →
      (∀ (t : ℕ) {A Env : QReg} {α : Type w}
        (x : QuantumComp₂ LocalSig.instruments.{v} (mixedExtSpec k X Y Y Z) A
          (ReadComOut k Y Z Env) α) (ρ : SubState A) (c : α → Fin k × X),
        x.IsTotalQueryBound t →
          readComError (compressedVCOracle k X Y) (SaltedMerkle.multiExtract enc d)
            code x ρ c ≤ κ t) →
      ∀ t, 2 * (1 - (Fintype.card Y : ℝ≥0∞)⁻¹) / (Fintype.card Y : ℝ≥0∞) ≤ κ t) := by
  refine ⟨fun ME code i tic x₀ hY ↦ ⟨?_, fun κ hκ t ↦ ?_⟩,
    fun enc _ d code κ hY hk hκ t ↦ merkle_readBound_le.{v, w} enc d code hY hk hκ t⟩
  · obtain ⟨ρ, hρ⟩ := readError_witness_eq.{v, w} ME code i x₀ tic (by omega)
    refine ⟨ρ, hρ.trans (congrArg ENNReal.ofReal ?_)⟩
    congr 2
  · exact readBound_instability_le.{v, w} ME code hY hκ i tic t

end Contribution

#print axioms Contribution.result

partial def canonSize : Lean.Expr → Nat
  | .app f a => 7 + canonSize f + canonSize a
  | .lam _ t b _ => 10 + canonSize t + canonSize b
  | .forallE _ t b _ => 10 + canonSize t + canonSize b
  | .letE _ t v b _ => 8 + canonSize t + canonSize v + canonSize b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort _ => 8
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
