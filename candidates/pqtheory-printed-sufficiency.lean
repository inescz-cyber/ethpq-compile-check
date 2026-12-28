import ArkLib.Data.CodingTheory.ListDecodability.Bounds.SubspaceDesign

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Printed-profile sufficiency: kernel code with `Lambda = n - 2` for `s <= 2n - 3`

Credited pq-theory #4358 proves necessity: a printed-profile subspace
design of rate `(n - 2m) / n` with `Lambda >= 3` forces `m * (s + 3) <= 2n`,
and states in its limitations that sufficiency (the `m = 1` kernel
construction with `Lambda = n - 2` for `s <= 2n - 3`) is not formalised.
This record formalises exactly that sufficiency, so the threshold
`s = 2n - 3` is sharp in both directions at rate `(n - 2) / n`.

The witness is the kernel, in each internal coordinate `j`, of
`x |-> sum_i x i j` and `x |-> x 0 j + x 1 j`.  It has dimension
`s * (n - 2)`.  For the design bound, a subspace `A` of dimension
`sigma >= 1` has projection ranks summing to at least `sigma + 1`:
forgetting one block where `A` is nonzero is injective (a word
supported on a single block violates the sum condition), and that
block contributes rank at least `1`.  The resulting inequality is
exactly `s <= 2n - 3` at `sigma = 2`, with equality there.  The centre
`y` with `y 2 = 1` and `y i = 0` else has the `n - 2` codewords
obtained by subtracting `1` at one block `k >= 2` in its radius-`1/n`
ball, and no centre has more: list supports are singletons, distinct,
and a support in `{0, 1}` excludes every support outside `{0, 1}`.
-/
namespace Contribution

open Finset

/-- Root statement: printed-profile sufficiency at `m = 1`.  For every
field, `n >= 5` and `1 <= s <= 2n - 3`, some code of rate `(n - 2) / n`
is a subspace design for the printed profile and has
`Lambda(C, (1 - R) / 2) = n - 2` exactly. -/
theorem result {F : Type} [Field F] {n s : ℕ}
    (hn : 5 ≤ n) (hs : 1 ≤ s) (hsn : s ≤ 2 * n - 3) :
    ∃ C : Submodule F (Fin n → Fin s → F),
      (LinearCode.alphabetRate C : ℝ) = ((n : ℝ) - 2) / n ∧
      CodingTheory.IsSubspaceDesign s
        (fun r => if r ∈ Finset.Icc 1 s then
          s * (LinearCode.alphabetRate C : ℝ) / (s - r + 1) else 1) C ∧
      Code.Lambda (C : Set (Fin n → Fin s → F))
        (1 / 2 * (1 - (LinearCode.alphabetRate C : ℝ))) = (n - 2 : ℕ) := by
  classical
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  set i2 : Fin n := ⟨2, by omega⟩ with hi2
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [hi0, hi1] at this
  have h02 : i0 ≠ i2 := by
    intro h; have := congrArg Fin.val h; simp [hi0, hi2] at this
  have h12 : i1 ≠ i2 := by
    intro h; have := congrArg Fin.val h; simp [hi1, hi2] at this
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  -- The two families of defining functionals, as one map.
  set φ : (Fin n → Fin s → F) →ₗ[F] (Fin 2 → Fin s → F) :=
    { toFun := fun x => ![fun j => ∑ i, x i j, fun j => x i0 j + x i1 j]
      map_add' := by
        intro x y
        funext k
        fin_cases k <;> funext j <;>
          simp [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro c x
        funext k
        fin_cases k <;> funext j <;>
          simp [Pi.smul_apply, Finset.mul_sum]; ring } with hφdef
  have hφ_apply : ∀ (x : Fin n → Fin s → F) (k : Fin 2),
      φ x k = ![fun j => ∑ i, x i j, fun j => x i0 j + x i1 j] k :=
    fun x k => rfl
  set C : Submodule F (Fin n → Fin s → F) := LinearMap.ker φ with hC
  have hmem : ∀ x : Fin n → Fin s → F,
      x ∈ C ↔ (∀ j, ∑ i, x i j = 0) ∧ ∀ j, x i0 j + x i1 j = 0 := by
    intro x
    constructor
    · intro hx
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      simp only [hφ_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Pi.zero_apply] at h0 h1
      exact ⟨fun j => congrFun h0 j, fun j => congrFun h1 j⟩
    · intro hx
      funext k
      fin_cases k <;> funext j <;>
        simp only [hφ_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Pi.zero_apply]
      · exact hx.1 j
      · exact hx.2 j
  -- Surjectivity, hence `dim C = s * (n - 2)` and the rate.
  have hφ_surj : Function.Surjective φ := by
    intro z
    refine ⟨fun i => if i = i2 then z 0 - z 1
      else if i = i0 then z 1 else 0, ?_⟩
    funext k
    fin_cases k
    · change φ _ 0 = z 0
      funext j
      simp only [hφ_apply, Matrix.cons_val_zero]
      have hterm : ∀ i : Fin n,
          (if i = i2 then z 0 - z 1 else if i = i0 then z 1 else 0) j
          = if i = i2 then z 0 j - z 1 j
            else if i = i0 then z 1 j else 0 := by
        intro i
        by_cases h2 : i = i2 <;> by_cases h0 : i = i0 <;>
          simp [h2, h0, h02, h01.symm, Pi.sub_apply]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i => if i = i2 then z 0 j - z 1 j
          else if i = i0 then z 1 j else 0) (Finset.mem_univ i2)]
      have hdiff : (∑ i ∈ Finset.univ.erase i2,
          (if i = i2 then z 0 j - z 1 j
            else if i = i0 then z 1 j else 0)) = z 1 j := by
        rw [Finset.sum_eq_single i0]
        · simp [h02]
        · intro i hi hi0
          have hi2 : i ≠ i2 := (Finset.mem_erase.mp hi).1
          simp [hi2, hi0]
        · intro hcon
          exact absurd (Finset.mem_erase.mpr ⟨h02, Finset.mem_univ i0⟩) hcon
      rw [hdiff]
      simp only [eq_self_iff_true, ite_true]
      abel
    · change φ _ 1 = z 1
      funext j
      simp only [hφ_apply, Matrix.cons_val_one, Matrix.head_cons]
      simp [h02, h12, h01.symm]
  have hfinrank_real : (Module.finrank F C : ℝ) = s * ((n : ℝ) - 2) := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj] at h
    have htop : Module.finrank F ↥(⊤ : Submodule F (Fin 2 → Fin s → F))
        = 2 * s := by
      rw [finrank_top, Module.finrank_pi_fintype]
      simp [Module.finrank_pi, Finset.sum_const, Finset.card_univ]
    have hdom : Module.finrank F (Fin n → Fin s → F) = n * s := by
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_pi, Finset.sum_const, Finset.card_univ, mul_comm]
    rw [htop, hdom, ← hC] at h
    have hcast : ((2 * s : ℕ) : ℝ) + Module.finrank F C = ((n * s : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hcast
    linarith [hcast]
  have hrate : (LinearCode.alphabetRate C : ℝ) = ((n : ℝ) - 2) / n := by
    have h1 : (LinearCode.alphabetRate C : ℝ)
        = (Module.finrank F C : ℝ) / (s * n) := by
      rw [LinearCode.alphabetRate_cast_eq]
      simp [Fintype.card_fin]
    rw [h1, hfinrank_real]
    field_simp
  refine ⟨C, hrate, ?_, ?_⟩
  · -- Subspace design for the printed profile.
    intro r A hAC hAr
    set σ : ℕ := Module.finrank F A with hσ
    -- Projection maps restricted to `A`, their kernels and ranks.
    set ψ : Fin n → (A →ₗ[F] (Fin s → F)) := fun i =>
      (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i).comp
        A.subtype with hψ
    have hψ_apply : ∀ (i : Fin n) (a : A), ψ i a = (a : Fin n → Fin s → F) i :=
      fun i a => rfl
    have hκ : ∀ i : Fin n,
        Module.finrank F ↥(A ⊓ LinearMap.ker
          (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i))
        = Module.finrank F ↥(LinearMap.ker (ψ i)) := by
      intro i
      let e : ↥(A ⊓ LinearMap.ker
            (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i))
          ≃ₗ[F] ↥(LinearMap.ker (ψ i)) :=
        { toFun := fun x => ⟨⟨x.1, x.2.1⟩, by
            show ψ i ⟨x.1, x.2.1⟩ = 0
            rw [hψ_apply]
            exact x.2.2⟩
          invFun := fun y => ⟨y.1.1, y.1.2, by
            have hy : ψ i y.1 = 0 := y.2
            rw [hψ_apply] at hy
            exact hy⟩
          map_add' := fun x y => rfl
          map_smul' := fun c x => rfl
          left_inv := fun x => rfl
          right_inv := fun y => rfl }
      exact LinearEquiv.finrank_eq e
    have hκrank : ∀ i : Fin n,
        Module.finrank F ↥(LinearMap.ker (ψ i))
          + Module.finrank F ↥(LinearMap.range (ψ i)) = σ := by
      intro i
      have h := LinearMap.finrank_range_add_finrank_ker (ψ i)
      rw [hσ]
      omega
    have hκ_le : ∀ i : Fin n,
        Module.finrank F ↥(A ⊓ LinearMap.ker
          (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i)) ≤ σ := by
      intro i
      rw [hκ i]
      have := hκrank i
      omega
    -- Key bound: `∑ κ + σ + 1 ≤ n * σ` when `σ ≥ 1`.
    have hkey_nat : σ = 0 ∨
        (∑ i : Fin n, Module.finrank F ↥(A ⊓ LinearMap.ker
          (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i)))
          + σ + 1 ≤ n * σ := by
      by_cases hσ0 : σ = 0
      · exact Or.inl hσ0
      · right
        have hAne : A ≠ ⊥ := by
          intro hbot
          apply hσ0
          rw [hσ, hbot]
          simp
        obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAne
        have haC : a ∈ C := hAC haA
        obtain ⟨istar, histar⟩ : ∃ i, a i ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact ha0 (funext hcon)
        -- Rank at `istar` is at least one.
        have hrank_star : 1 ≤ Module.finrank F ↥(LinearMap.range (ψ istar)) := by
          have hle : Submodule.span F {ψ istar ⟨a, haA⟩}
              ≤ LinearMap.range (ψ istar) :=
            (Submodule.span_singleton_le_iff_mem _ _).mpr
              (LinearMap.mem_range_self _ _)
          have h1 := Submodule.finrank_mono hle
          rw [finrank_span_singleton] at h1
          · exact h1
          · rw [hψ_apply]
            exact histar
        -- Forgetting `istar` is injective on `A`.
        set Ψ : A →ₗ[F] (Π i : ↥(Finset.univ.erase istar),
            ↥(LinearMap.range (ψ i.1))) :=
          LinearMap.pi (fun i =>
            (ψ i.1).codRestrict (LinearMap.range (ψ i.1))
              (fun x => LinearMap.mem_range_self _ x)) with hΨ
        have hΨ_inj : Function.Injective Ψ := by
          rw [← LinearMap.ker_eq_bot]
          rw [LinearMap.ker_eq_bot']
          intro x hx
          have hxA : (x : Fin n → Fin s → F) ∈ A := x.2
          have hxC : (x : Fin n → Fin s → F) ∈ C := hAC hxA
          have hzero_ne : ∀ i : Fin n, i ≠ istar →
              (x : Fin n → Fin s → F) i = 0 := by
            intro i hi
            have hcomp := congrFun hx ⟨i, Finset.mem_erase.mpr
              ⟨hi, Finset.mem_univ i⟩⟩
            simp only [hΨ, LinearMap.pi_apply, Pi.zero_apply] at hcomp
            have hcoe : ((ψ i).codRestrict (LinearMap.range (ψ i))
                (fun x => LinearMap.mem_range_self _ x) x
                : Fin s → F) = ψ i x := rfl
            have := congrArg (fun v : ↥(LinearMap.range (ψ i)) =>
              (v : Fin s → F)) hcomp
            simp only [ZeroMemClass.coe_zero] at this
            rw [hcoe] at this
            rw [hψ_apply] at this
            exact this
          have hzero_star : (x : Fin n → Fin s → F) istar = 0 := by
            funext j
            have hsum := ((hmem _).mp hxC).1 j
            rw [Finset.sum_eq_single istar] at hsum
            · exact hsum
            · intro i _ hi
              rw [hzero_ne i hi]
              rfl
            · simp
          apply Subtype.ext
          funext i
          by_cases hi : i = istar
          · rw [hi, hzero_star]
            rfl
          · rw [hzero_ne i hi]
            rfl
        have hσ_le : σ ≤ ∑ i ∈ Finset.univ.erase istar,
            Module.finrank F ↥(LinearMap.range (ψ i)) := by
          have h1 : Module.finrank F A ≤
              Module.finrank F (Π i : ↥(Finset.univ.erase istar),
                ↥(LinearMap.range (ψ i.1))) :=
            LinearMap.finrank_le_finrank_of_injective hΨ_inj
          rw [Module.finrank_pi_fintype] at h1
          rw [hσ]
          refine h1.trans_eq ?_
          exact Finset.sum_attach (Finset.univ.erase istar)
            (fun i => Module.finrank F ↥(LinearMap.range (ψ i)))
        -- Assemble the counting bound.
        have hsumκrank : (∑ i : Fin n, Module.finrank F ↥(A ⊓ LinearMap.ker
              (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i)))
            + ∑ i : Fin n, Module.finrank F ↥(LinearMap.range (ψ i))
            = n * σ := by
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ i : Fin n,
              Module.finrank F ↥(A ⊓ LinearMap.ker
                (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i))
              + Module.finrank F ↥(LinearMap.range (ψ i)) = σ := by
            intro i
            rw [hκ i]
            exact hκrank i
          rw [Finset.sum_congr rfl (fun i _ => hterm i)]
          simp [Finset.sum_const, Finset.card_univ, mul_comm]
        have hsplit : ∑ i : Fin n, Module.finrank F ↥(LinearMap.range (ψ i))
            = Module.finrank F ↥(LinearMap.range (ψ istar))
              + ∑ i ∈ Finset.univ.erase istar,
                Module.finrank F ↥(LinearMap.range (ψ i)) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ istar)).symm
        omega
    -- Now the real inequality, by cases on `r`.
    have hsum_le_nσ : (∑ i : Fin n,
        (Module.finrank F ↥(A ⊓ LinearMap.ker
          (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i)) : ℝ))
        ≤ n * σ := by
      have hnat : (∑ i : Fin n, Module.finrank F ↥(A ⊓ LinearMap.ker
            (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i)))
          ≤ n * σ := by
        calc _ ≤ ∑ _i : Fin n, σ :=
              Finset.sum_le_sum (fun i _ => hκ_le i)
          _ = n * σ := by
              simp [Finset.sum_const, Finset.card_univ, mul_comm]
      have hcast : ((∑ i : Fin n, Module.finrank F ↥(A ⊓ LinearMap.ker
            (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i)) : ℕ) : ℝ)
          ≤ ((n * σ : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    by_cases hr : r ∈ Finset.Icc 1 s
    · rw [Finset.mem_Icc] at hr
      have hτ : (if r ∈ Finset.Icc 1 s then
            s * (LinearCode.alphabetRate C : ℝ) / (s - r + 1) else 1)
          = s * (((n : ℝ) - 2) / n) / ((s : ℝ) - r + 1) := by
        simp only [ite_eq_left (Finset.mem_Icc.mpr hr), hrate,
          Nat.cast_add, Nat.cast_sub hr.2, Nat.cast_one]
      dsimp only
      rw [hτ, Fintype.card_fin]
      rcases hkey_nat with hσ0 | hkey
      · have hsum0 : (∑ i : Fin n,
            (Module.finrank F ↥(A ⊓ LinearMap.ker
              (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i)) : ℝ))
            = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have := hκ_le i
          rw [hσ0] at this
          exact_mod_cast Nat.le_zero.mp this
        rw [hsum0, hσ0]
        simp
      · -- Cross-multiplied form; difference is
        -- `(σ - 1) * (σ * n - σ - s - 1) >= 0`.
        have hσ1 : 1 ≤ σ := by
          by_contra hcon
          push Not at hcon
          interval_cases σ
          simp at hkey
        have hkeyR : (∑ i : Fin n,
            (Module.finrank F ↥(A ⊓ LinearMap.ker
              (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i)) : ℝ))
            + σ + 1 ≤ n * σ := by
          have hcast : (((∑ i : Fin n, Module.finrank F ↥(A ⊓ LinearMap.ker
                (LinearMap.proj (R := F)
                  (φ := fun _ : Fin n ↦ Fin s → F) i))) + σ + 1 : ℕ) : ℝ)
              ≤ ((n * σ : ℕ) : ℝ) := by exact_mod_cast hkey
          push_cast at hcast
          linarith [hcast]
        have hσR : (1 : ℝ) ≤ σ := by exact_mod_cast hσ1
        have hrσ : (σ : ℝ) ≤ r := by exact_mod_cast hAr
        have hsσ : (σ : ℝ) ≤ s := by
          have : σ ≤ s := hAr.trans hr.2
          exact_mod_cast this
        have hsnR : (s : ℝ) ≤ 2 * n - 3 := by
          have hcast : (s : ℝ) ≤ ((2 * n - 3 : ℕ) : ℝ) := by
            exact_mod_cast hsn
          rw [Nat.cast_sub (by omega : 3 ≤ 2 * n)] at hcast
          push_cast at hcast
          linarith [hcast]
        have hden : (0 : ℝ) < (s : ℝ) - r + 1 := by
          have : (r : ℝ) ≤ s := by exact_mod_cast hr.2
          linarith
        have hpoly : ((n : ℝ) * σ - σ - 1) * ((s : ℝ) - σ + 1)
            ≤ σ * s * ((n : ℝ) - 2) := by
          by_cases hσeq : σ = 1
          · rw [hσeq]
            norm_num
            have : (n : ℝ) - 1 - 1 = n - 2 := by ring
            nlinarith [hsR, hnR]
          · have hσ2 : (2 : ℝ) ≤ σ := by
              have : 2 ≤ σ := by omega
              exact_mod_cast this
            have hfac : (0 : ℝ) ≤ (σ - 1) * (σ * n - σ - s - 1) := by
              apply mul_nonneg (by linarith)
              nlinarith [hσ2, hnR, hsnR,
                mul_nonneg (show (0 : ℝ) ≤ σ - 2 by linarith)
                  (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)]
            nlinarith [hfac]
        rw [div_le_iff₀ hnR]
        have hgoal : (∑ i : Fin n,
            (Module.finrank F ↥(A ⊓ LinearMap.ker
              (LinearMap.proj (R := F) (φ := fun _ : Fin n ↦ Fin s → F) i)) : ℝ))
            ≤ σ * (s * (((n : ℝ) - 2) / n) / ((s : ℝ) - r + 1)) * n := by
          have hrhs : σ * (s * (((n : ℝ) - 2) / n) / ((s : ℝ) - r + 1)) * n
              = σ * s * ((n : ℝ) - 2) / ((s : ℝ) - r + 1) := by
            field_simp
          rw [hrhs, le_div_iff₀ hden]
          have hSnn : (0 : ℝ) ≤ ∑ i : Fin n,
              (Module.finrank F ↥(A ⊓ LinearMap.ker
                (LinearMap.proj (R := F)
                  (φ := fun _ : Fin n ↦ Fin s → F) i)) : ℝ) := by positivity
          have hden_le : (s : ℝ) - r + 1 ≤ (s : ℝ) - σ + 1 := by linarith
          nlinarith [hpoly, hkeyR, hSnn,
            mul_le_mul_of_nonneg_left hden_le hSnn,
            mul_nonneg hSnn (show (0 : ℝ) ≤ (s : ℝ) - σ + 1 by linarith)]
        exact hgoal
    · have hτ : (if r ∈ Finset.Icc 1 s then
            s * (LinearCode.alphabetRate C : ℝ) / (s - r + 1) else 1) = 1 :=
        ite_eq_right hr
      dsimp only
      rw [hτ, mul_one, Fintype.card_fin, div_le_iff₀ hnR]
      exact hsum_le_nσ.trans_eq (mul_comm _ _)
  · -- `Lambda = n - 2`: lower bound from the centre `y`, upper bound
    -- from the support argument.
    have hradius : 1 / 2 * (1 - (LinearCode.alphabetRate C : ℝ))
        = 1 / (n : ℝ) := by
      rw [hrate]
      field_simp
      ring
    have hclose_iff : ∀ (y c : Fin n → Fin s → F),
        c ∈ Code.closeCodewordsRel (C : Set (Fin n → Fin s → F)) y
          (1 / 2 * (1 - (LinearCode.alphabetRate C : ℝ)))
        ↔ c ∈ C ∧ hammingDist y c ≤ 1 := by
      intro y c
      rw [Code.mem_closeCodewordsRel_iff, hradius]
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        have hdist := h.2
        rw [Code.relHammingDist] at hdist
        simp only [NNRat.cast_div, NNRat.cast_natCast, Fintype.card_fin]
          at hdist
        rw [div_le_div_iff_of_pos_right hnR] at hdist
        have : (hammingDist y c : ℝ) ≤ 1 := by
          have h1 : ((1 : ℝ)) = 1 := rfl
          linarith [hdist]
        exact_mod_cast this
      · intro h
        refine ⟨h.1, ?_⟩
        rw [Code.relHammingDist]
        simp only [NNRat.cast_div, NNRat.cast_natCast, Fintype.card_fin]
        rw [div_le_div_iff_of_pos_right hnR]
        have : (hammingDist y c : ℝ) ≤ 1 := by exact_mod_cast h.2
        linarith [this]
    apply le_antisymm
    · -- Upper bound.
      apply Code.Lambda_le_of_forall_finset_card_le
      intro y T hT
      have hmemT : ∀ c ∈ T, c ∈ C ∧ hammingDist y c ≤ 1 :=
        fun c hc => (hclose_iff y c).mp (hT c hc)
      set supp : (Fin n → Fin s → F) → Finset (Fin n) :=
        fun c => Finset.univ.filter (fun i => y i ≠ c i) with hsupp
      have hsupp_card : ∀ c ∈ T, (supp c).card ≤ 1 := by
        intro c hc
        have h := (hmemT c hc).2
        rw [hammingDist] at h
        exact h
      have hsupp_mem : ∀ (c : Fin n → Fin s → F) (i : Fin n),
          i ∈ supp c ↔ y i ≠ c i := by
        intro c i
        simp [hsupp]
      -- `supp` is injective on `T`.
      have hinj : Set.InjOn supp T := by
        intro c hc c' hc' heq
        have hcC := (hmemT c hc).1
        have hc'C := (hmemT c' hc').1
        have hvC : c - c' ∈ C := C.sub_mem hcC hc'C
        have hv0 : c - c' = 0 := by
          funext i
          by_cases hi : i ∈ supp c
          · have hcard := hsupp_card c hc
            have hsingle : supp c = {i} := by
              apply Finset.eq_singleton_iff_unique_mem.mpr
              refine ⟨hi, ?_⟩
              intro k hk
              by_contra hki
              have hsub : ({i, k} : Finset (Fin n)) ⊆ supp c := by
                intro t ht
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact hi
                · exact hk
              have := Finset.card_le_card hsub
              rw [Finset.card_pair (Ne.symm hki)] at this
              omega
            funext j
            have hsum := ((hmem _).mp hvC).1 j
            rw [Finset.sum_eq_single i] at hsum
            · simpa [Pi.sub_apply] using hsum
            · intro k _ hki
              have hk : k ∉ supp c := by
                rw [hsingle]
                simp [hki]
              have hkc : y k = c k := by
                by_contra hne
                exact hk ((hsupp_mem c k).mpr hne)
              have hkc' : y k = c' k := by
                by_contra hne
                have : k ∈ supp c' := (hsupp_mem c' k).mpr hne
                rw [← heq, hsingle] at this
                simp [hki] at this
              simp [Pi.sub_apply, ← hkc, ← hkc']
            · simp
          · have hic : y i = c i := by
              by_contra hne
              exact hi ((hsupp_mem c i).mpr hne)
            have hic' : y i = c' i := by
              by_contra hne
              have : i ∈ supp c' := (hsupp_mem c' i).mpr hne
              rw [← heq] at this
              exact hi this
            simp [Pi.sub_apply, ← hic, ← hic']
        exact sub_eq_zero.mp hv0
      by_cases hcase : ∃ c ∈ T, ∃ i ∈ supp c, i ≠ i0 ∧ i ≠ i1
      · obtain ⟨c0, hc0T, i, hi_supp, hi0, hi1⟩ := hcase
        have hc0_single : supp c0 = {i} := by
          have hcard := hsupp_card c0 hc0T
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hi_supp, ?_⟩
          intro k hk
          by_contra hki
          have hsub : ({i, k} : Finset (Fin n)) ⊆ supp c0 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hi_supp
            · exact hk
          have := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hki)] at this
          omega
        -- Every support avoids `i0, i1`.
        have havoid : ∀ c ∈ T, ∀ k ∈ supp c, k ≠ i0 ∧ k ≠ i1 := by
          intro c hc k hk
          by_contra hcon
          push Not at hcon
          have hk01 : k = i0 ∨ k = i1 := by
            by_cases h : k = i0
            · exact Or.inl h
            · exact Or.inr (hcon h)
          -- `supp c = {k}` with `k ∈ {i0, i1}`.
          have hc_single : supp c = {k} := by
            have hcard := hsupp_card c hc
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨hk, ?_⟩
            intro t ht
            by_contra htk
            have hsub : ({k, t} : Finset (Fin n)) ⊆ supp c := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact hk
              · exact ht
            have := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm htk)] at this
            omega
          have hcc0 : c ≠ c0 := by
            intro h
            rw [h, hc0_single] at hc_single
            have : k = i := by
              have := congrArg (fun t : Finset (Fin n) => k ∈ t) hc_single
              simp at this
              exact this
            rcases hk01 with rfl | rfl
            · exact hi0 this.symm
            · exact hi1 this.symm
          have hvC : c0 - c ∈ C :=
            C.sub_mem (hmemT c0 hc0T).1 (hmemT c hc).1
          have hv_eq : ∀ t : Fin n, t ≠ i → t ≠ k → (c0 - c) t = 0 := by
            intro t hti htk
            have ht0 : y t = c0 t := by
              by_contra hne
              have : t ∈ supp c0 := (hsupp_mem c0 t).mpr hne
              rw [hc0_single] at this
              simp [hti] at this
            have htc : y t = c t := by
              by_contra hne
              have : t ∈ supp c := (hsupp_mem c t).mpr hne
              rw [hc_single] at this
              simp [htk] at this
            simp [Pi.sub_apply, ← ht0, ← htc]
          have hk_ne : y k ≠ c k := (hsupp_mem c k).mp hk
          have hk0 : y k = c0 k := by
            by_contra hne
            have : k ∈ supp c0 := (hsupp_mem c0 k).mpr hne
            rw [hc0_single] at this
            simp at this
            rcases hk01 with rfl | rfl
            · exact hi0 this.symm
            · exact hi1 this.symm
          have hvk_ne : (c0 - c) k ≠ 0 := by
            simp only [Pi.sub_apply, ne_eq, sub_eq_zero]
            rw [← hk0]
            exact hk_ne
          -- The `x i0 + x i1 = 0` condition kills `(c0 - c) k`.
          have hpair := ((hmem _).mp hvC).2
          rcases hk01 with rfl | rfl
          · have hvi1 : (c0 - c) i1 = 0 :=
              hv_eq i1 (Ne.symm hi1) (by
                intro h; exact h01 h.symm)
            apply hvk_ne
            funext j
            have := hpair j
            rw [show (c0 - c) i1 j = 0 from by rw [hvi1]; rfl] at this
            simpa using this
          · have hvi0 : (c0 - c) i0 = 0 :=
              hv_eq i0 (Ne.symm hi0) (by
                intro h; exact h01 h)
            apply hvk_ne
            funext j
            have := hpair j
            rw [show (c0 - c) i0 j = 0 from by rw [hvi0]; rfl] at this
            simpa using this
        have hcard_le : T.card ≤
            ((Finset.univ \ {i0, i1}).image (fun i => ({i} : Finset (Fin n)))).card := by
          apply Finset.card_le_card_of_injOn supp _ hinj
          intro c hc
          have hcard := hsupp_card c hc
          rcases Finset.eq_empty_or_nonempty (supp c) with hempty | ⟨k, hk⟩
          · -- Empty support: `c = y`, but then `c0` cannot coexist.
            exfalso
            have hcy : c = y := by
              funext t
              by_contra hne
              have : t ∈ supp c := (hsupp_mem c t).mpr (Ne.symm hne)
              rw [hempty] at this
              simp at this
            have hvC : c0 - c ∈ C :=
              C.sub_mem (hmemT c0 hc0T).1 (hmemT c hc).1
            have hvi : (c0 - c) i ≠ 0 := by
              have hi_ne : y i ≠ c0 i := (hsupp_mem c0 i).mp hi_supp
              simp only [Pi.sub_apply, ne_eq, sub_eq_zero, hcy]
              exact Ne.symm hi_ne
            apply hvi
            funext j
            have hsum := ((hmem _).mp hvC).1 j
            rw [Finset.sum_eq_single i] at hsum
            · exact hsum
            · intro t _ hti
              have ht0 : y t = c0 t := by
                by_contra hne
                have : t ∈ supp c0 := (hsupp_mem c0 t).mpr hne
                rw [hc0_single] at this
                simp [hti] at this
              simp [Pi.sub_apply, hcy, ← ht0]
            · simp
          · have hk_eq : supp c = {k} := by
              have hcard1 : (supp c).card = 1 :=
                le_antisymm hcard (Finset.card_pos.mpr ⟨k, hk⟩)
              obtain ⟨k', hk'⟩ := Finset.card_eq_one.mp hcard1
              rw [hk'] at hk
              simp at hk
              rw [hk', hk]
            rw [hk_eq]
            apply Finset.mem_image.mpr
            refine ⟨k, ?_, rfl⟩
            have hk_mem : k ∈ supp c := hk
            have hkk := havoid c hc k hk_mem
            simp [hkk.1, hkk.2]
        refine hcard_le.trans ?_
        calc ((Finset.univ \ {i0, i1}).image
              (fun i => ({i} : Finset (Fin n)))).card
            ≤ (Finset.univ \ {i0, i1}).card := Finset.card_image_le
          _ = n - 2 := by
              rw [Finset.card_sdiff]
              simp [Finset.card_pair h01]
      · push Not at hcase
        have hcard_le : T.card ≤
            ({∅, {i0}, {i1}} : Finset (Finset (Fin n))).card := by
          apply Finset.card_le_card_of_injOn supp _ hinj
          intro c hc
          have hcard := hsupp_card c hc
          rcases Finset.eq_empty_or_nonempty (supp c) with hempty | ⟨k, hk⟩
          · rw [hempty]
            simp
          · have hk_eq : supp c = {k} := by
              have hcard1 : (supp c).card = 1 :=
                le_antisymm hcard (Finset.card_pos.mpr ⟨k, hk⟩)
              obtain ⟨k', hk'⟩ := Finset.card_eq_one.mp hcard1
              rw [hk'] at hk
              simp at hk
              rw [hk', hk]
            rw [hk_eq]
            have hk_mem : k ∈ supp c := hk
            by_cases hk0 : k = i0
            · rw [hk0]; simp
            · by_cases hk1 : k = i1
              · rw [hk1]; simp
              · exact (hk1 (hcase c hc k hk_mem hk0)).elim
        refine hcard_le.trans ?_
        have h3 : ({∅, {i0}, {i1}} : Finset (Finset (Fin n))).card ≤ 3 :=
          Finset.card_le_three
        omega
    · -- Lower bound: `n - 2` codewords around the centre `y`.
      set y : Fin n → Fin s → F :=
        fun i => if i = i2 then (fun _ => 1) else 0 with hy
      set d : Fin n → (Fin n → Fin s → F) := fun k i =>
        if i = k then y i - (fun _ => 1) else y i with hd
      have hd_mem : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → d k ∈ C := by
        intro k hk0 hk1
        rw [hmem]
        constructor
        · intro j
          have hterm : ∀ i : Fin n, d k i j
              = y i j - (if i = k then 1 else 0) := by
            intro i
            by_cases hi : i = k <;> simp [hd, hi, Pi.sub_apply]
          rw [Finset.sum_congr rfl (fun i _ => hterm i),
            Finset.sum_sub_distrib]
          have hy_sum : (∑ i : Fin n, y i j) = 1 := by
            rw [Finset.sum_eq_single i2]
            · simp [hy]
            · intro i _ hi
              simp [hy, hi]
            · simp
          have hite : (∑ i : Fin n, (if i = k then (1 : F) else 0)) = 1 := by
            rw [Finset.sum_ite_eq' Finset.univ k (fun _ => (1 : F))]
            simp
          rw [hy_sum, hite, sub_self]
        · intro j
          have e0 : d k i0 j = 0 := by
            simp [hd, hk0.symm, hy, h02]
          have e1 : d k i1 j = 0 := by
            simp [hd, hk1.symm, hy, h12]
          rw [e0, e1, add_zero]
      have hd_dist : ∀ k : Fin n, hammingDist y (d k) ≤ 1 := by
        intro k
        rw [hammingDist]
        calc (Finset.univ.filter (fun i => y i ≠ d k i)).card
            ≤ ({k} : Finset (Fin n)).card := by
              apply Finset.card_le_card
              intro i hi
              rw [Finset.mem_filter] at hi
              by_contra hcon
              have hik : i ≠ k := by
                intro h; apply hcon; rw [h]
                exact Finset.mem_singleton_self k
              exact hi.2 (by simp [hd, hik])
          _ = 1 := Finset.card_singleton k
      set Tfin : Finset (Fin n → Fin s → F) :=
        ((Finset.univ.erase i0).erase i1).image d with hTfin
      have hTfin_card : Tfin.card = n - 2 := by
        rw [hTfin, Finset.card_image_of_injOn]
        · rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem]
          · simp only [Finset.card_univ, Fintype.card_fin]
            omega
          · exact Finset.mem_univ i0
          · simp [h01.symm]
        · intro a ha b hb hab
          by_contra hne
          have hda : d a a = y a - (fun _ => 1) := by simp [hd]
          have hdb : d b a = y a := by simp [hd, hne]
          have hcon := congrFun hab a
          rw [hda, hdb] at hcon
          have hj : (y a - (fun _ : Fin s => (1 : F))) ⟨0, hs⟩
              = y a ⟨0, hs⟩ := congrFun hcon ⟨0, hs⟩
          simp [Pi.sub_apply] at hj
      have hsubset : (Tfin : Set (Fin n → Fin s → F)) ⊆
          Code.closeCodewordsRel (C : Set (Fin n → Fin s → F)) y
            (1 / 2 * (1 - (LinearCode.alphabetRate C : ℝ))) := by
        intro c hc
        rw [hTfin, Finset.coe_image] at hc
        obtain ⟨k, hk, rfl⟩ := hc
        simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff,
          Set.mem_singleton_iff, Set.mem_univ, true_and] at hk
        obtain ⟨hk0, hk1⟩ := hk
        exact (hclose_iff y (d k)).mpr
          ⟨hd_mem k hk0 hk1, hd_dist k⟩
      calc ((n - 2 : ℕ) : ℕ∞) = (Tfin : Set (Fin n → Fin s → F)).encard := by
            rw [Set.encard_coe_eq_coe_finsetCard, hTfin_card]
        _ ≤ Code.Lambda (C : Set (Fin n → Fin s → F))
            (1 / 2 * (1 - (LinearCode.alphabetRate C : ℝ))) :=
            Code.encard_le_Lambda_of_subset_closeCodewordsRel hsubset

end Contribution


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
#print axioms Contribution.result
