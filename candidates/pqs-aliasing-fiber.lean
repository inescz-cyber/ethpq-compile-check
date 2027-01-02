import VCVio.OracleComp.QueryTracking.RandomOracle.Routing

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/-!
# Query-bounded aliasing price is not determined by d: fiber profile matters

Merged #6306 prices random-oracle input aliasing worst-case over all
adaptive Bool clients as `1 - |R|^(-d)`, `d = |A| - |image encode|`, with
the explicit limitation that the price is not query-bounded.  This record
closes the fixed-query-set clause for the separating witness: on
`A = Fin 4`, `B = Fin 2`, the encodings with fibers `(3,1)` and `(2,2)`
both have `d = 2`, yet for clients whose acceptance is determined by the
three queried inputs `{0,1,2}` the `(2,2)` advantage is at most
`1 - |R|⁻¹` for every such client, while a three-query fiber-constancy
client attains `1 - |R|⁻²` under `(3,1)` (and `1 - |R|⁻¹` under `(2,2)`).
So the query-bounded price depends on the fiber profile over the queried
set, not on `d` alone.  The client-mass reduction follows merged
#6225/#6306 (prior art, same pinned VCVio routing import).
-/

namespace Contribution

open OracleComp OracleSpec MeasureTheory ProbabilityTheory
open OracleComp.RandomOracleRouting
open scoped ENNReal

/-- Routed-versus-unrouted acceptance mass of a program equals the routed
table measure of its acceptance predicate (reduction as in merged #6306). -/
theorem routed_client_law {A B R : Type} [Fintype A] [Fintype B] [Fintype R]
    [MeasurableSpace (A → R)] [MeasurableSingletonClass (A → R)]
    [MeasurableSpace (B → R)] [MeasurableSingletonClass (B → R)]
    [SampleableType (B → R)] (encode : A → B)
    (program : OracleComp (A →ₒ R) Bool) :
    𝒟[(fun t => evalWithAnswerFn (QueryImpl.ofFn t) (route encode program)) <$>
        ($ᵗ (B → R))] =
      Measure.map (fun t : A → R => evalWithAnswerFn (QueryImpl.ofFn t) program)
        (Measure.map (fun g : B → R => g ∘ encode) (uniformOn Set.univ)) := by
  have : DiscreteMeasurableSpace (A → R) :=
    ⟨fun s => s.toFinite.measurableSet⟩
  have : DiscreteMeasurableSpace (B → R) :=
    ⟨fun s => s.toFinite.measurableSet⟩
  have hfun : (fun t : B → R =>
        evalWithAnswerFn (QueryImpl.ofFn t) (route encode program)) =
      (fun t : A → R => evalWithAnswerFn (QueryImpl.ofFn t) program) ∘
        (fun g : B → R => g ∘ encode) :=
    funext fun g => evalWithAnswerFn_route encode program g
  rw [hfun, evalDist_map_of_discrete,
    SampleableType.evalDist_uniformSample,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]

theorem unrouted_client_law {A R : Type} [Fintype A] [Fintype R]
    [MeasurableSpace (A → R)] [MeasurableSingletonClass (A → R)]
    [SampleableType (A → R)] (program : OracleComp (A →ₒ R) Bool) :
    𝒟[(fun t => evalWithAnswerFn (QueryImpl.ofFn t) program) <$>
        ($ᵗ (A → R))] =
      Measure.map (fun t : A → R => evalWithAnswerFn (QueryImpl.ofFn t) program)
        (uniformOn Set.univ) := by
  have : DiscreteMeasurableSpace (A → R) :=
    ⟨fun s => s.toFinite.measurableSet⟩
  rw [evalDist_map_of_discrete, SampleableType.evalDist_uniformSample]

theorem client_mass {A B R : Type} [Fintype A] [Fintype B] [Fintype R]
    [MeasurableSpace (A → R)] [MeasurableSingletonClass (A → R)]
    [MeasurableSpace (B → R)] [MeasurableSingletonClass (B → R)]
    [SampleableType (A → R)] [SampleableType (B → R)] (encode : A → B)
    (program : OracleComp (A →ₒ R) Bool) (P : (A → R) → Prop)
    [DecidablePred P]
    (h : ∀ t : A → R, evalWithAnswerFn (QueryImpl.ofFn t) program =
      decide (P t)) :
    𝒟[(fun t => evalWithAnswerFn (QueryImpl.ofFn t) (route encode program)) <$>
        ($ᵗ (B → R))] {true} =
      (Measure.map (fun g : B → R => g ∘ encode) (uniformOn Set.univ))
        {t | P t} ∧
    𝒟[(fun t => evalWithAnswerFn (QueryImpl.ofFn t) program) <$>
        ($ᵗ (A → R))] {true} =
      (uniformOn Set.univ : Measure (A → R)) {t | P t} := by
  have : DiscreteMeasurableSpace (A → R) :=
    ⟨fun s => s.toFinite.measurableSet⟩
  have hpre : (fun t : A → R =>
        evalWithAnswerFn (QueryImpl.ofFn t) program) ⁻¹' {true} =
      {t | P t} := by
    ext t
    simp [h t]
  constructor
  · rw [routed_client_law encode program,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
      hpre]
  · rw [unrouted_client_law program,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
      hpre]

theorem enn_pow_div (x : ℝ≥0∞) (hx0 : x ≠ 0) (hxT : x ≠ ⊤) (a b : ℕ) :
    x ^ a / x ^ (a + b) = (x ^ b)⁻¹ := by
  rw [pow_add, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (pow_ne_zero a hx0))
      (Or.inl (ENNReal.pow_ne_top hxT)),
    mul_assoc, mul_comm (x ^ b)⁻¹ (x ^ a), ← mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero a hx0) (ENNReal.pow_ne_top hxT),
    one_mul]

/-- Routed table mass of a predicate, as a real number. -/
noncomputable def routedMass {R : Type}
    [MeasurableSpace (Fin 4 → R)] [MeasurableSingletonClass (Fin 4 → R)]
    [MeasurableSpace (Fin 2 → R)] [MeasurableSingletonClass (Fin 2 → R)]
    (e : Fin 4 → Fin 2) (P : (Fin 4 → R) → Prop) : ℝ :=
  ((Measure.map (fun g : Fin 2 → R => g ∘ e) (uniformOn Set.univ))
    {t | P t}).toReal

/-- Unrouted table mass of a predicate, as a real number. -/
noncomputable def unroutedMass {R : Type}
    [MeasurableSpace (Fin 4 → R)] [MeasurableSingletonClass (Fin 4 → R)]
    (P : (Fin 4 → R) → Prop) : ℝ :=
  ((uniformOn Set.univ : Measure (Fin 4 → R)) {t | P t}).toReal

theorem unrouted_mass {R : Type} [Fintype R] [DecidableEq R]
    [MeasurableSpace (Fin 4 → R)] [MeasurableSingletonClass (Fin 4 → R)]
    (P : (Fin 4 → R) → Prop) [DecidablePred P] :
    (uniformOn Set.univ : Measure (Fin 4 → R)) {t | P t} =
      (Fintype.card {t : Fin 4 → R // P t} : ℝ≥0∞) /
        (Fintype.card R : ℝ≥0∞) ^ 4 := by
  classical
  rw [uniformOn_univ_apply_setOf, ← Fintype.card_subtype, Fintype.card_fun]
  simp [Fintype.card_fin]

theorem routed_mass {R : Type} [Fintype R] [DecidableEq R]
    [MeasurableSpace (Fin 4 → R)] [MeasurableSingletonClass (Fin 4 → R)]
    [MeasurableSpace (Fin 2 → R)] [MeasurableSingletonClass (Fin 2 → R)]
    (e : Fin 4 → Fin 2) (P : (Fin 4 → R) → Prop) [DecidablePred P] :
    (Measure.map (fun g : Fin 2 → R => g ∘ e) (uniformOn Set.univ))
        {t | P t} =
      (Fintype.card {g : Fin 2 → R // P (g ∘ e)} : ℝ≥0∞) /
        (Fintype.card R : ℝ≥0∞) ^ 2 := by
  classical
  have : DiscreteMeasurableSpace (Fin 4 → R) :=
    ⟨fun s => s.toFinite.measurableSet⟩
  have : DiscreteMeasurableSpace (Fin 2 → R) :=
    ⟨fun s => s.toFinite.measurableSet⟩
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (fun g : Fin 2 → R => g ∘ e) ⁻¹' {t | P t} =
      {g | P (g ∘ e)} := rfl
  rw [hpre, uniformOn_univ_apply_setOf, ← Fintype.card_subtype,
    Fintype.card_fun]
  simp [Fintype.card_fin]

/-- Tables with `t 0 = t 1`: exactly `|R|^3`. -/
theorem eq01_card {R : Type} [Fintype R] [DecidableEq R] :
    Fintype.card {t : Fin 4 → R // t 0 = t 1} = Fintype.card R ^ 3 := by
  classical
  have hequiv : {t : Fin 4 → R // t 0 = t 1} ≃ R × R × R := {
    toFun t := (t.1 0, t.1 2, t.1 3)
    invFun s := ⟨fun i => if i = 1 then s.1 else if i = 2 then s.2.1
      else if i = 3 then s.2.2 else s.1, by simp⟩
    left_inv t := by
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [t.2]
    right_inv s := by
      simp }
  rw [Fintype.card_congr hequiv]
  simp [Fintype.card_prod, pow_succ, mul_assoc]

/-- Tables with `t 0 = t 1 = t 2`: exactly `|R|^2`. -/
theorem eq012_card {R : Type} [Fintype R] [DecidableEq R] :
    Fintype.card {t : Fin 4 → R // t 0 = t 1 ∧ t 1 = t 2} =
      Fintype.card R ^ 2 := by
  classical
  have hequiv : {t : Fin 4 → R // t 0 = t 1 ∧ t 1 = t 2} ≃ R × R := {
    toFun t := (t.1 0, t.1 3)
    invFun s := ⟨fun i => if i = 3 then s.2 else s.1, by
      constructor <;> simp⟩
    left_inv t := by
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [t.2.1, t.2.2]
    right_inv s := by
      simp }
  rw [Fintype.card_congr hequiv]
  simp [Fintype.card_prod, pow_two]

theorem result {R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    [MeasurableSpace (Fin 4 → R)] [MeasurableSingletonClass (Fin 4 → R)]
    [MeasurableSpace (Fin 2 → R)] [MeasurableSingletonClass (Fin 2 → R)] :
    (∀ P : (Fin 4 → R) → Prop, ∀ [DecidablePred P],
      (∀ t t' : Fin 4 → R, t 0 = t' 0 → t 1 = t' 1 → t 2 = t' 2 →
        (P t ↔ P t')) →
      |routedMass (fun a : Fin 4 => if a.val < 2 then (0 : Fin 2) else 1) P -
        unroutedMass P| ≤ 1 - (Fintype.card R : ℝ)⁻¹) ∧
    (|routedMass (fun a : Fin 4 => if a.val = 3 then (1 : Fin 2) else 0)
          (fun t : Fin 4 → R => t 0 = t 1 ∧ t 1 = t 2) -
        unroutedMass (fun t : Fin 4 → R => t 0 = t 1 ∧ t 1 = t 2)| =
        1 - ((Fintype.card R : ℝ) ^ 2)⁻¹) ∧
    (|routedMass (fun a : Fin 4 => if a.val < 2 then (0 : Fin 2) else 1)
          (fun t : Fin 4 → R => t 0 = t 1) -
        unroutedMass (fun t : Fin 4 → R => t 0 = t 1)| =
        1 - (Fintype.card R : ℝ)⁻¹) ∧
    (∃ program : OracleComp (Fin 4 →ₒ R) Bool, ∀ t : Fin 4 → R,
      evalWithAnswerFn (QueryImpl.ofFn t) program =
        decide (t 0 = t 1 ∧ t 1 = t 2)) ∧
    (∃ program : OracleComp (Fin 4 →ₒ R) Bool, ∀ t : Fin 4 → R,
      evalWithAnswerFn (QueryImpl.ofFn t) program =
        decide (t 0 = t 1)) ∧
    (2 ≤ Fintype.card R →
      1 - (Fintype.card R : ℝ)⁻¹ < 1 - ((Fintype.card R : ℝ) ^ 2)⁻¹) := by
  classical
  set e31 : Fin 4 → Fin 2 := fun a => if a.val = 3 then 1 else 0 with he31
  set e22 : Fin 4 → Fin 2 := fun a => if a.val < 2 then 0 else 1 with he22
  have hr1 : 1 ≤ Fintype.card R := Fintype.card_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Upper bound for every {0,1,2}-determined predicate under (2,2).
    intro P _ hdet
    set r := Fintype.card R with hr
    set M := Fintype.card {g : Fin 2 → R // P (g ∘ e22)} with hM
    set N := Fintype.card {t : Fin 4 → R // P t} with hN
    have hμr : ((Measure.map (fun g : Fin 2 → R => g ∘ e22)
          (uniformOn Set.univ)) {t | P t}).toReal =
        (M : ℝ) / (r : ℝ) ^ 2 := by
      rw [routed_mass e22 P]
      simp only [ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_pow]
      rw [← hM, ← hr]
    have hμu : ((uniformOn Set.univ : Measure (Fin 4 → R))
          {t | P t}).toReal = (N : ℝ) / (r : ℝ) ^ 4 := by
      rw [unrouted_mass P]
      simp only [ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_pow]
      rw [← hN, ← hr]
    -- Injection 1: routed tables × free last coordinate ↪ accepting tables.
    have hinj1 : Function.Injective
        (fun s : {g : Fin 2 → R // P (g ∘ e22)} × R =>
          (⟨Function.update (s.1.1 ∘ e22) 3 s.2, by
            apply (hdet _ (s.1.1 ∘ e22) ?_ ?_ ?_).mpr s.1.2 <;>
              rw [Function.update_of_ne (by decide)]⟩ :
            {t : Fin 4 → R // P t})) := by
      intro s s' h
      have hfun : Function.update (s.1.1 ∘ e22) 3 s.2 =
          Function.update (s'.1.1 ∘ e22) 3 s'.2 := congrArg Subtype.val h
      have h2 : s.2 = s'.2 := by
        have := congrFun hfun 3
        simpa [Function.update_self] using this
      have hg : s.1.1 = s'.1.1 := by
        funext b
        fin_cases b
        · have := congrFun hfun 0
          simpa [Function.update_of_ne, he22] using this
        · have := congrFun hfun 2
          simpa [Function.update_of_ne, he22] using this
      exact Prod.ext (Subtype.ext hg) h2
    have hNge : r * M ≤ N := by
      have h := Fintype.card_le_of_injective _ hinj1
      rwa [Fintype.card_prod, mul_comm] at h
    -- Injection 2: accepting tables with t 0 = t 1 ↪ routed tables × R.
    have hinj2 : Function.Injective
        (fun t : {t : Fin 4 → R // P t ∧ t 0 = t 1} =>
          ((⟨fun b => if b = 0 then t.1 0 else t.1 2, by
            apply (hdet _ t.1 ?_ ?_ ?_).mpr t.2.1 <;>
              simp [he22, t.2.2]⟩ :
            {g : Fin 2 → R // P (g ∘ e22)}), t.1 3)) := by
      intro t t' h
      have hg := congrArg (fun s => s.1.1) h
      have h3 : t.1 3 = t'.1 3 := congrArg Prod.snd h
      have h0 : t.1 0 = t'.1 0 := by
        have := congrFun hg 0
        simpa using this
      have h2 : t.1 2 = t'.1 2 := by
        have := congrFun hg 1
        simpa using this
      apply Subtype.ext
      funext i
      fin_cases i
      · exact h0
      · show t.1 1 = t'.1 1
        rw [← t.2.2, ← t'.2.2]; exact h0
      · exact h2
      · exact h3
    have hAle : Fintype.card {t : Fin 4 → R // P t ∧ t 0 = t 1} ≤ r * M := by
      have h := Fintype.card_le_of_injective _ hinj2
      rwa [Fintype.card_prod, mul_comm] at h
    have hBle : Fintype.card {t : Fin 4 → R // P t ∧ ¬ t 0 = t 1} ≤
        r ^ 4 - r ^ 3 := by
      have hle : Fintype.card {t : Fin 4 → R // P t ∧ ¬ t 0 = t 1} ≤
          Fintype.card {t : Fin 4 → R // ¬ t 0 = t 1} :=
        Fintype.card_le_of_injective
          (fun t => (⟨t.1, t.2.2⟩ : {t : Fin 4 → R // ¬ t 0 = t 1}))
          (fun t t' h => Subtype.ext (by
            simpa using congrArg Subtype.val h))
      have hcompl : Fintype.card {t : Fin 4 → R // ¬ t 0 = t 1} =
          r ^ 4 - r ^ 3 := by
        rw [Fintype.card_subtype_compl (fun t : Fin 4 → R => t 0 = t 1),
          eq01_card, Fintype.card_fun]
        simp [Fintype.card_fin, hr]
      omega
    have hsplit : Fintype.card {t : Fin 4 → R // P t ∧ t 0 = t 1} +
        Fintype.card {t : Fin 4 → R // P t ∧ ¬ t 0 = t 1} = N := by
      rw [hN]
      simp only [Fintype.card_subtype]
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter P) (p := fun t : Fin 4 → R => t 0 = t 1)
      have e1 : Finset.univ.filter (fun t => P t ∧ t 0 = t 1) =
          (Finset.univ.filter P).filter (fun t : Fin 4 → R => t 0 = t 1) := by
        simp [Finset.filter_filter, and_comm]
      have e2 : Finset.univ.filter (fun t => P t ∧ ¬ t 0 = t 1) =
          (Finset.univ.filter P).filter (fun t => ¬ t 0 = t 1) := by
        simp [Finset.filter_filter, and_comm]
      rw [e1, e2]
      exact h
    have hNle : N ≤ r * M + (r ^ 4 - r ^ 3) := by omega
    have hMle : M ≤ r ^ 2 := by
      have h : M ≤ Fintype.card (Fin 2 → R) :=
        Fintype.card_subtype_le _
      rw [Fintype.card_fun] at h
      simp only [Fintype.card_fin] at h
      exact h
    -- Real algebra.
    have hx : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hx0 : (0 : ℝ) < r := by linarith
    have hMr : (M : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hMle
    have hNgeR : (r : ℝ) * M ≤ N := by exact_mod_cast hNge
    have hNleR : (N : ℝ) ≤ (r : ℝ) * M + ((r : ℝ) ^ 4 - (r : ℝ) ^ 3) := by
      have hsub : r ^ 3 ≤ r ^ 4 :=
        Nat.pow_le_pow_right hr1 (by norm_num)
      have hcast : ((r ^ 4 - r ^ 3 : ℕ) : ℝ) = (r : ℝ) ^ 4 - (r : ℝ) ^ 3 := by
        rw [Nat.cast_sub hsub]
        simp
      have h2 : (N : ℝ) ≤ ((r * M + (r ^ 4 - r ^ 3) : ℕ) : ℝ) := by
        exact_mod_cast hNle
      rwa [Nat.cast_add, Nat.cast_mul, hcast] at h2
    have hprod : (0 : ℝ) ≤ ((r : ℝ) - 1) * ((r : ℝ) * ((r : ℝ) ^ 2 - M)) :=
      mul_nonneg (sub_nonneg.mpr hx)
        (mul_nonneg hx0.le (by linarith))
    unfold routedMass unroutedMass
    rw [hμr, hμu, abs_le]
    constructor
    · have key : (N : ℝ) - M * (r : ℝ) ^ 2 ≤ ((r : ℝ) - 1) * (r : ℝ) ^ 3 := by
        have hneg : (0 : ℝ) ≤ (M : ℝ) * ((r : ℝ) * ((r : ℝ) - 1)) :=
          mul_nonneg (by positivity) (mul_nonneg hx0.le (by linarith))
        nlinarith [hNleR, hneg]
      have hdiv : (N : ℝ) / (r : ℝ) ^ 4 - M / (r : ℝ) ^ 2 ≤
          1 - (r : ℝ)⁻¹ := by
        have e1 : (N : ℝ) / (r : ℝ) ^ 4 - M / (r : ℝ) ^ 2 =
            ((N : ℝ) - M * (r : ℝ) ^ 2) / (r : ℝ) ^ 4 := by
          field_simp
        have e2 : (1 : ℝ) - (r : ℝ)⁻¹ =
            (((r : ℝ) - 1) * (r : ℝ) ^ 3) / (r : ℝ) ^ 4 := by
          field_simp
        rw [e1, e2]
        gcongr
      linarith
    · have key : M * (r : ℝ) ^ 2 - N ≤ ((r : ℝ) - 1) * (r : ℝ) ^ 3 := by
        have hle2 : (M : ℝ) * ((r : ℝ) * ((r : ℝ) - 1)) ≤
            (r : ℝ) ^ 2 * ((r : ℝ) * ((r : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hMr
            (mul_nonneg hx0.le (by linarith))
        nlinarith [hNgeR, hle2]
      have e1 : (M : ℝ) / (r : ℝ) ^ 2 - N / (r : ℝ) ^ 4 =
          (M * (r : ℝ) ^ 2 - (N : ℝ)) / (r : ℝ) ^ 4 := by
        field_simp
      have e2 : (1 : ℝ) - (r : ℝ)⁻¹ =
          (((r : ℝ) - 1) * (r : ℝ) ^ 3) / (r : ℝ) ^ 4 := by
        field_simp
      rw [e1, e2]
      gcongr
  · -- Attainment under (3,1) for the fiber-constancy predicate.
    have hrouted : (Measure.map (fun g : Fin 2 → R => g ∘ e31)
          (uniformOn Set.univ)) {t | t 0 = t 1 ∧ t 1 = t 2} = 1 := by
      have : DiscreteMeasurableSpace (Fin 4 → R) :=
        ⟨fun s => s.toFinite.measurableSet⟩
      have : DiscreteMeasurableSpace (Fin 2 → R) :=
        ⟨fun s => s.toFinite.measurableSet⟩
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      have hpre : (fun g : Fin 2 → R => g ∘ e31) ⁻¹'
            {t | t 0 = t 1 ∧ t 1 = t 2} = Set.univ := by
        ext g
        simp [he31]
      rw [hpre]
      simp
    have hunrouted : (uniformOn Set.univ : Measure (Fin 4 → R))
          {t | t 0 = t 1 ∧ t 1 = t 2} =
        ((Fintype.card R : ℝ≥0∞) ^ 2)⁻¹ := by
      rw [unrouted_mass, eq012_card]
      push_cast
      rw [show (4 : ℕ) = 2 + 2 from rfl]
      exact enn_pow_div _ (by exact_mod_cast Fintype.card_pos.ne')
        (by simp) 2 2
    show |((Measure.map (fun g : Fin 2 → R => g ∘ e31)
          (uniformOn Set.univ)) {t | t 0 = t 1 ∧ t 1 = t 2}).toReal -
        ((uniformOn Set.univ : Measure (Fin 4 → R))
          {t | t 0 = t 1 ∧ t 1 = t 2}).toReal| =
        1 - ((Fintype.card R : ℝ) ^ 2)⁻¹
    rw [hrouted, hunrouted]
    simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast]
    rw [abs_of_nonneg]
    have hle : ((Fintype.card R : ℝ) ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      have h1 : (1 : ℝ) ≤ Fintype.card R := by exact_mod_cast hr1
      nlinarith
    linarith
  · -- Attainment under (2,2) for the first-pair equality predicate.
    have hrouted : (Measure.map (fun g : Fin 2 → R => g ∘ e22)
          (uniformOn Set.univ)) {t | t 0 = t 1} = 1 := by
      have : DiscreteMeasurableSpace (Fin 4 → R) :=
        ⟨fun s => s.toFinite.measurableSet⟩
      have : DiscreteMeasurableSpace (Fin 2 → R) :=
        ⟨fun s => s.toFinite.measurableSet⟩
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      have hpre : (fun g : Fin 2 → R => g ∘ e22) ⁻¹'
            {t | t 0 = t 1} = Set.univ := by
        ext g
        simp [he22]
      rw [hpre]
      simp
    have hunrouted : (uniformOn Set.univ : Measure (Fin 4 → R))
          {t | t 0 = t 1} = (Fintype.card R : ℝ≥0∞)⁻¹ := by
      rw [unrouted_mass, eq01_card]
      push_cast
      rw [show (4 : ℕ) = 3 + 1 from rfl]
      have h := enn_pow_div (Fintype.card R : ℝ≥0∞)
        (by exact_mod_cast Fintype.card_pos.ne') (by simp) 3 1
      simpa using h
    show |((Measure.map (fun g : Fin 2 → R => g ∘ e22)
          (uniformOn Set.univ)) {t | t 0 = t 1}).toReal -
        ((uniformOn Set.univ : Measure (Fin 4 → R)) {t | t 0 = t 1}).toReal| =
        1 - (Fintype.card R : ℝ)⁻¹
    rw [hrouted, hunrouted]
    simp only [ENNReal.toReal_one, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    rw [abs_of_nonneg]
    have hle : (Fintype.card R : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      exact_mod_cast hr1
    linarith
  · exact ⟨do
      let x ← (Fin 4 →ₒ R).query 0
      let y ← (Fin 4 →ₒ R).query 1
      let z ← (Fin 4 →ₒ R).query 2
      pure (decide (x = y ∧ y = z)), fun t => rfl⟩
  · exact ⟨do
      let x ← (Fin 4 →ₒ R).query 0
      let y ← (Fin 4 →ₒ R).query 1
      let _z ← (Fin 4 →ₒ R).query 2
      pure (decide (x = y)), fun t => rfl⟩
  · intro h2
    have hx : (2 : ℝ) ≤ Fintype.card R := by exact_mod_cast h2
    have hpos : (0 : ℝ) < Fintype.card R := by linarith
    have hlt : ((Fintype.card R : ℝ) ^ 2)⁻¹ < (Fintype.card R : ℝ)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hpos]
      nlinarith
    linarith

end Contribution


#print axioms Contribution.result

open Lean in
run_cmd do
  let info ← getConstInfo ``Contribution.result
  let s ← Elab.Command.liftTermElabM <|
    withOptions (fun o => o.setBool `pp.all true)
      (PrettyPrinter.ppExpr info.type)
  logInfo m!"CANONICAL_PPALL_BYTES={s.pretty.toUTF8.size}"
