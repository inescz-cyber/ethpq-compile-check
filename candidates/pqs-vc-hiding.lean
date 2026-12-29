import VCVio.CryptoFoundations.VectorCommitment.Hiding

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Contribution

open OracleComp OracleSpec VectorCommitment MeasureTheory
open scoped ENNReal

/-- Query the single oracle input. -/
private def ask (ℓ : ℕ) : OracleComp (unifSpec + (Unit →ₒ Fin (ℓ + 1))) (Fin (ℓ + 1)) :=
  liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ()))

/-- A set of `q` positions avoiding position `0`, for `q < ℓ`. -/
private def QOf (ℓ q : ℕ) (hq : q < ℓ) : Finset (Fin ℓ) :=
  Finset.univ.image (fun i : Fin q => ⟨i.val + 1, by have hi := i.isLt; omega⟩)

private lemma card_QOf (ℓ q : ℕ) (hq : q < ℓ) : (QOf ℓ q hq).card = q := by
  rw [QOf, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    simp only [Fin.mk.injEq] at hij
    exact Fin.ext (by omega)

private lemma zero_notMem_QOf (ℓ q : ℕ) (hq : q < ℓ) (hℓ : 1 ≤ ℓ) :
    (⟨0, hℓ⟩ : Fin ℓ) ∉ QOf ℓ q hq := by
  simp [QOf]

/-- The sharpness scheme: commit queries the oracle, obtaining `r` uniform in
`Fin (ℓ + 1)`, and stores `r` with the first message bit; opening a set `Q`
leaks that bit exactly when `|Q| = r` and `0 ∉ Q`. -/
private def vcOf (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    VectorCommitment Unit (Fin (ℓ + 1)) Bool Unit (Fin (ℓ + 1) × Bool)
      (Option Bool) ℓ where
  commit m := do
    let r ← ask ℓ
    return ((), (r, m ⟨0, hℓ⟩))
  opening Q td := pure (if Q.card = td.1.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q
    then some td.2 else none)
  check _ _ _ := pure true

/-- The simulator: query the oracle; on the leak event guess the bit uniformly,
else return `none`, matching the real opening's shape. -/
private def simOf (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    HidingSimulator Unit (Fin (ℓ + 1)) Bool Unit (Option Bool) ℓ :=
  fun Q _ => do
    let r ← ask ℓ
    if Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q then do
      let b ← liftM ($ᵗ Bool : ProbComp Bool)
      return ((), some b)
    else return ((), none)

/-- The adaptive adversary: query `r`; if `r < ℓ` open `r` positions avoiding
`0` with messages differing only at `0`, and output the leaked bit; else open
everything with equal messages. -/
private def advOf (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    TwoMessageHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit (Option Bool) ℓ where
  State := Unit
  choose := do
    let r ← ask ℓ
    if hr : r.val < ℓ then
      return (fun _ => false, fun i => decide (i = ⟨0, hℓ⟩), QOf ℓ r.val hr, ())
    else
      return (fun _ => false, fun _ => false, Finset.univ, ())
  distinguish _ _ pf := pure (decide (pf = some true))

/-- The per-size attainment adversary for `q < ℓ`: open `q` positions avoiding
`0`, commit to the constant-`true` message, output whether the proof is
`some true`. -/
private def attainOf (ℓ q : ℕ) (hq : q < ℓ) :
    SimulationHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit (Option Bool) ℓ where
  State := Unit
  choose := pure (fun _ => true, QOf ℓ q hq, ())
  distinguish _ _ pf := pure (decide (pf = some true))

/-- Probability of `true` after a bind, as a lintegral. -/
private lemma prob_true_bind {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (oa : ProbComp α) (ob : α → ProbComp Bool) :
    𝒟[oa >>= ob] {true} = ∫⁻ x, 𝒟[ob x] {true} ∂𝒟[oa] := by
  rw [evalDist_bind_of_discrete]
  exact Measure.bind_apply (measurableSet_singleton true)
    Measurable.of_discrete.aemeasurable

/-- Query bounds for the simulator: one oracle query, then coins only. -/
private lemma simOf_makesAtMostQueries (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (simOf ℓ hℓ).MakesAtMostQueries 1 := by
  intro Q ans
  simp only [simOf, ask]
  refine isQueryBoundP_bind (n := 1) (m := 0) ?_ ?_
  · rw [isQueryBoundP_query_iff]
    intro _
    exact Nat.one_pos
  · intro r _
    by_cases h : Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q <;> simp only [h, ite_false]
    · refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
      · exact (isQueryBoundP_congr_pred (fun t => by cases t <;> simp)).mpr
          (isQueryBoundP_liftM_isRight _)
      · intro b _
        exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

/-- Query bound for the adaptive adversary: one oracle query. -/
private lemma advOf_makesAtMostQueries (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (advOf ℓ hℓ).MakesAtMostQueries 1 := by
  intro cm pf
  refine isQueryBoundP_bind (n := 1) (m := 0) ?_ ?_
  · simp only [advOf, ask]
    refine isQueryBoundP_bind (n := 1) (m := 0) ?_ ?_
    · rw [isQueryBoundP_query_iff]
      intro _
      exact Nat.one_pos
    · intro r _
      by_cases hr : r.val < ℓ <;> simp only [hr, dite_eq_left]
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
  · intro c _
    exact isQueryBoundP_pure _ _ _

/-- The attainment adversary makes no oracle queries. -/
private lemma attainOf_makesAtMostQueries (ℓ q : ℕ) (hq : q < ℓ) :
    (attainOf ℓ q hq).MakesAtMostQueries 0 := by
  intro cm pf
  simp only [attainOf, pure_bind]
  exact isQueryBoundP_pure _ _ _

/-- The attainment adversary opens exactly `q` positions. -/
private lemma attainOf_opensExactly (ℓ q : ℕ) (hq : q < ℓ) :
    (attainOf ℓ q hq).OpensExactly q := by
  intro c hc
  rw [show (attainOf ℓ q hq).choose =
      pure ((fun _ => true, QOf ℓ q hq, ()) :
        (Fin ℓ → Bool) × Finset (Fin ℓ) × (attainOf ℓ q hq).State) from rfl,
    support_pure, Set.mem_singleton_iff] at hc
  obtain rfl := hc
  exact card_QOf ℓ q hq

/-- Averaging over a uniform `Fin (ℓ + 1)` sample. -/
private lemma lintegral_uniformFin (ℓ : ℕ) (f : Fin (ℓ + 1) → ℝ≥0∞) :
    ∫⁻ r, f r ∂𝒟[($ᵗ Fin (ℓ + 1) : ProbComp (Fin (ℓ + 1)))] =
      ((ℓ + 1 : ℝ≥0∞))⁻¹ * ∑ r, f r := by
  rw [SampleableType.evalDist_uniformSample,
    ProbabilityTheory.lintegral_uniformOn_univ, Fintype.card_fin]
  push_cast
  rw [div_eq_mul_inv, mul_comm]

/-- Averaging over a uniform `Bool` sample. -/
private lemma lintegral_uniformBool (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂𝒟[($ᵗ Bool : ProbComp Bool)] = (f true + f false) / 2 := by
  rw [SampleableType.evalDist_uniformSample,
    ProbabilityTheory.lintegral_uniformOn_univ, Fintype.sum_bool]
  simp [add_comm]

/-- Presampling the single oracle answer: running a computation in the random
oracle model either uses the cached answer, or averages over the uniform
answer with the oracle fixed to that answer. -/
private lemma presample (ℓ : ℕ)
    (oa : OracleComp (unifSpec + (Unit →ₒ Fin (ℓ + 1))) Bool)
    (cache : (Unit →ₒ Fin (ℓ + 1)).QueryCache) :
    𝒟[(simulateQ (Unit →ₒ Fin (ℓ + 1)).romImpl oa).run' cache] {true} =
      match cache.toFn () with
      | some r => 𝒟[simulateQ (fixedOracleImpl (fun _ => r)) oa] {true}
      | none => ((ℓ + 1 : ℝ≥0∞))⁻¹ *
          ∑ r, 𝒟[simulateQ (fixedOracleImpl (fun _ => r)) oa] {true} := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure x =>
    cases hc : cache.toFn () with
    | some r =>
      change 𝒟[(pure x : ProbComp Bool)] {true} = _
      simp [simulateQ_pure]
    | none =>
      have hsum : ∑ _r : Fin (ℓ + 1), 𝒟[(pure x : ProbComp Bool)] {true} =
          (ℓ + 1 : ℝ≥0∞) * 𝒟[(pure x : ProbComp Bool)] {true} := by
        rw [Finset.sum_const, Finset.card_univ]
        simp [nsmul_eq_mul]
      change 𝒟[(pure x : ProbComp Bool)] {true} = _
      simp only [simulateQ_pure]
      rw [hsum, ← mul_assoc,
        ENNReal.inv_mul_cancel (a := (ℓ : ℝ≥0∞) + 1) (by simp)
          (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩),
        one_mul]
  | query_bind t k ih =>
    cases t with
    | inl n =>
      have hL : (simulateQ (Unit →ₒ Fin (ℓ + 1)).romImpl
            (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inl n)) >>= k)).run'
            cache =
          (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= fun u =>
            (simulateQ (Unit →ₒ Fin (ℓ + 1)).romImpl (k u)).run' cache := by
        have hrun : ((Unit →ₒ Fin (ℓ + 1)).romImpl (Sum.inl n)).run cache =
            (fun u => (u, cache)) <$>
              (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) :=
          roSim.run_apply_inl _ n cache
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run', StateT.run_bind,
          hrun, map_bind, bind_map_left]
      rw [hL, prob_true_bind]
      cases hc : cache.toFn () with
      | some r =>
        have hR : simulateQ (fixedOracleImpl (fun _ => r))
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inl n)) >>= k) =
            (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= fun u =>
              simulateQ (fixedOracleImpl (fun _ => r)) (k u) := by
          have hfix : fixedOracleImpl (fun _ => r) (Sum.inl n) =
              (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
          simp only [simulateQ_bind, simulateQ_spec_query, hfix]
        change _ = 𝒟[simulateQ (fixedOracleImpl (fun _ => r))
          (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inl n)) >>= k)] {true}
        rw [hR, prob_true_bind]
        apply lintegral_congr
        intro u
        rw [ih u cache, hc]
      | none =>
        have hR : ∀ r : Fin (ℓ + 1), simulateQ (fixedOracleImpl (fun _ => r))
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inl n)) >>= k) =
            (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= fun u =>
              simulateQ (fixedOracleImpl (fun _ => r)) (k u) := by
          intro r
          have hfix : fixedOracleImpl (fun _ => r) (Sum.inl n) =
              (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
          simp only [simulateQ_bind, simulateQ_spec_query, hfix]
        change _ = ((ℓ + 1 : ℝ≥0∞))⁻¹ * ∑ r,
          𝒟[simulateQ (fixedOracleImpl (fun _ => r))
            (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inl n)) >>= k)] {true}
        simp only [hR, prob_true_bind]
        rw [← MeasureTheory.lintegral_finsetSum _ (fun r _ => Measurable.of_discrete),
          ← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
        apply lintegral_congr
        intro u
        rw [ih u cache, hc]
    | inr u =>
      obtain rfl : u = () := Subsingleton.elim u ()
      cases hc : cache.toFn () with
      | some r =>
        have hL : (simulateQ (Unit →ₒ Fin (ℓ + 1)).romImpl
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ())) >>= k)).run'
              cache =
            (simulateQ (Unit →ₒ Fin (ℓ + 1)).romImpl (k r)).run' cache := by
          have hrun : ((Unit →ₒ Fin (ℓ + 1)).romImpl (Sum.inr ())).run cache =
              pure (r, cache) :=
            QueryImpl.withCaching_run_some _ hc
          simp only [simulateQ_bind, simulateQ_spec_query, StateT.run', StateT.run_bind,
            hrun, pure_bind]
        have hR : simulateQ (fixedOracleImpl (fun _ => r))
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ())) >>= k) =
            simulateQ (fixedOracleImpl (fun _ => r)) (k r) := by
          have hfix : fixedOracleImpl (fun _ => r) (Sum.inr ()) =
              (pure r : ProbComp (Fin (ℓ + 1))) := rfl
          simp only [simulateQ_bind, simulateQ_spec_query, hfix, pure_bind]
        change _ = 𝒟[simulateQ (fixedOracleImpl (fun _ => r))
          (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ())) >>= k)] {true}
        rw [hL, ih r cache, hc, hR]
      | none =>
        have hL : (simulateQ (Unit →ₒ Fin (ℓ + 1)).romImpl
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ())) >>= k)).run'
              cache =
            ($ᵗ Fin (ℓ + 1) : ProbComp (Fin (ℓ + 1))) >>= fun r =>
              (simulateQ (Unit →ₒ Fin (ℓ + 1)).romImpl (k r)).run'
                (cache.cacheQuery () r) := by
          have hrun : ((Unit →ₒ Fin (ℓ + 1)).romImpl (Sum.inr ())).run cache =
              (fun u => (u, cache.cacheQuery () u)) <$>
                ($ᵗ Fin (ℓ + 1) : ProbComp (Fin (ℓ + 1))) :=
            QueryImpl.withCaching_run_none _ hc
          simp only [simulateQ_bind, simulateQ_spec_query, StateT.run', StateT.run_bind,
            hrun, map_bind, bind_map_left]
        have hR : ∀ r : Fin (ℓ + 1), simulateQ (fixedOracleImpl (fun _ => r))
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ())) >>= k) =
            simulateQ (fixedOracleImpl (fun _ => r)) (k r) := by
          intro r
          have hfix : fixedOracleImpl (fun _ => r) (Sum.inr ()) =
              (pure r : ProbComp (Fin (ℓ + 1))) := rfl
          simp only [simulateQ_bind, simulateQ_spec_query, hfix, pure_bind]
        change _ = ((ℓ + 1 : ℝ≥0∞))⁻¹ * ∑ r,
          𝒟[simulateQ (fixedOracleImpl (fun _ => r))
            (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ())) >>= k)] {true}
        rw [hL, prob_true_bind, lintegral_uniformFin]
        simp only [hR]
        congr 1
        apply Finset.sum_congr rfl
        intro r _
        rw [ih r (cache.cacheQuery () r),
          OracleSpec.QueryCache.cacheQuery_self]

/-- Support of a simulation is contained in the support of the original
computation: every query answer is possible in the original. -/
private lemma support_simulateQ_subset {ι : Type} {spec : OracleSpec ι}
    {α : Type} (impl : QueryImpl spec ProbComp) (oa : OracleComp spec α) :
    support (simulateQ impl oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [simulateQ_pure]
  | query_bind t k ih =>
    intro c hc
    rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hc
    obtain ⟨u, -, hc⟩ := hc
    exact mem_support_bind_iff.mpr
      ⟨u, by rw [OracleComp.support_query]; trivial, ih u hc⟩

/-- Almost every output of a probabilistic computation lies in its support. -/
private lemma ae_mem_support {α : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (oa : ProbComp α) :
    ∀ᵐ x ∂𝒟[oa], x ∈ support oa := by
  rw [ae_iff]
  have h1 : 𝒟[oa] {x | x ∈ support oa} = 1 :=
    (OracleComp.evalDist_apply_setOf_eq_one_iff_forall_mem_support oa _).mpr
      fun x hx => hx
  have hcompl : {x | ¬ x ∈ support oa} = {x | x ∈ support oa}ᶜ := rfl
  rw [hcompl, measure_compl MeasurableSet.of_discrete (by rw [h1]; exact ENNReal.one_ne_top),
    h1]
  exact ENNReal.sub_eq_zero_iff_le.mpr (evalDist_apply_univ_le_one oa)

/-- `absDiff` of lintegrals is at most the lintegral of `absDiff`. -/
private lemma absDiff_lintegral_le {α : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) (f g : α → ℝ≥0∞) :
    ENNReal.absDiff (∫⁻ a, f a ∂μ) (∫⁻ a, g a ∂μ) ≤
      ∫⁻ a, ENNReal.absDiff (f a) (g a) ∂μ := by
  rw [ENNReal.absDiff_le_iff]
  constructor
  · calc ∫⁻ a, f a ∂μ ≤ ∫⁻ a, g a + ENNReal.absDiff (f a) (g a) ∂μ :=
        lintegral_mono fun a => (ENNReal.absDiff_le_iff.mp (le_refl _)).1
      _ = (∫⁻ a, g a ∂μ) + ∫⁻ a, ENNReal.absDiff (f a) (g a) ∂μ :=
        MeasureTheory.lintegral_add_left Measurable.of_discrete _
  · calc ∫⁻ a, g a ∂μ ≤ ∫⁻ a, f a + ENNReal.absDiff (f a) (g a) ∂μ :=
        lintegral_mono fun a => (ENNReal.absDiff_le_iff.mp (le_refl _)).2
      _ = (∫⁻ a, f a ∂μ) + ∫⁻ a, ENNReal.absDiff (f a) (g a) ∂μ :=
        MeasureTheory.lintegral_add_left Measurable.of_discrete _

/-- A value in `[0, 1]` is within `1 / 2` of its average with another value
in `[0, 1]`. -/
private lemma absDiff_avg_half_le {x y : ℝ≥0∞} (hx : x ≤ 1) (hy : y ≤ 1) :
    ENNReal.absDiff x ((x + y) / 2) ≤ 1 / 2 := by
  rw [ENNReal.absDiff_le_iff]
  constructor
  · rw [← ENNReal.div_add_div_same,
      ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    calc x * 2 = x + x := by rw [mul_two]
      _ ≤ x + 1 := by gcongr
      _ ≤ x + y + 1 := by
          have h : (1 : ℝ≥0∞) ≤ y + 1 := le_add_of_nonneg_left (zero_le y)
          calc x + 1 ≤ x + (y + 1) := by gcongr
            _ = x + y + 1 := by rw [add_assoc]
  · rw [ENNReal.div_le_iff_le_mul (by norm_num) (by norm_num)]
    calc x + y ≤ x + 1 := by gcongr
      _ ≤ x + x + 1 := by
          have h : (0 : ℝ≥0∞) ≤ x := zero_le x
          calc x + 1 = x + (0 + 1) := by rw [zero_add]
            _ ≤ x + (x + 1) := by gcongr
            _ = x + x + 1 := by rw [add_assoc]
      _ = (x + 1 / 2) * 2 := by
          rw [add_mul, mul_two]
          norm_num
end Contribution
