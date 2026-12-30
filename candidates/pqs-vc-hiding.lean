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
      | some r => 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) oa] {true}
      | none => ((ℓ + 1 : ℝ≥0∞))⁻¹ *
          ∑ r, 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) oa] {true} := by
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
        change (fun x => x.1) <$>
            ((simulateQ (Unit →ₒ Fin (ℓ + 1)).romImpl
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inl n)) >>= k)).run
              cache) = _
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hrun]
        simp only [map_bind, bind_map_left, StateT.run']
        rfl
      rw [hL, prob_true_bind]
      cases hc : cache.toFn () with
      | some r =>
        have hR : simulateQ (fixedOracleImpl (fun _ : Unit => r))
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inl n)) >>= k) =
            (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= fun u =>
              simulateQ (fixedOracleImpl (fun _ : Unit => r)) (k u) := by
          have hfix : fixedOracleImpl (fun _ : Unit => r) (Sum.inl n) =
              (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
          simp only [simulateQ_bind, simulateQ_spec_query, hfix]
          congr 1
        change _ = 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
          (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inl n)) >>= k)] {true}
        rw [hR, prob_true_bind]
        apply lintegral_congr
        intro u
        rw [ih u cache, hc]
      | none =>
        have hR : ∀ r : Fin (ℓ + 1), simulateQ (fixedOracleImpl (fun _ : Unit => r))
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inl n)) >>= k) =
            (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= fun u =>
              simulateQ (fixedOracleImpl (fun _ : Unit => r)) (k u) := by
          intro r
          have hfix : fixedOracleImpl (fun _ : Unit => r) (Sum.inl n) =
              (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
          simp only [simulateQ_bind, simulateQ_spec_query, hfix]
          congr 1
        change _ = ((ℓ + 1 : ℝ≥0∞))⁻¹ * ∑ r,
          𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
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
          change (fun x => x.1) <$>
              ((simulateQ (Unit →ₒ Fin (ℓ + 1)).romImpl
                (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ())) >>= k)).run
                cache) = _
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hrun]
          simp only [pure_bind, StateT.run']
          rfl
        have hR : simulateQ (fixedOracleImpl (fun _ : Unit => r))
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ())) >>= k) =
            simulateQ (fixedOracleImpl (fun _ : Unit => r)) (k r) := by
          have hfix : fixedOracleImpl (fun _ : Unit => r) (Sum.inr ()) =
              (pure r : ProbComp (Fin (ℓ + 1))) := rfl
          simp only [simulateQ_bind, simulateQ_spec_query, hfix, pure_bind]
        change _ = 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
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
          change (fun x => x.1) <$>
              ((simulateQ (Unit →ₒ Fin (ℓ + 1)).romImpl
                (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ())) >>= k)).run
                cache) = _
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hrun]
          simp only [map_bind, bind_map_left, StateT.run']
          rfl
        have hR : ∀ r : Fin (ℓ + 1), simulateQ (fixedOracleImpl (fun _ : Unit => r))
              (liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ())) >>= k) =
            simulateQ (fixedOracleImpl (fun _ : Unit => r)) (k r) := by
          intro r
          have hfix : fixedOracleImpl (fun _ : Unit => r) (Sum.inr ()) =
              (pure r : ProbComp (Fin (ℓ + 1))) := rfl
          simp only [simulateQ_bind, simulateQ_spec_query, hfix, pure_bind]
        change _ = ((ℓ + 1 : ℝ≥0∞))⁻¹ * ∑ r,
          𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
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
    exact (mem_support_bind_iff _ _ _).mpr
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
  exact tsub_eq_zero_iff_le.mpr (evalDist_apply_univ_le_one oa)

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
  · rw [ENNReal.div_add_div_same,
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    calc x * 2 = x + x := by rw [mul_two]
      _ ≤ x + 1 := by gcongr
      _ ≤ x + y + 1 := by
          have h1 : (1 : ℝ≥0∞) ≤ y + 1 := le_add_self
          calc x + 1 ≤ x + (y + 1) := by gcongr
            _ = x + y + 1 := by rw [add_assoc]
  · rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    calc x + y ≤ x + 1 := by gcongr
      _ ≤ x + x + 1 := by
          have h1 : (1 : ℝ≥0∞) ≤ x + 1 := le_add_self
          calc x + 1 ≤ x + (x + 1) := by gcongr
            _ = x + x + 1 := by rw [add_assoc]
      _ = (x + 1 / 2) * 2 := by
          rw [add_mul, mul_two, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

set_option linter.style.haveILetI false in
/-- Fixed-answer simulation bound: with the oracle answer fixed to `r`, the
real and ideal worlds differ by at most `1 / 2`, and only when `r` equals the
opening size `q < ℓ` (the leak event). -/
private lemma sim_fixed_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (q : ℕ)
    (adv : SimulationHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit (Option Bool) ℓ)
    (hq : adv.OpensExactly q) (r : Fin (ℓ + 1)) :
    ENNReal.absDiff
        (𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
          ((vcOf ℓ hℓ).simulationHidingRealExperiment adv)] {true})
        (𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
          (simulationHidingIdealExperiment (simOf ℓ hℓ) adv)] {true}) ≤
      if r.val = q ∧ q < ℓ then 1 / 2 else 0 := by
  classical
  letI : MeasurableSpace ((Fin ℓ → Bool) × Finset (Fin ℓ) × adv.State) := ⊤
  letI : DiscreteMeasurableSpace ((Fin ℓ → Bool) × Finset (Fin ℓ) × adv.State) :=
    ⟨fun s => trivial⟩
  -- Distinguisher probability given state and proof.
  set D : adv.State → Option Bool → ℝ≥0∞ := fun st pf =>
    𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) (adv.distinguish st () pf)] {true}
    with hD
  have hD_le : ∀ st pf, D st pf ≤ 1 := fun st pf =>
    (measure_mono (Set.subset_univ {true})).trans (evalDist_apply_univ_le_one _)
  -- Continuations after the choice.
  set contR : (Fin ℓ → Bool) × Finset (Fin ℓ) × adv.State →
      OracleComp (unifSpec + (Unit →ₒ Fin (ℓ + 1))) Bool :=
    fun c => do
      let (cm, td) ← (vcOf ℓ hℓ).commit c.1
      let pf ← liftComp ((vcOf ℓ hℓ).opening c.2.1 td)
        (unifSpec + (Unit →ₒ Fin (ℓ + 1)))
      adv.distinguish c.2.2 cm pf with hcontR
  set contI : (Fin ℓ → Bool) × Finset (Fin ℓ) × adv.State →
      OracleComp (unifSpec + (Unit →ₒ Fin (ℓ + 1))) Bool :=
    fun c => do
      let (cm, pf) ← simOf ℓ hℓ c.2.1 (PartialVec.restrict c.1 c.2.1)
      adv.distinguish c.2.2 cm pf with hcontI
  have hexpR : (vcOf ℓ hℓ).simulationHidingRealExperiment adv =
      adv.choose >>= contR := by
    unfold simulationHidingRealExperiment
    congr 1
  have hexpI : simulationHidingIdealExperiment (simOf ℓ hℓ) adv =
      adv.choose >>= contI := by
    unfold simulationHidingIdealExperiment
    congr 1
  have hprobR : 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
        ((vcOf ℓ hℓ).simulationHidingRealExperiment adv)] {true} =
      ∫⁻ c, 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) (contR c)] {true}
        ∂𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) adv.choose] := by
    rw [hexpR, simulateQ_bind, prob_true_bind]
  have hprobI : 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
        (simulationHidingIdealExperiment (simOf ℓ hℓ) adv)] {true} =
      ∫⁻ c, 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) (contI c)] {true}
        ∂𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) adv.choose] := by
    rw [hexpI, simulateQ_bind, prob_true_bind]
  -- Pointwise reductions.
  have hR : ∀ (m : Fin ℓ → Bool) (Q : Finset (Fin ℓ)) (st : adv.State),
      𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) (contR (m, Q, st))] {true} =
        D st (if Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q
          then some (m ⟨0, hℓ⟩) else none) := by
    intro m Q st
    have hfix : fixedOracleImpl (fun _ : Unit => r) (Sum.inr ()) =
        (pure r : ProbComp (Fin (ℓ + 1))) := rfl
    simp only [hcontR, vcOf, ask, simulateQ_bind, simulateQ_spec_query, hfix,
      pure_bind, liftComp_pure, simulateQ_pure]
    rfl
  have hI : ∀ (m : Fin ℓ → Bool) (Q : Finset (Fin ℓ)) (st : adv.State),
      𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) (contI (m, Q, st))] {true} =
        if Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q
          then (D st (some true) + D st (some false)) / 2
          else D st none := by
    intro m Q st
    have hfix : fixedOracleImpl (fun _ : Unit => r) (Sum.inr ()) =
        (pure r : ProbComp (Fin (ℓ + 1))) := rfl
    have hcoin : simulateQ (fixedOracleImpl (fun _ : Unit => r))
        (liftM ($ᵗ Bool : ProbComp Bool)) = ($ᵗ Bool : ProbComp Bool) := rfl
    have hcomp : simulateQ (fixedOracleImpl (fun _ : Unit => r)) (contI (m, Q, st)) =
        if Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q
          then ($ᵗ Bool : ProbComp Bool) >>= fun b =>
            simulateQ (fixedOracleImpl (fun _ : Unit => r))
              (adv.distinguish st () (some b))
          else simulateQ (fixedOracleImpl (fun _ : Unit => r))
            (adv.distinguish st () none) := by
      by_cases hcond : Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q <;>
        simp [hcontI, simOf, ask, hcond, hfix, hcoin]
    rw [hcomp]
    by_cases hcond : Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q
    · rw [ite_eq_left hcond, ite_eq_left hcond, prob_true_bind, lintegral_uniformBool]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  rw [hprobR, hprobI]
  calc ENNReal.absDiff
        (∫⁻ c, 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) (contR c)] {true}
          ∂𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) adv.choose])
        (∫⁻ c, 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) (contI c)] {true}
          ∂𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) adv.choose])
      ≤ ∫⁻ c, ENNReal.absDiff
          (𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) (contR c)] {true})
          (𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) (contI c)] {true})
          ∂𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) adv.choose] :=
        absDiff_lintegral_le _ _ _
    _ ≤ ∫⁻ _c, (if r.val = q ∧ q < ℓ then 1 / 2 else 0)
          ∂𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) adv.choose] := by
        apply lintegral_mono_ae
        filter_upwards [ae_mem_support
          (simulateQ (fixedOracleImpl (fun _ : Unit => r)) adv.choose)] with c hc
        obtain ⟨m, Q, st⟩ := c
        have hQcard : Q.card = q :=
          hq (m, Q, st) (support_simulateQ_subset _ _ hc)
        rw [hR m Q st, hI m Q st]
        by_cases hcond : Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q
        · have hrq : r.val = q := by omega
          have hqℓ : q < ℓ := by
            by_contra hge
            push Not at hge
            have hQuniv : Q = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [hQcard]
              simp
              omega
            exact hcond.2 (hQuniv.symm ▸ Finset.mem_univ _)
          simp only [hcond, ite_true, hrq, hqℓ, and_self]
          cases hm : m ⟨0, hℓ⟩ with
          | true =>
            exact absDiff_avg_half_le (hD_le st _) (hD_le st _)
          | false =>
            rw [add_comm]
            exact absDiff_avg_half_le (hD_le st _) (hD_le st _)
        · simp only [hcond, ite_false]
          rw [ENNReal.absDiff_self]
          exact bot_le
    _ = (if r.val = q ∧ q < ℓ then 1 / 2 else 0) *
          𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) adv.choose] Set.univ :=
        lintegral_const _
    _ ≤ if r.val = q ∧ q < ℓ then 1 / 2 else 0 := by
        have hμ : 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) adv.choose]
            Set.univ ≤ 1 := evalDist_apply_univ_le_one _
        calc (if r.val = q ∧ q < ℓ then 1 / 2 else 0) *
              𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) adv.choose] Set.univ
            ≤ (if r.val = q ∧ q < ℓ then 1 / 2 else 0) * 1 := by
              gcongr
          _ = if r.val = q ∧ q < ℓ then 1 / 2 else 0 := mul_one _

/-- `absDiff` of averages is at most the average of `absDiff`. -/
private lemma absDiff_avg_le {ι : Type} [Fintype ι] (c : ℝ≥0∞) (f g : ι → ℝ≥0∞) :
    ENNReal.absDiff (c * ∑ i, f i) (c * ∑ i, g i) ≤
      c * ∑ i, ENNReal.absDiff (f i) (g i) := by
  rw [ENNReal.absDiff_le_iff]
  constructor
  · calc c * ∑ i, f i
        ≤ c * (∑ i, g i + ∑ i, ENNReal.absDiff (f i) (g i)) := by
          gcongr
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ =>
            (ENNReal.absDiff_le_iff.mp (le_refl _)).1
      _ = c * ∑ i, g i +
            c * ∑ i, ENNReal.absDiff (f i) (g i) := by
          rw [mul_add]
  · calc c * ∑ i, g i
        ≤ c * (∑ i, f i + ∑ i, ENNReal.absDiff (f i) (g i)) := by
          gcongr
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ =>
            (ENNReal.absDiff_le_iff.mp (le_refl _)).2
      _ = c * ∑ i, f i +
            c * ∑ i, ENNReal.absDiff (f i) (g i) := by
          rw [mul_add]

/-- Probability of `true` in the random oracle model, as an average over the
single oracle answer. -/
private lemma prob_rom (ℓ : ℕ)
    (oa : OracleComp (unifSpec + (Unit →ₒ Fin (ℓ + 1))) Bool) :
    (ProbCompRuntime.rom (Unit →ₒ Fin (ℓ + 1))).evalDist oa {true} =
      ((ℓ + 1 : ℝ≥0∞))⁻¹ *
        ∑ r, 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r)) oa] {true} := by
  rw [ProbCompRuntime.rom_evalDist]
  exact presample ℓ oa ∅

/-- Simulation hiding with the sharp error profile, for every budget and
opening size. -/
private lemma sim_hiding_with (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (t q : ℕ) :
    (vcOf ℓ hℓ).SimulationHidingWith (simOf ℓ hℓ) t q
      (if q < ℓ then (1 : ℝ≥0∞) / (2 * (ℓ + 1)) else 0) := by
  intro adv _ hq
  rw [simulationHidingAdvantage_eq, prob_rom, prob_rom]
  calc ENNReal.absDiff
        (((ℓ + 1 : ℝ≥0∞))⁻¹ * ∑ r, 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
          ((vcOf ℓ hℓ).simulationHidingRealExperiment adv)] {true})
        (((ℓ + 1 : ℝ≥0∞))⁻¹ * ∑ r, 𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
          (simulationHidingIdealExperiment (simOf ℓ hℓ) adv)] {true})
      ≤ ((ℓ + 1 : ℝ≥0∞))⁻¹ * ∑ r, ENNReal.absDiff
          (𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
            ((vcOf ℓ hℓ).simulationHidingRealExperiment adv)] {true})
          (𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
            (simulationHidingIdealExperiment (simOf ℓ hℓ) adv)] {true}) :=
        absDiff_avg_le _ _ _
    _ ≤ ((ℓ + 1 : ℝ≥0∞))⁻¹ *
          ∑ r : Fin (ℓ + 1), (if r.val = q ∧ q < ℓ then 1 / 2 else 0) := by
        gcongr with r
        exact sim_fixed_bound ℓ hℓ q adv hq r
    _ = if q < ℓ then (1 : ℝ≥0∞) / (2 * (ℓ + 1)) else 0 := by
        by_cases hqℓ : q < ℓ
        · rw [ite_eq_left hqℓ]
          have hsum : ∑ r : Fin (ℓ + 1),
              (if r.val = q ∧ q < ℓ then (1 : ℝ≥0∞) / 2 else 0) = 1 / 2 := by
            rw [Finset.sum_eq_single ⟨q, by omega⟩]
            · simp [hqℓ]
            · intro r _ hr
              rw [ite_eq_right]
              intro h
              apply hr
              exact Fin.ext h.1
            · simp
          rw [hsum, div_eq_mul_inv, div_eq_mul_inv]
          simp only [one_mul]
          rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by norm_num)), mul_comm]
        · rw [ite_eq_right hqℓ]
          have hsum : ∑ r : Fin (ℓ + 1),
              (if r.val = q ∧ q < ℓ then (1 : ℝ≥0∞) / 2 else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro r _
            simp [hqℓ]
          rw [hsum, mul_zero]

/-- Fixed-answer real probability for the attainment adversary. -/
private lemma attain_real_fixed (ℓ q : ℕ) (hℓ : 1 ≤ ℓ) (hq : q < ℓ)
    (r : Fin (ℓ + 1)) :
    𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
      ((vcOf ℓ hℓ).simulationHidingRealExperiment (attainOf ℓ q hq))] {true} =
      if r.val = q then 1 else 0 := by
  have hfix : fixedOracleImpl (fun _ : Unit => r) (Sum.inr ()) =
      (pure r : ProbComp (Fin (ℓ + 1))) := rfl
  by_cases hr : r.val = q
  · simp [simulationHidingRealExperiment, attainOf, vcOf, ask, hfix, card_QOf,
      zero_notMem_QOf ℓ q hq hℓ, hr]
  · simp [simulationHidingRealExperiment, attainOf, vcOf, ask, hfix, card_QOf,
      zero_notMem_QOf ℓ q hq hℓ, hr, Ne.symm hr]

/-- Fixed-answer ideal probability for the attainment adversary. -/
private lemma attain_ideal_fixed (ℓ q : ℕ) (hℓ : 1 ≤ ℓ) (hq : q < ℓ)
    (r : Fin (ℓ + 1)) :
    𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
      (simulationHidingIdealExperiment (simOf ℓ hℓ) (attainOf ℓ q hq))] {true} =
      if r.val = q then 1 / 2 else 0 := by
  have hfix : fixedOracleImpl (fun _ : Unit => r) (Sum.inr ()) =
      (pure r : ProbComp (Fin (ℓ + 1))) := rfl
  have hcoin : simulateQ (fixedOracleImpl (fun _ : Unit => r))
      (liftM ($ᵗ Bool : ProbComp Bool)) = ($ᵗ Bool : ProbComp Bool) := rfl
  have hcomp : simulateQ (fixedOracleImpl (fun _ : Unit => r))
        (simulationHidingIdealExperiment (simOf ℓ hℓ) (attainOf ℓ q hq)) =
      if r.val = q then
        ($ᵗ Bool : ProbComp Bool) >>= fun b =>
          pure (decide (some b = some true))
      else pure false := by
    by_cases hr : r.val = q
    · simp [simulationHidingIdealExperiment, attainOf, simOf, ask, hfix, hcoin,
        card_QOf, zero_notMem_QOf ℓ q hq hℓ, hr]
    · simp [simulationHidingIdealExperiment, attainOf, simOf, ask, hfix, hcoin,
        card_QOf, zero_notMem_QOf ℓ q hq hℓ, hr, Ne.symm hr]
  rw [hcomp]
  by_cases hr : r.val = q
  · rw [ite_eq_left hr, ite_eq_left hr, prob_true_bind, lintegral_uniformBool]
    simp
  · rw [ite_eq_right hr, ite_eq_right hr]
    simp

/-- Per-size attainment: the error `1 / (2 * (ℓ + 1))` is attained at every
opening size `q < ℓ`. -/
private lemma attain_advantage (ℓ q : ℕ) (hℓ : 1 ≤ ℓ) (hq : q < ℓ) :
    (vcOf ℓ hℓ).simulationHidingAdvantage (simOf ℓ hℓ) (attainOf ℓ q hq) =
      (1 : ℝ≥0∞) / (2 * (ℓ + 1)) := by
  rw [simulationHidingAdvantage_eq, prob_rom, prob_rom]
  simp only [attain_real_fixed ℓ q hℓ hq, attain_ideal_fixed ℓ q hℓ hq]
  have hsum1 : ∑ r : Fin (ℓ + 1), (if r.val = q then (1 : ℝ≥0∞) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨q, by omega⟩]
    · simp
    · intro r _ hr
      rw [ite_eq_right]
      intro h
      apply hr
      exact Fin.ext h
    · simp
  have hsum2 : ∑ r : Fin (ℓ + 1), (if r.val = q then (1 : ℝ≥0∞) / 2 else 0) =
      1 / 2 := by
    rw [Finset.sum_eq_single ⟨q, by omega⟩]
    · simp
    · intro r _ hr
      rw [ite_eq_right]
      intro h
      apply hr
      exact Fin.ext h
    · simp
  rw [hsum1, hsum2, mul_one]
  have h2 : ((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2) + ((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2) =
      ((ℓ : ℝ≥0∞) + 1)⁻¹ := by
    rw [← mul_add, ENNReal.add_halves, mul_one]
  have hx_ne : ((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp)) (by norm_num)
  have hx : ENNReal.absDiff
      (((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2) + ((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2))
      (((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2)) = ((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2) := by
    apply le_antisymm
    · rw [ENNReal.absDiff_le_iff]
      constructor
      · exact le_refl _
      · exact le_add_of_nonneg_left bot_le
    · have h := ENNReal.absDiff_le_iff.mp (le_refl (ENNReal.absDiff
          (((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2) + ((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2))
          (((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2))))
      exact (ENNReal.add_le_add_iff_left hx_ne).mp h.1
  calc ENNReal.absDiff ((ℓ : ℝ≥0∞) + 1)⁻¹ (((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2))
      = ENNReal.absDiff
          (((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2) + ((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2))
          (((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2)) := by rw [h2]
    _ = ((ℓ : ℝ≥0∞) + 1)⁻¹ * (1 / 2) := hx
    _ = 1 / (2 * ((ℓ : ℝ≥0∞) + 1)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        simp only [one_mul]
        rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by norm_num)), mul_comm]

/-- Fixed-answer world probabilities for the adaptive adversary. -/
private lemma adv_true_fixed (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (r : Fin (ℓ + 1)) :
    𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
      ((vcOf ℓ hℓ).twoMessageHidingExperiment (advOf ℓ hℓ) true)] {true} =
      if r.val < ℓ then 1 else 0 := by
  have hfix : fixedOracleImpl (fun _ : Unit => r) (Sum.inr ()) =
      (pure r : ProbComp (Fin (ℓ + 1))) := rfl
  by_cases hr : r.val < ℓ
  · have hagree : PartialVec.restrict (fun _ => false) (QOf ℓ r.val hr) =
        PartialVec.restrict (fun i => decide (i = ⟨0, hℓ⟩)) (QOf ℓ r.val hr) := by
      funext i
      by_cases hi : i ∈ QOf ℓ r.val hr
      · have hi0 : i ≠ ⟨0, hℓ⟩ :=
          fun h => zero_notMem_QOf ℓ r.val hr hℓ (h ▸ hi)
        simp [PartialVec.restrict, hi, hi0]
      · simp [PartialVec.restrict, hi]
    simp [twoMessageHidingExperiment, advOf, vcOf, ask, simulateQ_bind,
      hfix, hr, hagree, card_QOf, zero_notMem_QOf ℓ r.val hr hℓ]
  · have hrℓ : r.val = ℓ := by
      have hlt := r.isLt
      omega
    simp [twoMessageHidingExperiment, advOf, vcOf, ask, simulateQ_bind,
      hfix, hrℓ]

private lemma adv_false_fixed (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (r : Fin (ℓ + 1)) :
    𝒟[simulateQ (fixedOracleImpl (fun _ : Unit => r))
      ((vcOf ℓ hℓ).twoMessageHidingExperiment (advOf ℓ hℓ) false)] {true} =
      0 := by
  have hfix : fixedOracleImpl (fun _ : Unit => r) (Sum.inr ()) =
      (pure r : ProbComp (Fin (ℓ + 1))) := rfl
  by_cases hr : r.val < ℓ
  · have hagree : PartialVec.restrict (fun _ => false) (QOf ℓ r.val hr) =
        PartialVec.restrict (fun i => decide (i = ⟨0, hℓ⟩)) (QOf ℓ r.val hr) := by
      funext i
      by_cases hi : i ∈ QOf ℓ r.val hr
      · have hi0 : i ≠ ⟨0, hℓ⟩ :=
          fun h => zero_notMem_QOf ℓ r.val hr hℓ (h ▸ hi)
        simp [PartialVec.restrict, hi, hi0]
      · simp [PartialVec.restrict, hi]
    simp [twoMessageHidingExperiment, advOf, vcOf, ask, simulateQ_bind,
      hfix, hr, hagree, card_QOf, zero_notMem_QOf ℓ r.val hr hℓ]
  · have hrℓ : r.val = ℓ := by
      have hlt := r.isLt
      omega
    simp [twoMessageHidingExperiment, advOf, vcOf, ask, simulateQ_bind,
      hfix, hrℓ]

/-- Adaptive advantage is exactly `ℓ / (ℓ + 1)`. -/
private lemma adv_advantage (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (vcOf ℓ hℓ).twoMessageHidingAdvantage (advOf ℓ hℓ) =
      (ℓ : ℝ≥0∞) / (ℓ + 1) := by
  rw [twoMessageHidingAdvantage_eq, prob_rom, prob_rom]
  simp only [adv_true_fixed ℓ hℓ, adv_false_fixed ℓ hℓ]
  have hsum : ∑ r : Fin (ℓ + 1), (if r.val < ℓ then (1 : ℝ≥0∞) else 0) = ℓ := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < ℓ then (1 : ℝ≥0∞) else 0) (ℓ + 1),
      Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false, add_zero]
    rw [Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum]
  simp [div_eq_mul_inv, mul_comm]

/-- The zeta sum over all opening sizes is exactly half the adaptive
advantage: `2 * ∑ q < ℓ + 1, ζ q = ℓ / (ℓ + 1)`. -/
private lemma sum_zeta (ℓ : ℕ) :
    2 * ∑ q ∈ Finset.range (ℓ + 1),
      (if q < ℓ then (1 : ℝ≥0∞) / (2 * (ℓ + 1)) else 0) =
      (ℓ : ℝ≥0∞) / (ℓ + 1) := by
  rw [Finset.sum_range_succ]
  simp only [lt_irrefl, ite_false, add_zero]
  rw [Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
  have hfactor : 2 * ((ℓ : ℝ≥0∞) * (1 * (2 * ((ℓ : ℝ≥0∞) + 1))⁻¹)) =
      ((ℓ : ℝ≥0∞) * ((ℓ : ℝ≥0∞) + 1)⁻¹) * (2 * 2⁻¹) := by
    rw [one_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    ac_rfl
  rw [hfactor, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one,
    div_eq_mul_inv]

/-- **Sharpness of the adaptive opening-size sum for simulation hiding.**
For every `ℓ ≥ 1` there is a vector commitment scheme (message length
`ℓ`, opening sizes `0..ℓ`), a one-query simulator, and a one-query
two-message adversary such that: the simulator achieves
`SimulationHidingWith` error `ζ q = 1 / (2 * (ℓ + 1))` at every opening
size `q < ℓ` and `ζ ℓ = 0`, for every simulator query budget `t` and
every fixed-size adversary; the error `ζ q` is attained at every
`q < ℓ` by a zero-query adversary opening exactly `q` positions; and the
adaptive adversary, choosing its opening size after seeing the oracle
answer, has two-message hiding advantage exactly
`ℓ / (ℓ + 1) = 2 * ∑ q ∈ range (ℓ + 1), ζ q`.  Hence the sum over
opening sizes in the adaptive bound cannot be improved in general: no
size-aware discount is possible, and the `q = ℓ` term is the only
vanishing one. -/
theorem result : ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∃ vc : VectorCommitment Unit (Fin (ℓ + 1)) Bool Unit
        (Fin (ℓ + 1) × Bool) (Option Bool) ℓ,
    ∃ simulator : HidingSimulator Unit (Fin (ℓ + 1)) Bool Unit
        (Option Bool) ℓ,
    ∃ adversary : TwoMessageHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit
        (Option Bool) ℓ,
      adversary.MakesAtMostQueries 1 ∧
      simulator.MakesAtMostQueries 1 ∧
      (∀ t q, vc.SimulationHidingWith simulator t q
        (if q < ℓ then (1 : ℝ≥0∞) / (2 * (ℓ + 1)) else 0)) ∧
      (∀ q, q < ℓ →
        ∃ adv : SimulationHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit
            (Option Bool) ℓ,
          adv.MakesAtMostQueries 0 ∧ adv.OpensExactly q ∧
          vc.simulationHidingAdvantage simulator adv =
            (1 : ℝ≥0∞) / (2 * (ℓ + 1))) ∧
      vc.twoMessageHidingAdvantage adversary = (ℓ : ℝ≥0∞) / (ℓ + 1) ∧
      vc.twoMessageHidingAdvantage adversary =
        2 * ∑ q ∈ Finset.range (ℓ + 1),
          (if q < ℓ then (1 : ℝ≥0∞) / (2 * (ℓ + 1)) else 0) := by
  intro ℓ hℓ
  refine ⟨vcOf ℓ hℓ, simOf ℓ hℓ, advOf ℓ hℓ,
    advOf_makesAtMostQueries ℓ hℓ, simOf_makesAtMostQueries ℓ hℓ,
    fun t q => sim_hiding_with ℓ hℓ t q,
    fun q hq => ⟨attainOf ℓ q hq, attainOf_makesAtMostQueries ℓ q hq,
      attainOf_opensExactly ℓ q hq, attain_advantage ℓ q hℓ hq⟩,
    adv_advantage ℓ hℓ, ?_⟩
  rw [adv_advantage ℓ hℓ, sum_zeta ℓ]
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
#canon_size Contribution.resultA
#canon_size Contribution.resultB
#check @OracleComp.query
#check @ProbCompRuntime.rom_evalDist
