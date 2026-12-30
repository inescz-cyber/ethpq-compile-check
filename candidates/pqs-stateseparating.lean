import VCVio.StateSeparating.IndistAt

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Contribution

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- The threshold handler: on the first query it samples `r` uniform in
`Fin (N + 1)`, answers `r < c`, and memoizes that bit in its state; later
queries repeat the memoized bit. -/
private def handler (c N : ℕ) :
    QueryImpl.Stateful unifSpec (Unit →ₒ Bool) (Option Bool) :=
  fun _ => StateT.mk fun s => match s with
    | some b => pure (b, some b)
    | none => do
        let r ← ($ᵗ Fin (N + 1) : ProbComp (Fin (N + 1)))
        pure (decide (r.val < c), some (decide (r.val < c)))

/-- Running a query from a memoized state answers the memoized bit and
continues from the same state. -/
private lemma run_some_query (c N : ℕ) (b : Bool)
    (k : Bool → OracleComp (Unit →ₒ Bool) Bool) :
    (handler c N).run (some b)
        (liftM ((Unit →ₒ Bool).query ()) >>= k) =
      (handler c N).run (some b) (k b) := by
  simp only [QueryImpl.Stateful.run, simulateQ_bind, StateT.run']
  rfl

/-- Running a query from the empty state samples the threshold bit once and
continues from the memoized state. -/
private lemma run_none_query (c N : ℕ)
    (k : Bool → OracleComp (Unit →ₒ Bool) Bool) :
    (handler c N).run none
        (liftM ((Unit →ₒ Bool).query ()) >>= k) =
      ($ᵗ Fin (N + 1) : ProbComp (Fin (N + 1))) >>= fun r =>
        (handler c N).run (some (decide (r.val < c)))
          (k (decide (r.val < c))) := by
  simp only [QueryImpl.Stateful.run, simulateQ_bind, StateT.run']
  rfl

/-- Probability of `true` after a bind, as a lintegral. -/
private lemma prob_true_bind {α : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (oa : ProbComp α) (ob : α → ProbComp Bool) :
    𝒟[oa >>= ob] {true} = ∫⁻ x, 𝒟[ob x] {true} ∂𝒟[oa] := by
  rw [evalDist_bind_of_discrete]
  exact Measure.bind_apply (measurableSet_singleton true)
    Measurable.of_discrete.aemeasurable

/-- Averaging over a uniform `Fin (N + 1)` sample. -/
private lemma lintegral_uniformFin (N : ℕ) (f : Fin (N + 1) → ℝ≥0∞) :
    ∫⁻ r, f r ∂𝒟[($ᵗ Fin (N + 1) : ProbComp (Fin (N + 1)))] =
      ((N + 1 : ℝ≥0∞))⁻¹ * ∑ r, f r := by
  rw [SampleableType.evalDist_uniformSample,
    ProbabilityTheory.lintegral_uniformOn_univ, Fintype.card_fin]
  push_cast
  rw [div_eq_mul_inv, mul_comm]

/-- Counting the threshold split of `Fin (N + 1)`: exactly `c` samples lie
below the threshold `c ≤ N + 1`. -/
private lemma sum_threshold (N c : ℕ) (hc : c ≤ N + 1) (pT pF : ℝ≥0∞) :
    ∑ r : Fin (N + 1), (if r.val < c then pT else pF) =
      c * pT + (N + 1 - c : ℕ) * pF := by
  have hcard : (Finset.univ.filter (fun r : Fin (N + 1) => r.val < c)).card =
      c := by
    rw [← Fintype.card_subtype]
    have e : {r : Fin (N + 1) // r.val < c} ≃ Fin c :=
      { toFun := fun r => ⟨r.1.val, r.2⟩
        invFun := fun i => ⟨⟨i.val, i.isLt.trans_le hc⟩, i.isLt⟩
        left_inv := fun r => by
          apply Subtype.ext
          exact Fin.ext rfl
        right_inv := fun i => Fin.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard' : (Finset.univ.filter
      (fun r : Fin (N + 1) => ¬ r.val < c)).card = N + 1 - c := by
    have h := Finset.card_filter_add_card_filter_not Finset.univ
      (fun r : Fin (N + 1) => r.val < c)
    rw [hcard, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Fin (N + 1) => r.val < c)
    (fun r => if r.val < c then pT else pF)]
  rw [Finset.sum_congr rfl (g := fun _ => pT)
      (fun r hr => if_pos (Finset.mem_filter.mp hr).2),
    Finset.sum_congr rfl (g := fun _ => pF)
      (fun r hr => if_neg (Finset.mem_filter.mp hr).2),
    Finset.sum_const, Finset.sum_const, hcard, hcard', nsmul_eq_mul,
    nsmul_eq_mul]

/-- Probability of `true` for a pure computation. -/
private lemma prob_pure (x : Bool) :
    𝒟[(pure x : ProbComp Bool)] {true} = if x then 1 else 0 := by
  cases x <;> simp

/-- The coupling lemma: every client, however adaptive, sees only the single
memoized bit.  There is a deterministic function `F` of that bit such that
running from a memoized state is `pure (F b)` for every threshold, and the
probability of `true` from the empty state at threshold `c` is the exact
mixture `(c * pT + (N + 1 - c) * pF) / (N + 1)` where `pT, pF ∈ {0, 1}` are
the values of `F`.  Without memoization this would fail: resampling per
query would let a multi-query client distinguish more. -/
private lemma client_coupling (N : ℕ) (A : OracleComp (Unit →ₒ Bool) Bool) :
    ∃ F : Bool → Bool,
      (∀ c b, (handler c N).run (some b) A = pure (F b)) ∧
      ∀ c, c ≤ N + 1 →
        𝒟[(handler c N).run none A] {true} =
          ((N + 1 : ℝ≥0∞))⁻¹ *
            (c * (if F true then 1 else 0) +
              (N + 1 - c : ℕ) * (if F false then 1 else 0)) := by
  induction A using OracleComp.inductionOn with
  | pure x =>
    refine ⟨fun _ => x, fun c b => QueryImpl.Stateful.run_pure _ _ _, ?_⟩
    intro c hc
    have hsum : (c : ℝ≥0∞) + (N + 1 - c : ℕ) = N + 1 := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hc]
      push_cast
      ring
    rw [QueryImpl.Stateful.run_pure, prob_pure]
    cases x <;> simp only [Bool.false_eq_true, if_false, if_true, mul_one,
      mul_zero, add_zero, zero_add]
    · simp
    · rw [hsum, ENNReal.inv_mul_cancel (by simp) (by simp)]
  | query_bind t k ih =>
    obtain rfl : t = () := Subsingleton.elim t ()
    choose G hG using ih
    refine ⟨fun b => G b b, ?_, ?_⟩
    · intro c b
      rw [run_some_query, (hG b).1 c b]
    · intro c hc
      rw [run_none_query, prob_true_bind, lintegral_uniformFin]
      congr 1
      have hterm : ∀ r : Fin (N + 1),
          𝒟[(handler c N).run (some (decide (r.val < c)))
            (k (decide (r.val < c)))] {true} =
            if r.val < c then (if G true true then 1 else 0)
            else (if G false false then 1 else 0) := by
        intro r
        rw [(hG (decide (r.val < c))).1 c (decide (r.val < c))]
        by_cases hr : r.val < c <;> simp [hr, prob_pure]
      rw [Finset.sum_congr rfl (fun r _ => hterm r), sum_threshold N c hc]

/-- `absDiff` of ordered values is their difference. -/
private lemma absDiff_of_le' {a b : ℝ≥0∞} (h : a ≤ b) :
    ENNReal.absDiff a b = b - a := by
  show (a - b) + (b - a) = b - a
  rw [tsub_eq_zero_of_le h, zero_add]

/-- Advantage between two thresholds is at most the threshold gap over
`N + 1`, for every client. -/
private lemma advantage_le_gap (N c₁ c₂ : ℕ) (h₁ : c₁ ≤ N + 1)
    (h₂ : c₂ ≤ N + 1) (hle : c₁ ≤ c₂) (A : OracleComp (Unit →ₒ Bool) Bool) :
    (handler c₁ N).advantage none (handler c₂ N) none A ≤
      (c₂ - c₁ : ℕ) / (N + 1) := by
  obtain ⟨F, -, hprob⟩ := client_coupling N A
  rw [QueryImpl.Stateful.advantage, QueryImpl.Stateful.runProb_eq_run,
    QueryImpl.Stateful.runProb_eq_run, Measure.boolDist, hprob c₁ h₁,
    hprob c₂ h₂]
  have hgap : ((c₂ - c₁ : ℕ) : ℝ≥0∞) / (N + 1) =
      ((N + 1 : ℝ≥0∞))⁻¹ * (c₂ - c₁ : ℕ) := by
    rw [div_eq_mul_inv, mul_comm]
  rw [hgap]
  cases hT : F true <;> cases hF : F false <;>
    simp only [hT, hF, Bool.true_eq_true, Bool.false_eq_true, if_true, if_false, mul_one, mul_zero, add_zero,
      zero_add]
  · simp
  · -- probabilities decrease with the threshold
    rw [ENNReal.absDiff_comm, absDiff_of_le' (by
      gcongr
      exact_mod_cast (by omega : N + 1 - c₂ ≤ N + 1 - c₁)),
      ← mul_sub, ← Nat.cast_sub (by omega : N + 1 - c₂ ≤ N + 1 - c₁),
      show N + 1 - c₁ - (N + 1 - c₂) = c₂ - c₁ by omega]
  · -- probabilities increase with the threshold
    rw [absDiff_of_le' (by
      gcongr
      exact_mod_cast hle), ← mul_sub, ← Nat.cast_sub hle]
  · simp

/-- The one-query client attains the threshold gap exactly. -/
private lemma advantage_query_eq (N c₁ c₂ : ℕ) (h₁ : c₁ ≤ N + 1)
    (h₂ : c₂ ≤ N + 1) (hle : c₁ ≤ c₂) :
    (handler c₁ N).advantage none (handler c₂ N) none
        (liftM ((Unit →ₒ Bool).query ())) =
      (c₂ - c₁ : ℕ) / (N + 1) := by
  have hA : (liftM ((Unit →ₒ Bool).query ()) :
      OracleComp (Unit →ₒ Bool) Bool) =
      liftM ((Unit →ₒ Bool).query ()) >>= pure := by
    simp
  obtain ⟨F, hsome, hprob⟩ := client_coupling N
    (liftM ((Unit →ₒ Bool).query ()))
  have hF : F = id := by
    funext b
    have h := hsome 0 b
    rw [hA, run_some_query, QueryImpl.Stateful.run_pure] at h
    exact (Pure.pure_inj.mp h).symm
  rw [QueryImpl.Stateful.advantage, QueryImpl.Stateful.runProb_eq_run,
    QueryImpl.Stateful.runProb_eq_run, Measure.boolDist, hprob c₁ h₁,
    hprob c₂ h₂, hF]
  simp only [id, Bool.true_eq_true, Bool.false_eq_true, if_true, if_false, mul_one, mul_zero, add_zero, zero_add]
  rw [absDiff_of_le' (by gcongr; exact_mod_cast hle), ← mul_sub,
    ← Nat.cast_sub hle, div_eq_mul_inv, mul_comm]

/-- **Sharpness of the hybrid sum for state-separating handlers.**
For every profile `k` of step sizes with `∑ i < n, k i ≤ N + 1` there is a
chain of stateful handlers `h i` (memoized threshold handlers) such that
every step is `(k i) / (N + 1)`-indistinguishable in the pinned
`QueryImpl.Stateful.IndistAt` sense, every step's bound is attained by the
one-query client, and the same client's total advantage from `h 0` to `h n`
is exactly `∑ i < n, (k i) / (N + 1)`.  Hence the sum in
`IndistAt.hybrid` / `advantage_hybrid` cannot be discounted in general:
no coefficient `c < 1`, and no per-step coefficients `c i < 1`, can bound
the total advantage from the step profile alone, because all steps are
simultaneously tight in one chain. -/
theorem result : ∀ n N : ℕ, ∀ k : ℕ → ℕ,
    ∑ i ∈ Finset.range n, k i ≤ N + 1 →
    ∃ h : (i : ℕ) → QueryImpl.Stateful unifSpec (Unit →ₒ Bool) (Option Bool),
      (∀ i, i < n → QueryImpl.Stateful.IndistAt (h i) none (h (i + 1)) none
        ((k i : ℝ≥0∞) / (N + 1))) ∧
      (∀ i, i < n → (h i).advantage none (h (i + 1)) none
        (liftM ((Unit →ₒ Bool).query ())) = (k i : ℝ≥0∞) / (N + 1)) ∧
      (h 0).advantage none (h n) none
        (liftM ((Unit →ₒ Bool).query ())) =
        ∑ i ∈ Finset.range n, (k i : ℝ≥0∞) / (N + 1) := by
  intro n N k hk
  set cum : ℕ → ℕ := fun i => ∑ j ∈ Finset.range i, k j with hcum
  refine ⟨fun i => handler (cum i) N, ?_, ?_, ?_⟩
  · intro i hi A
    have hcumi : cum i ≤ N + 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset.mpr (le_of_lt hi)) (fun j _ _ => Nat.zero_le _)) hk
    have hcum1 : cum (i + 1) = cum i + k i := Finset.sum_range_succ k i
    have hcum1le : cum (i + 1) ≤ N + 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset.mpr hi) (fun j _ _ => Nat.zero_le _)) hk
    have h := advantage_le_gap N (cum i) (cum (i + 1)) hcumi hcum1le
      (by rw [hcum1]; omega) A
    rwa [hcum1, Nat.add_sub_cancel_left] at h
  · intro i hi
    have hcumi : cum i ≤ N + 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset.mpr (le_of_lt hi)) (fun j _ _ => Nat.zero_le _)) hk
    have hcum1 : cum (i + 1) = cum i + k i := Finset.sum_range_succ k i
    have hcum1le : cum (i + 1) ≤ N + 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset.mpr hi) (fun j _ _ => Nat.zero_le _)) hk
    have h := advantage_query_eq N (cum i) (cum (i + 1)) hcumi hcum1le
      (by rw [hcum1]; omega)
    rwa [hcum1, Nat.add_sub_cancel_left] at h
  · have h0 : cum 0 = 0 := Finset.sum_range_zero
    have h := advantage_query_eq N (cum 0) (cum n) (by rw [h0]; omega) hk
      (by rw [h0]; exact Nat.zero_le _)
    rw [h0, Nat.sub_zero] at h
    rw [h, Finset.sum_div]

end Contribution

#print axioms Contribution.result
