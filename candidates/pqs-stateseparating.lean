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
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun r : Fin (N + 1) => r.val < c)
    rw [hcard, Finset.card_univ, Fintype.card_fin] at h
    omega
  have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (N + 1) => r.val < c),
        (if r.val < c then pT else pF) = c * pT := by
    rw [Finset.sum_congr rfl (g := fun _ => pT)
        (fun r hr => by simp only [(Finset.mem_filter.mp hr).2, ite_true]),
      Finset.sum_const, hcard, nsmul_eq_mul]
  have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin (N + 1) => ¬ r.val < c),
        (if r.val < c then pT else pF) = (N + 1 - c : ℕ) * pF := by
    rw [Finset.sum_congr rfl (g := fun _ => pF)
        (fun r hr => by simp only [(Finset.mem_filter.mp hr).2, ite_false]),
      Finset.sum_const, hcard', nsmul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Fin (N + 1) => r.val < c)
    (fun r => if r.val < c then pT else pF), h1, h2]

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
    cases x
    · show (0 : ℝ≥0∞) = ((N : ℝ≥0∞) + 1)⁻¹ * ((c : ℝ≥0∞) * 0 + ((N + 1 - c : ℕ) : ℝ≥0∞) * 0)
      simp
    · show (1 : ℝ≥0∞) = ((N : ℝ≥0∞) + 1)⁻¹ * ((c : ℝ≥0∞) * 1 + ((N + 1 - c : ℕ) : ℝ≥0∞) * 1)
      rw [mul_one, mul_one, hsum,
        ENNReal.inv_mul_cancel (by simp) (by simp)]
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
        rw [prob_pure]
        by_cases hr : r.val < c
        · simp only [hr, decide_true, ite_true]
        · simp only [hr, decide_false, ite_false]
      rw [Finset.sum_congr rfl (fun r _ => hterm r), sum_threshold N c hc]

/-- `absDiff` of ordered values is their difference. -/
private lemma absDiff_of_le' {a b : ℝ≥0∞} (h : a ≤ b) :
    ENNReal.absDiff a b = b - a := by
  show (a - b) + (b - a) = b - a
  rw [tsub_eq_zero_of_le h, zero_add]

set_option linter.unusedSimpArgs false in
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
    simp only [hT, hF, eq_self_iff_true, Bool.false_eq_true, ite_true,
      ite_false, mul_one, mul_zero, add_zero, zero_add]
  · simp
  · rw [ENNReal.absDiff_le_iff]
    constructor
    · rw [← mul_add]
      gcongr
      exact_mod_cast (by omega : N + 1 - c₁ ≤ N + 1 - c₂ + (c₂ - c₁))
    · rw [← mul_add]
      gcongr
      exact_mod_cast (by omega : N + 1 - c₂ ≤ N + 1 - c₁ + (c₂ - c₁))
  · rw [ENNReal.absDiff_le_iff]
    constructor
    · rw [← mul_add]
      gcongr
      exact_mod_cast (by omega : c₁ ≤ c₂ + (c₂ - c₁))
    · rw [← mul_add]
      gcongr
      exact_mod_cast (by omega : c₂ ≤ c₁ + (c₂ - c₁))
  · have hc1 : (c₁ : ℝ≥0∞) + ((N + 1 - c₁ : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) + 1 := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' h₁]
      push_cast
      ring
    have hc2 : (c₂ : ℝ≥0∞) + ((N + 1 - c₂ : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) + 1 := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' h₂]
      push_cast
      ring
    rw [hc1, hc2, ENNReal.absDiff_self]
    exact zero_le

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
    injection h with h'
    exact h'.symm
  rw [QueryImpl.Stateful.advantage, QueryImpl.Stateful.runProb_eq_run,
    QueryImpl.Stateful.runProb_eq_run, Measure.boolDist, hprob c₁ h₁,
    hprob c₂ h₂, hF]
  simp only [id, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_zero,
    add_zero]
  have hle' : ((N : ℝ≥0∞) + 1)⁻¹ * (c₁ : ℝ≥0∞) ≤
      ((N : ℝ≥0∞) + 1)⁻¹ * (c₂ : ℝ≥0∞) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hle) zero_le
  rw [absDiff_of_le' hle']
  have hsub : (((N : ℝ≥0∞) + 1)⁻¹ * c₂ - ((N : ℝ≥0∞) + 1)⁻¹ * c₁ : ℝ≥0∞) =
      ((N : ℝ≥0∞) + 1)⁻¹ * ((c₂ - c₁ : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.mul_sub]
    · congr 1
      exact (ENNReal.natCast_sub c₂ c₁).symm
    · intro _ _
      exact ENNReal.inv_ne_top.mpr (by simp)
  rw [hsub, div_eq_mul_inv, mul_comm]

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
  have hsubset : ∀ {i : ℕ}, i ≤ n →
      Finset.range i ⊆ Finset.range n := by
    intro i hi j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hcumle : ∀ {i : ℕ}, i ≤ n → cum i ≤ N + 1 := by
    intro i hi
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hsubset hi)
      (fun j _ _ => Nat.zero_le _)) hk
  refine ⟨fun i => handler (cum i) N, ?_, ?_, ?_⟩
  · intro i hi A
    have hcum1 : cum (i + 1) = cum i + k i := Finset.sum_range_succ k i
    have h := advantage_le_gap N (cum i) (cum (i + 1)) (hcumle (le_of_lt hi))
      (hcumle hi) (by rw [hcum1]; omega) A
    rw [hcum1, Nat.add_sub_cancel_left] at h
    show (handler (cum i) N).advantage none (handler (cum (i + 1)) N) none A ≤
      (k i : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)
    rw [hcum1]
    exact h
  · intro i hi
    have hcum1 : cum (i + 1) = cum i + k i := Finset.sum_range_succ k i
    have h := advantage_query_eq N (cum i) (cum (i + 1)) (hcumle (le_of_lt hi))
      (hcumle hi) (by rw [hcum1]; omega)
    rw [hcum1, Nat.add_sub_cancel_left] at h
    show (handler (cum i) N).advantage none (handler (cum (i + 1)) N) none
        (liftM ((Unit →ₒ Bool).query ())) = (k i : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)
    rw [hcum1]
    exact h
  · have h0 : cum 0 = 0 := Finset.sum_range_zero k
    have h := advantage_query_eq N (cum 0) (cum n) (by rw [h0]; omega)
      (hcumle le_rfl) (by rw [h0]; exact Nat.zero_le _)
    rw [h0, Nat.sub_zero] at h
    show (handler (cum 0) N).advantage none (handler (cum n) N) none
        (liftM ((Unit →ₒ Bool).query ())) =
      ∑ i ∈ Finset.range n, (k i : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)
    have hcumn : cum n = ∑ j ∈ Finset.range n, k j := by rw [hcum]
    have hterm : ∀ i : ℕ, (k i : ℝ≥0∞) / ((N : ℝ≥0∞) + 1) =
        ((N : ℝ≥0∞) + 1)⁻¹ * (k i : ℝ≥0∞) := by
      intro i
      rw [div_eq_mul_inv, mul_comm]
    rw [h0, h, Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum,
      ← Nat.cast_sum, hcumn, div_eq_mul_inv, mul_comm]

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
