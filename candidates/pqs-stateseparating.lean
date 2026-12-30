import VCVio.StateSeparating.IndistAt

namespace Contribution

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

private def handler (c N : ℕ) :
    QueryImpl.Stateful unifSpec (Unit →ₒ Bool) (Option Bool) :=
  fun _ => StateT.mk fun s => match s with
    | some b => pure (b, some b)
    | none => do
        let r ← ($ᵗ Fin (N + 1) : ProbComp (Fin (N + 1)))
        pure (decide (r.val < c), some (decide (r.val < c)))

private lemma run_some_query (c N : ℕ) (b : Bool)
    (k : Bool → OracleComp (Unit →ₒ Bool) Bool) :
    (handler c N).run (some b)
        (liftM ((Unit →ₒ Bool).query ()) >>= k) =
      (handler c N).run (some b) (k b) := by
  simp [QueryImpl.Stateful.run, handler, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, StateT.run']

private lemma run_none_query (c N : ℕ)
    (k : Bool → OracleComp (Unit →ₒ Bool) Bool) :
    (handler c N).run none
        (liftM ((Unit →ₒ Bool).query ()) >>= k) =
      ($ᵗ Fin (N + 1) : ProbComp (Fin (N + 1))) >>= fun r =>
        (handler c N).run (some (decide (r.val < c))) (k (decide (r.val < c))) := by
  simp [QueryImpl.Stateful.run, handler, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, StateT.run', bind_assoc]

private lemma run_pure (c N : ℕ) (s : Option Bool) (x : Bool) :
    (handler c N).run s (pure x) = pure x :=
  QueryImpl.Stateful.run_pure _ _ _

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
  sorry

end Contribution

#print axioms Contribution.result
