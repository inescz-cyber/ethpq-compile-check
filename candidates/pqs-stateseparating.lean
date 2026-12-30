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
example (c N : ℕ) (b : Bool) (k : Bool → OracleComp (Unit →ₒ Bool) Bool) :
    (handler c N).run (some b) (liftM ((Unit →ₒ Bool).query ()) >>= k) =
      (handler c N).run (some b) (k b) := by
  simp only [QueryImpl.Stateful.run, handler, simulateQ_bind, StateT.run']
  rfl
example (x : Bool) : 𝒟[(pure x : ProbComp Bool)] {true} =
    if x then 1 else 0 := by
  cases x <;> simp
#check @ENNReal.absDiff_of_le
#check @ENNReal.absDiff_comm
#check @Finset.sum_filter_add_sum_filter_not
#check @Finset.card_filter_add_card_filter_not
#check @Fintype.card_subtype
#check @MeasureTheory.Measure.boolDist
#check @Finset.sum_div
#check @ENNReal.inv_mul_cancel
#check @ENNReal.mul_div_cancel
end Contribution
