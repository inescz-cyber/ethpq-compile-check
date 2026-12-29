import VCVio.CryptoFoundations.VectorCommitment.Hiding

namespace Contribution

open OracleComp OracleSpec VectorCommitment MeasureTheory
open scoped ENNReal

variable {ℓ : ℕ}

/-- Oracle query to the single input. -/
def ask : OracleComp (unifSpec + (Unit →ₒ Fin (ℓ + 1))) (Fin (ℓ + 1)) :=
  liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ()))

def vcOf (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    VectorCommitment Unit (Fin (ℓ + 1)) Bool Unit (Fin (ℓ + 1) × Bool)
      (Option Bool) ℓ where
  commit m := do
    let r ← ask (ℓ := ℓ)
    return ((), (r, m ⟨0, hℓ⟩))
  opening Q td := pure (if Q.card = td.1.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q
    then some td.2 else none)
  check _ _ _ := pure true

def simOf (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    HidingSimulator Unit (Fin (ℓ + 1)) Bool Unit (Option Bool) ℓ :=
  fun Q _ => do
    let r ← ask (ℓ := ℓ)
    if Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q then do
      let b ← liftM ($ᵗ Bool : ProbComp Bool)
      return ((), some b)
    else return ((), none)

end Contribution

#check @OracleComp.IsQueryBoundP
#check @OracleComp.isQueryBoundP_query_bind_iff
#check @OracleComp.isQueryBoundP_pure
#check @OracleComp.isQueryBoundP_bind
#check @evalDist_bind
#check @evalDist_bind_of_discrete
#check @evalDist_pure
#check @uniformSample
#check @OracleComp.support_simulateQ
#check @support_simulateQ
#check @QueryImpl.withCaching_run_none
#check @QueryImpl.withCaching_run_some
#check @QueryCache.cacheQuery_self
#check @QueryCache.cacheQuery_of_ne
#check @simulateQ_bind
#check @simulateQ_pure
#check @simulateQ_spec_query
#check @ENNReal.absDiff_le_iff
#check @evalDist_apply_univ_le_one
#check @lintegral_finsetSum
#check @lintegral_add_left
#check @MeasureTheory.lintegral_mono_ae
#check @VectorCommitment.fixedOracleImpl
#check @OracleComp.inductionOn
#check @StateT.run'_bind
#check @OracleComp.EvalDistEq
#check @MeasureTheory.lintegral_finsetSum
#check @MeasureTheory.lintegral_finset_sum
#check @MeasureTheory.lintegral_add_left
#check @MeasureTheory.lintegral_const_mul
#check @MeasureTheory.lintegral_mono
#check @MeasureTheory.Measure.bind_apply
#check @evalDist_uniformSample
#check @OracleComp.evalDist_uniformSample
#check @lintegral_uniformSample
#check @support_query
#check @OracleComp.support_query
#check @mem_support_bind_iff
#check @support_bind
#check @support_map
#check @support_pure
#check @OracleSpec.QueryCache.cacheQuery_self
#check @StateT.run_bind
#check @roSim.run_apply_inl
#check @uniformSampleImpl
#check @QueryImpl.add_apply_inr
#check @QueryImpl.add_apply_inl
#check @ENNReal.absDiff_comm
#check @MeasureTheory.Measure.boolDist
#check @OracleComp.evalDist_apply_setOf_eq_one_iff_forall_mem_support
#check @evalDist_map
#check @MeasureTheory.lintegral_dirac
#check @Finset.sum_const
#check @ENNReal.inv_mul_cancel
