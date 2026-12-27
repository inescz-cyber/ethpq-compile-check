import VCVio.CryptoFoundations.VectorCommitment.PositionBinding

namespace Contribution

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

#check @prEvent_eq_evalDist_singleton
#check @prEvent_pos_iff
#check @prEvent_eq_zero_iff
#check @prEvent_eq_one_iff
#check @SampleableType.evalDist_uniformSample_singleton
#check @SampleableType.prEvent_uniformSample
#check @OracleComp.evalDist_apply_setOf_eq_one_iff_forall_mem_support
#check @StateT.run'_eq
#check @support_map
#check @QueryImpl.ofFn
#check @OracleSpec.QueryCache.ofFn
#check @randomOracle.run_eq
#check @QueryImpl.withCaching_run_none
#check @QueryImpl.withCaching_run_some
#check @simulateQ_spec_query
#check @ProbCompRuntime.rom_evalDist
#check @exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff
#check @evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff
#check @VectorCommitment.positionBindingAdvantage_def
#check @VectorCommitment.fixedOracleImpl
#check @unifFwdAnswerImpl
#check @evalDist_pure
#check @support_pure
#check @mem_support_bind_iff
#check @QueryCache.AgreesWithFn

/-- Toy scheme: check queries the oracle and returns its answer. -/
def toyVc : VectorCommitment Unit Bool Bool Unit Unit Bool 1 where
  commit := fun _ => pure ((), ())
  opening := fun _ _ => pure true
  check := fun _ _ pf =>
    if pf then liftM ((unifSpec + (Unit →ₒ Bool)).query (Sum.inr ()))
    else pure true

def toyAdv : VectorCommitment.PositionBindingAdversary Unit Bool Bool Unit Bool 1 :=
  pure ((), (fun _ => some true, true), (fun _ => some false, false))

theorem toy_conflict :
    PartialVec.Conflict (fun _ => some true : PartialVec 1 Bool)
      (fun _ => some false) :=
  ⟨0, true, false, rfl, rfl, by simp⟩

theorem toy_exp_eq :
    toyVc.positionBindingExperiment toyAdv =
      (liftM ((unifSpec + (Unit →ₒ Bool)).query (Sum.inr ())) >>=
        fun b => pure (b && true)) := by
  simp [VectorCommitment.positionBindingExperiment, toyVc, toyAdv, toy_conflict]

theorem result :
    (∀ {X Y Msg Cm Td Pf : Type} {ℓ : ℕ} [DecidableEq X] [SampleableType Y]
        [DecidableEq Msg] (vc : VectorCommitment X Y Msg Cm Td Pf ℓ)
        (adversary : VectorCommitment.PositionBindingAdversary X Y Msg Cm Pf ℓ)
        (cache : (X →ₒ Y).QueryCache),
      ((ProbCompRuntime.rom (X →ₒ Y) cache).evalDist
          (vc.positionBindingExperiment adversary) {true} > 0 ↔
        ∃ H : X → Y, (∀ x y, cache x = some y → H x = y) ∧
          true ∈ support (simulateQ (VectorCommitment.fixedOracleImpl H)
            (vc.positionBindingExperiment adversary))) ∧
      ((ProbCompRuntime.rom (X →ₒ Y) cache).evalDist
          (vc.positionBindingExperiment adversary) {true} = 1 ↔
        ∀ H : X → Y, (∀ x y, cache x = some y → H x = y) →
          𝒟[simulateQ (VectorCommitment.fixedOracleImpl H)
            (vc.positionBindingExperiment adversary)] {true} = 1) ∧
      ((ProbCompRuntime.rom (X →ₒ Y) cache).evalDist
          (vc.positionBindingExperiment adversary) {true} = 0 ↔
        ∀ H : X → Y, (∀ x y, cache x = some y → H x = y) →
          true ∉ support (simulateQ (VectorCommitment.fixedOracleImpl H)
            (vc.positionBindingExperiment adversary)))) ∧
    (∀ {X Y Msg Cm Td Pf : Type} {ℓ : ℕ} [DecidableEq X] [SampleableType Y]
        [DecidableEq Msg] (vc : VectorCommitment X Y Msg Cm Td Pf ℓ)
        (adversary : VectorCommitment.PositionBindingAdversary X Y Msg Cm Pf ℓ),
      (ProbCompRuntime.rom (X →ₒ Y) ∅).evalDist
          (vc.positionBindingExperiment adversary) {true} =
        vc.positionBindingAdvantage adversary) ∧
    (∃ (vc : VectorCommitment Unit Bool Bool Unit Unit Bool 1)
        (adversary : VectorCommitment.PositionBindingAdversary Unit Bool Bool Unit Bool 1),
      (ProbCompRuntime.rom (Unit →ₒ Bool) ∅).evalDist
          (vc.positionBindingExperiment adversary) {true} = 1 / 2 ∧
      (ProbCompRuntime.rom (Unit →ₒ Bool)
          (OracleSpec.QueryCache.ofFn (fun _ => some true))).evalDist
          (vc.positionBindingExperiment adversary) {true} = 1 ∧
      (ProbCompRuntime.rom (Unit →ₒ Bool)
          (OracleSpec.QueryCache.ofFn (fun _ => some false))).evalDist
          (vc.positionBindingExperiment adversary) {true} = 0) := by
  sorry

#print axioms result

end Contribution
