import VCVio.CryptoFoundations.VectorCommitment.PositionBinding
import VCVio.OracleComp.Constructions.SampleableType.Measure

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Contribution

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- Toy scheme at the smallest shape: `Check` queries the oracle once and
returns its answer (the proof bit selects the querying check). -/
def toyVc : VectorCommitment Unit Bool Bool Unit Unit Bool 1 where
  commit := fun _ => pure ((), ())
  opening := fun _ _ => pure true
  check := fun _ _ pf =>
    if pf then liftM ((unifSpec + (Unit →ₒ Bool)).query (Sum.inr ()))
    else pure true

/-- Toy adversary: two conflicting openings of the unit commitment. -/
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

/-- Exact cache frontier for vector-commitment position binding, in contrast
to completeness, which is cache-irrelevant.  For every scheme, adversary and
pre-existing random-oracle cache, the cache-conditioned binding advantage is
positive iff some fixed oracle function extending the cache makes the
experiment accept in support, is one iff every such extension accepts almost
surely, and is zero iff no such extension accepts in support.  The empty
cache is exactly the pinned `positionBindingAdvantage`.  Sharpness at the
smallest shape: one scheme and adversary whose empty-cache advantage is
`1 / 2`, whose advantage from a cache holding the winning answer is `1`, and
whose advantage from a cache holding the losing answer is `0`, so a
pre-populated cache can both rescue and kill position binding. -/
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
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Msg Cm Td Pf ℓ _ _ _ vc adversary cache
    have himpl : ∀ H : X → Y, VectorCommitment.fixedOracleImpl H =
        unifFwdAnswerImpl (QueryImpl.ofFn H) := by
      intro H
      ext (n | x) <;> rfl
    have hagree : ∀ H : X → Y, (∀ x y, cache x = some y → H x = y) ↔
        QueryCache.AgreesWithFn (QueryImpl.ofFn H) cache := by
      intro H
      constructor
      · intro h t r ht
        exact h t r ht
      · intro h x y hxy
        exact h hxy
    have hofFn : ∀ f : QueryImpl (X →ₒ Y) Id,
        QueryImpl.ofFn (fun x => f x) = f := by
      intro f
      ext x
      rfl
    have hsupp : (∃ H : X → Y, (∀ x y, cache x = some y → H x = y) ∧
          true ∈ support (simulateQ (VectorCommitment.fixedOracleImpl H)
            (vc.positionBindingExperiment adversary))) ↔
        ∃ cache' : (X →ₒ Y).QueryCache,
          (true, cache') ∈ support
            ((simulateQ (X →ₒ Y).romImpl
              (vc.positionBindingExperiment adversary)).run cache) := by
      constructor
      · rintro ⟨H, hext, htrue⟩
        rw [himpl H] at htrue
        exact (exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff
          (vc.positionBindingExperiment adversary) cache true).mp
          ⟨QueryImpl.ofFn H, (hagree H).mp hext, htrue⟩
      · rintro ⟨cache', hcache'⟩
        obtain ⟨f, hf, htrue⟩ :=
          (exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff
            (vc.positionBindingExperiment adversary) cache true).mpr
            ⟨cache', hcache'⟩
        refine ⟨fun x => f x, fun x y hxy => hf hxy, ?_⟩
        rw [himpl, hofFn]
        exact htrue
    have hpos : (ProbCompRuntime.rom (X →ₒ Y) cache).evalDist
          (vc.positionBindingExperiment adversary) {true} > 0 ↔
        ∃ H : X → Y, (∀ x y, cache x = some y → H x = y) ∧
          true ∈ support (simulateQ (VectorCommitment.fixedOracleImpl H)
            (vc.positionBindingExperiment adversary)) := by
      rw [ProbCompRuntime.rom_evalDist, ← prEvent_eq_evalDist_singleton,
        gt_iff_lt, prEvent_pos_iff]
      constructor
      · rintro ⟨b, hb, rfl⟩
        rw [StateT.run'_eq, support_map] at hb
        obtain ⟨⟨b', cache'⟩, hb', hb''⟩ := hb
        simp only [] at hb''
        subst hb''
        exact hsupp.mpr ⟨cache', hb'⟩
      · intro h
        obtain ⟨cache', hcache'⟩ := hsupp.mp h
        exact ⟨true, by
          rw [StateT.run'_eq, support_map]
          exact ⟨(true, cache'), hcache', rfl⟩, rfl⟩
    have hset : ({true} : Set Bool) = {x | x = true} := by
      ext b
      simp
    have hone : (ProbCompRuntime.rom (X →ₒ Y) cache).evalDist
          (vc.positionBindingExperiment adversary) {true} = 1 ↔
        ∀ H : X → Y, (∀ x y, cache x = some y → H x = y) →
          𝒟[simulateQ (VectorCommitment.fixedOracleImpl H)
            (vc.positionBindingExperiment adversary)] {true} = 1 := by
      rw [ProbCompRuntime.rom_evalDist, hset,
        evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff]
      constructor
      · intro h H hext
        have hH := h (QueryImpl.ofFn H) ((hagree H).mp hext)
        rwa [← himpl H] at hH
      · intro h f hf
        have hH := h (fun x => f x) (fun x y hxy => hf hxy)
        rwa [himpl, hofFn] at hH
    have hzero : (ProbCompRuntime.rom (X →ₒ Y) cache).evalDist
          (vc.positionBindingExperiment adversary) {true} = 0 ↔
        ∀ H : X → Y, (∀ x y, cache x = some y → H x = y) →
          true ∉ support (simulateQ (VectorCommitment.fixedOracleImpl H)
            (vc.positionBindingExperiment adversary)) := by
      constructor
      · intro h H hext htrue
        have hpos' := hpos.mpr ⟨H, hext, htrue⟩
        rw [h] at hpos'
        exact lt_irrefl 0 hpos'
      · intro h
        by_cases h0 : (ProbCompRuntime.rom (X →ₒ Y) cache).evalDist
            (vc.positionBindingExperiment adversary) {true} = 0
        · exact h0
        · obtain ⟨H, hext, htrue⟩ := hpos.mp (pos_iff_ne_zero.mpr h0)
          exact absurd htrue (h H hext)
    exact ⟨hpos, hone, hzero⟩
  · intro X Y Msg Cm Td Pf ℓ _ _ _ vc adversary
    rw [VectorCommitment.positionBindingAdvantage_def]
  · refine ⟨toyVc, toyAdv, ?_, ?_, ?_⟩ <;>
      rw [toy_exp_eq, ProbCompRuntime.rom_evalDist] <;>
      simp [simulateQ_bind, simulateQ_spec_query, OracleSpec.romImpl_apply_inr,
        randomOracle.run_eq, StateT.run'_eq, StateT.run_bind,
        SampleableType.evalDist_uniformSample_singleton]

#print axioms result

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
