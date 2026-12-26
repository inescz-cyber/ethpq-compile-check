import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.StrongBound
import Mathlib.Tactic

namespace Contribution

open OracleComp OracleSpec MerkleTreeMultiExtractability

variable {Cfg Query Address Y : Type}

def bindOC {α β : Type} (oa : OracleComp (Query →ₒ Y) α)
    (f : α → OracleComp (Query →ₒ Y) β) : OracleComp (Query →ₒ Y) β := oa >>= f
def pureOC {α : Type} (a : α) : OracleComp (Query →ₒ Y) α := pure a
abbrev ResTy (Query Y St : Type) (config : Configuration Cfg Address) :=
  St × ExtractorState Cfg Query Address Y config × Option ℕ
abbrev RunTy (Query Y St : Type) (config : Configuration Cfg Address) :=
  ℕ → St → ExtractorState Cfg Query Address Y config →
    OracleComp (Query →ₒ Y) (ResTy Query Y St config)

/-- A sequential Merkle multi-commitment adversary that may adaptively stop:
each commitment phase either emits a configuration tag and claimed root, or
stops (`none`), after which the terminal opening phase runs immediately.
This is the executable stopping game whose absence the pinned
`MultiExtractability/Game.lean` records: "`rounds` is a fixed public
horizon. Quantifying the resulting bound over `rounds` supports an adaptive
stopping policy through a uniform maximum, but the executable game does not
itself let the adversary choose when to stop." -/
structure StopAdv (Cfg Query Address Y : Type)
    (config : Configuration Cfg Address) where
  St : Type
  init : St
  commit : ℕ → St → OracleComp (Query →ₒ Y) (Option (Cfg × Y) × St)
  opening : St → ExtractorState Cfg Query Address Y config →
    OracleComp (Query →ₒ Y) (List (OpeningClaim Query Y config))

/-- Run at most `rounds` commitment phases, exiting to the terminal phase as
soon as the adversary stops. The third component reports how many dummy
phases a fixed-horizon padding needs (`none` iff every phase committed). -/
def run {config : Configuration Cfg Address} (St : Type)
    (commit : ℕ → St → OracleComp (Query →ₒ Y) (Option (Cfg × Y) × St)) :
    ℕ → RunTy Query Y St config :=
  fun rounds => Nat.rec
    (motive := fun _ => RunTy Query Y St config)
    (fun _ s e => pureOC (s, e, none))
    (fun rounds ih firstRound s e =>
      bindOC ((commit firstRound s).withQueryLog) fun p =>
        Option.rec
          (motive := fun _ => OracleComp (Query →ₒ Y) (ResTy Query Y St config))
          (pureOC (p.1.2, ExtractorState.mk (e.cumulativeLog ++ p.2) e.checkpoints,
            some (rounds + 1)))
          (fun q => ih (firstRound + 1) p.1.2 (e.record q.1 p.2 q.2))
          p.1.1)
    rounds

theorem run_zero {config : Configuration Cfg Address} (St : Type)
    (commit : ℕ → St → OracleComp (Query →ₒ Y) (Option (Cfg × Y) × St))
    (firstRound : ℕ) (s : St)
    (e : ExtractorState Cfg Query Address Y config) :
    run St commit 0 firstRound s e = pureOC (s, e, none) := rfl

theorem run_succ {config : Configuration Cfg Address} (St : Type)
    (commit : ℕ → St → OracleComp (Query →ₒ Y) (Option (Cfg × Y) × St))
    (rounds firstRound : ℕ) (s : St)
    (e : ExtractorState Cfg Query Address Y config) :
    run St commit (rounds + 1) firstRound s e =
      bindOC ((commit firstRound s).withQueryLog) fun p =>
        Option.rec
          (motive := fun _ => OracleComp (Query →ₒ Y) (ResTy Query Y St config))
          (pureOC (p.1.2, ExtractorState.mk (e.cumulativeLog ++ p.2) e.checkpoints,
            some (rounds + 1)))
          (fun q => run St commit rounds (firstRound + 1) p.1.2
            (e.record q.1 p.2 q.2))
          p.1.1 := rfl


/-- Shared-cache random-oracle interpretation of the stopping game. -/
def exp [DecidableEq Query] [DecidableEq Y]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ) (St : Type) (init : St)
    (commit : ℕ → St → OracleComp (Query →ₒ Y) (Option (Cfg × Y) × St))
    (opening : St → ExtractorState Cfg Query Address Y config →
      OracleComp (Query →ₒ Y) (List (OpeningClaim Query Y config))) :
    OracleComp (Query →ₒ Y)
      (Transcript Cfg Query Address Y config × Option ℕ) :=
  (Query →ₒ Y).withCacheOverlay ∅
    (bindOC (run St commit rounds 0 init ExtractorState.empty) fun p =>
      bindOC ((opening p.1 p.2.1).withQueryLog) fun q =>
        bindOC (verifyOpeningClaims model q.1) fun attempts =>
          pureOC (Transcript.mk p.2.1 attempts q.2, p.2.2))

/-- Append `k` dummy checkpoints (fixed tag and root, cumulative log frozen
at the stopping transcript) to an extractor state. -/
def padState {config : Configuration Cfg Address}
    (tag₀ : Cfg) (root₀ : Y) (k : ℕ)
    (e : ExtractorState Cfg Query Address Y config) :
    ExtractorState Cfg Query Address Y config :=
  { cumulativeLog := e.cumulativeLog
    checkpoints := e.checkpoints ++
      List.replicate k ⟨tag₀, { root := root₀, cumulativeLog := e.cumulativeLog }⟩ }

/-- Strip the last `k` checkpoints, recovering the pre-padding state. -/
def stripState {config : Configuration Cfg Address} (k : ℕ)
    (e : ExtractorState Cfg Query Address Y config) :
    ExtractorState Cfg Query Address Y config :=
  { cumulativeLog := e.cumulativeLog
    checkpoints := e.checkpoints.take (e.checkpoints.length - k) }

theorem stripState_padState {config : Configuration Cfg Address}
    (tag₀ : Cfg) (root₀ : Y) (k : ℕ)
    (e : ExtractorState Cfg Query Address Y config) :
    stripState k (padState tag₀ root₀ k e) = e := by
  simp [stripState, padState]

theorem padState_zero {config : Configuration Cfg Address}
    (tag₀ : Cfg) (root₀ : Y)
    (e : ExtractorState Cfg Query Address Y config) :
    padState tag₀ root₀ 0 e = e := by
  simp [padState]

/-- The fixed-horizon padding of a stopping adversary: after the stop signal
it emits pure dummy commitments `(tag₀, root₀)` for the remaining phases, and
its terminal opening strips the dummy checkpoints before delegating. -/
def paddedAdversary {config : Configuration Cfg Address}
    (A : StopAdv Cfg Query Address Y config) (tag₀ : Cfg) (root₀ : Y) :
    Adversary Cfg Query Address Y config where
  committer :=
    { State := A.St × Option ℕ
      initialState := (A.init, none)
      commit := fun round (s, m) =>
        match m with
        | some k => pure (tag₀, root₀, (s, some (k + 1)))
        | none =>
            (fun (out, s') =>
              match out with
              | none => (tag₀, root₀, (s', some 1))
              | some (tag, root) => (tag, root, (s', none))) <$>
              A.commit round s }
  opening := fun (s, m) e => A.opening s (stripState (m.getD 0) e)

theorem withQueryLog_map {α β : Type} (f : α → β)
    (oa : OracleComp (Query →ₒ Y) α) :
    (f <$> oa).withQueryLog =
      (fun p : α × (Query →ₒ Y).QueryLog => (f p.1, p.2)) <$> oa.withQueryLog := by
  rw [map_eq_bind_pure_comp, OracleComp.withQueryLog_bind]
  simp [OracleComp.withQueryLog_pure, map_eq_bind_pure_comp]

/-- Once stopped, the padded committer emits exactly the dummy checkpoints:
no oracle queries, cumulative log frozen, one dummy per remaining phase. -/
theorem runCommitments_padded_stopped {config : Configuration Cfg Address}
    (A : StopAdv Cfg Query Address Y config) (tag₀ : Cfg) (root₀ : Y)
    (rounds firstRound : ℕ) (s : A.St) (k : ℕ)
    (e : ExtractorState Cfg Query Address Y config) :
    (paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀).committer.runCommitments rounds firstRound
        (s, some k) e =
      pure ((s, some (k + rounds)),
        { cumulativeLog := e.cumulativeLog
          checkpoints := e.checkpoints ++
            List.replicate rounds
              ⟨tag₀, { root := root₀, cumulativeLog := e.cumulativeLog }⟩ }) := by
  induction rounds generalizing firstRound k e with
  | zero =>
      cases e
      simp only [SequentialCommitter.runCommitments, List.replicate_zero,
        List.append_nil, Nat.add_zero]
      rfl
  | succ rounds ih =>
      simp only [SequentialCommitter.runCommitments, paddedAdversary,
        OracleComp.withQueryLog_pure, pure_bind]
      show (paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀).committer.runCommitments rounds
            (firstRound + 1) (s, some (k + 1)) (e.record tag₀ [] root₀) = _
      rw [ih]
      simp only [ExtractorState.record, List.replicate_succ, List.append_assoc,
        List.append_nil, Nat.add_assoc]
      rw [show k + (1 + rounds) = k + (rounds + 1) by omega]
      simp only [List.singleton_append]
      rfl

/-- Coupling: the padded fixed-horizon runner is exactly the stopping runner
followed by appending the reported number of dummy checkpoints. The oracle
query sequence is identical; padding adds only pure dummy phases. -/
theorem runCommitments_padded_running {config : Configuration Cfg Address}
    (A : StopAdv Cfg Query Address Y config) (tag₀ : Cfg) (root₀ : Y)
    (rounds firstRound : ℕ) (s : A.St)
    (e : ExtractorState Cfg Query Address Y config) :
    (paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀).committer.runCommitments rounds firstRound
        (s, none) e =
      (fun p : A.St × ExtractorState Cfg Query Address Y config × Option ℕ =>
        (((p.1, p.2.2), padState tag₀ root₀ (p.2.2.getD 0) p.2.1) :
          (paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀).committer.State ×
            ExtractorState Cfg Query Address Y config)) <$>
        run A.St A.commit rounds firstRound s e := by
  induction rounds generalizing firstRound s e with
  | zero =>
      simp only [SequentialCommitter.runCommitments, run_zero, pureOC, map_pure,
        Option.getD_none, padState_zero]
  | succ rounds ih =>
      simp only [SequentialCommitter.runCommitments, run_succ, paddedAdversary, bindOC, pureOC]
      rw [withQueryLog_map]
      simp only [bind_map_left, map_bind, map_pure]
      apply bind_congr
      rintro ⟨⟨out, s'⟩, log⟩
      cases out with
      | none =>
          show (paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀).committer.runCommitments rounds
                (firstRound + 1) (s', some 1) (e.record tag₀ log root₀) =
              (fun p : A.St × ExtractorState Cfg Query Address Y config ×
                  Option ℕ =>
                ((p.1, p.2.2), padState tag₀ root₀ (p.2.2.getD 0) p.2.1)) <$>
                pure (s', { cumulativeLog := e.cumulativeLog ++ log, checkpoints := e.checkpoints }, some (rounds + 1))
          rw [runCommitments_padded_stopped]
          simp only [padState, ExtractorState.record,
            List.replicate_succ, List.append_assoc, map_pure, Option.getD_some,
            List.append_nil]
          rw [show 1 + rounds = rounds + 1 by omega]
          simp only [List.singleton_append]
          rfl
      | some p =>
          obtain ⟨tag, root⟩ := p
          exact ih (firstRound + 1) s' (e.record tag log root)

/-- The padded fixed-horizon inner game is the stopping inner game with the
transcript's extractor state padded by dummy checkpoints; attempts and the
terminal suffix are unchanged because the padded opening strips the dummies
before delegating. -/
theorem extractabilityInner_padded [DecidableEq Y]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ)
    (A : StopAdv Cfg Query Address Y config) (tag₀ : Cfg) (root₀ : Y) :
    extractabilityInner model config rounds (paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀) =
      (fun p : Transcript Cfg Query Address Y config × Option ℕ =>
        { p.1 with
          extractorState :=
            padState tag₀ root₀ (p.2.getD 0) p.1.extractorState }) <$>
        (bindOC (run A.St A.commit rounds 0 A.init ExtractorState.empty) fun p =>
      bindOC ((A.opening p.1 p.2.1).withQueryLog) fun q =>
        bindOC (verifyOpeningClaims model q.1) fun attempts =>
          pureOC (Transcript.mk p.2.1 attempts q.2, p.2.2)) := by
  unfold extractabilityInner
    SequentialCommitter.runFromEmpty
  rw [show (paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀).committer.initialState =
        (A.init, none) from rfl,
    runCommitments_padded_running]
  simp only [bindOC, pureOC, bind_map_left, map_bind, map_pure]
  apply bind_congr
  rintro ⟨s, e, m⟩
  simp only [paddedAdversary, stripState_padState, bindOC, pureOC, map_bind,
    map_pure]

/-- Dummy checkpoints cannot erase a disagreement: every recorded checkpoint
of the stopping transcript remains recorded, with the same cumulative log,
attempts, and terminal suffix. -/
theorem hasAnyDisagreement_padState [DecidableEq Address] [DecidableEq Y]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    {config : Configuration Cfg Address} (tag₀ : Cfg) (root₀ : Y) (k : ℕ)
    (t : Transcript Cfg Query Address Y config)
    (h : t.HasAnyCheckpointExtractionDisagreement model) :
    ({ t with extractorState := padState tag₀ root₀ k t.extractorState } :
      Transcript Cfg Query Address Y config).HasAnyCheckpointExtractionDisagreement
        model := by
  obtain (⟨tag, attempt, hmem, hckpt, hdis⟩ | ⟨tag, left, right, hl, hr, hdis⟩ |
    ⟨tag, checkpoint, hmem, hdis⟩) := h
  · exact Or.inl ⟨tag, attempt, hmem,
      List.mem_append_left _ hckpt, hdis⟩
  · exact Or.inr (Or.inl ⟨tag, left, right,
      List.mem_append_left _ hl, List.mem_append_left _ hr, hdis⟩)
  · exact Or.inr (Or.inr ⟨tag, checkpoint,
      List.mem_append_left _ hmem, hdis⟩)

/-- The never-stopping embedding reproduces the fixed-horizon runner
exactly, with padding count `none`. -/
theorem run_embed {config : Configuration Cfg Address}
    (A₀ : Adversary Cfg Query Address Y config)
    (rounds firstRound : ℕ) (s : A₀.committer.State)
    (e : ExtractorState Cfg Query Address Y config) :
    run A₀.committer.State
        (fun round s => (fun p => (some (p.1, p.2.1), p.2.2)) <$>
          A₀.committer.commit round s)
        rounds firstRound s e =
      (fun p : A₀.committer.State × ExtractorState Cfg Query Address Y config =>
        ((p.1, p.2, none) :
          A₀.committer.State ×
            ExtractorState Cfg Query Address Y config × Option ℕ)) <$>
        A₀.committer.runCommitments rounds firstRound s e := by
  induction rounds generalizing firstRound s e with
  | zero => simp only [run_zero, pureOC, SequentialCommitter.runCommitments,
      map_pure]
  | succ rounds ih =>
      simp only [run_succ, SequentialCommitter.runCommitments, bindOC]
      rw [withQueryLog_map]
      simp only [bind_map_left, map_bind, map_pure]
      apply bind_congr
      rintro ⟨⟨tag, root, s'⟩, log⟩
      exact ih (firstRound + 1) s' (e.record tag log root)

/-- Adaptive-stopping multi-extractability for sequential Merkle commitments,
closing the fixed-horizon limitation of the pinned
`MultiExtractability/Game.lean`.

Clause 1: for every stopping adversary with per-phase query bounds
`phaseQueryBound`, terminal opening bound `terminalQueryBound`, verifier
overhead `verifierOverhead`, and per-checkpoint node budget `perCheckpoint`,
the strong three-branch disagreement probability in the executable stopping
game is at most the pinned uniform-maximum numerator
`multiCheckpointROMErrorNumerator (rounds * perCheckpoint) rounds
verifierOverhead (commitmentQueryBudget phaseQueryBound rounds 0 +
terminalQueryBound)` over `|Y|`. The proof couples the stopping game to the
fixed-horizon game of the padded adversary: identical oracle queries, dummy
phases pure, so the query budget is unchanged, and dummy checkpoints cannot
erase a disagreement.

Clause 2 (sharpness of the embedding): every fixed-horizon adversary is
realized by a never-stopping stopping adversary (same state, initial state
and opening; commit wrapped in `some`) whose experiment is exactly the
pinned fixed-horizon experiment with padding count `none`, hence exactly
the same disagreement probability: the stopping game is a strict
generalization with no probability loss on the old interface. The stopping
adversary is presented by its components `(St, init, commit, opening)`:
at each phase `commit` emits a tag and root or stops (`none`). -/
theorem result [DecidableEq Query] [DecidableEq Address] [DecidableEq Y]
    [Finite Y] [UniformAnswerMeasure (Query →ₒ Y)]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ)
    (tag₀ : Cfg) (root₀ : Y) (St : Type) (init : St)
    (commit : ℕ → St → OracleComp (Query →ₒ Y) (Option (Cfg × Y) × St))
    (opening : St → ExtractorState Cfg Query Address Y config →
      OracleComp (Query →ₒ Y) (List (OpeningClaim Query Y config)))
    (phaseQueryBound : ℕ → ℕ)
    (terminalQueryBound verifierOverhead perCheckpoint : ℕ)
    (hcommit : ∀ round s,
      IsTotalQueryBound (commit round s) (phaseQueryBound round))
    (hopening : ∀ s e,
      IsTotalQueryBound (opening s e) terminalQueryBound)
    (hverifier : ∀ s e claims,
      claims ∈ support (opening s e) →
        claimsQueryCount claims ≤ verifierOverhead)
    (hconfig : ∀ tag, config.nodeBudget tag ≤ perCheckpoint) :
    Pr{let z ← exp model config rounds St init commit opening}[
        z.1.HasAnyCheckpointExtractionDisagreement model] ≤
      (multiCheckpointROMErrorNumerator (rounds * perCheckpoint) rounds
          verifierOverhead
          (commitmentQueryBudget phaseQueryBound rounds 0 +
            terminalQueryBound) : ENNReal) * (Nat.card Y : ENNReal)⁻¹ ∧
    ∀ A₀ : Adversary Cfg Query Address Y config,
      ∃ (St : Type) (init : St)
        (commit : ℕ → St → OracleComp (Query →ₒ Y) (Option (Cfg × Y) × St))
        (opening : St → ExtractorState Cfg Query Address Y config →
          OracleComp (Query →ₒ Y) (List (OpeningClaim Query Y config))),
        exp model config rounds St init commit opening =
          (fun t : Transcript Cfg Query Address Y config => (t, none)) <$>
            extractabilityExperiment model config rounds A₀ := by
  constructor
  · -- Clause 1: couple to the padded fixed-horizon adversary.
    have hpad_commit : ∀ round (st : St × Option ℕ),
        IsTotalQueryBound
          ((paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀).committer.commit round st)
          (phaseQueryBound round) := by
      intro round ⟨s, m⟩
      cases m with
      | some k =>
          exact IsTotalQueryBound.mono trivial (Nat.zero_le _)
      | none =>
          simp only [paddedAdversary]
          exact (isQueryBound_map_iff (commit round s) _
            (phaseQueryBound round) (fun _ b => 0 < b)
            (fun _ b => b - 1)).mpr (hcommit round s)
    have hpad_opening : ∀ (st : St × Option ℕ)
        (e : ExtractorState Cfg Query Address Y config),
        IsTotalQueryBound ((paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀).opening st e)
          terminalQueryBound := by
      rintro ⟨s, m⟩ e
      exact hopening s (stripState (m.getD 0) e)
    have hpad_verifier :
        (paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀).HasVerifierQueryBound verifierOverhead := by
      rintro ⟨s, m⟩ e claims hclaims
      exact hverifier s (stripState (m.getD 0) e) claims hclaims
    have hbound :=
      anyCheckpointDisagreement_rom_bound_of_phaseQueryBounds model config rounds
        (paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀) phaseQueryBound terminalQueryBound
        (rounds * perCheckpoint) rounds verifierOverhead perCheckpoint
        hpad_commit hpad_opening hpad_verifier hconfig le_rfl le_rfl
    refine le_trans ?_ hbound
    -- Probability coupling through the cache overlay.
    have hexp : extractabilityExperiment model config rounds
          (paddedAdversary ⟨St, init, commit, opening⟩ tag₀ root₀) =
        (fun p : Transcript Cfg Query Address Y config × Option ℕ =>
          { p.1 with
            extractorState :=
              padState tag₀ root₀ (p.2.getD 0) p.1.extractorState }) <$>
          exp model config rounds St init commit opening := by
      unfold extractabilityExperiment exp
        OracleSpec.withCacheOverlay
      rw [extractabilityInner_padded]
      simp [StateT.run'_eq, Functor.map_map]
    rw [hexp, prEvent_map]
    exact prEvent_mono _ _ _ fun p hp =>
      hasAnyDisagreement_padState model tag₀ root₀ (p.2.getD 0) p.1 hp
  · -- Clause 2: never-stopping embedding is exact.
    intro A₀
    refine ⟨A₀.committer.State, A₀.committer.initialState,
      fun round s => (fun p => (some (p.1, p.2.1), p.2.2)) <$>
        A₀.committer.commit round s,
      A₀.opening, ?_⟩
    have hinner : (bindOC (run A₀.committer.State
          (fun round s => (fun p => (some (p.1, p.2.1), p.2.2)) <$>
            A₀.committer.commit round s)
          rounds 0 A₀.committer.initialState ExtractorState.empty) fun p =>
        bindOC ((A₀.opening p.1 p.2.1).withQueryLog) fun q =>
          bindOC (verifyOpeningClaims model q.1) fun attempts =>
            pureOC (Transcript.mk p.2.1 attempts q.2, p.2.2)) =
        (fun t : Transcript Cfg Query Address Y config => (t, none)) <$>
          extractabilityInner model config rounds A₀ := by
      unfold extractabilityInner SequentialCommitter.runFromEmpty
      rw [run_embed]
      simp only [bindOC, pureOC, bind_map_left, map_bind, map_pure]
      apply bind_congr
      rintro ⟨s, e⟩
      rfl
    have hexp : exp model config rounds A₀.committer.State
          A₀.committer.initialState
          (fun round s => (fun p => (some (p.1, p.2.1), p.2.2)) <$>
            A₀.committer.commit round s)
          A₀.opening =
        (fun t : Transcript Cfg Query Address Y config => (t, none)) <$>
          extractabilityExperiment model config rounds A₀ := by
      unfold exp extractabilityExperiment
        OracleSpec.withCacheOverlay
      rw [hinner]
      simp [StateT.run'_eq, Functor.map_map]
    exact hexp

end Contribution

#print axioms Contribution.result

namespace MeasureAux
open Lean
def renderLevel : Level → String
  | .zero => "0"
  | .succ l => "(succ " ++ renderLevel l ++ ")"
  | .max a b => "(max " ++ renderLevel a ++ " " ++ renderLevel b ++ ")"
  | .imax a b => "(imax " ++ renderLevel a ++ " " ++ renderLevel b ++ ")"
  | .param _ => "u0"
  | .mvar _ => "u0"
def biStr : BinderInfo → String
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"
def render : Expr → String
  | .bvar i => "#" ++ toString i
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort l => "(Sort " ++ renderLevel l ++ ")"
  | .const n ls => n.toString ++ (if ls.isEmpty then "" else ".{" ++ String.intercalate "," (ls.map renderLevel) ++ "}")
  | .app f a => "(app " ++ render f ++ " " ++ render a ++ ")"
  | .lam _ t b bi => "(lambda " ++ render t ++ " " ++ render b ++ " " ++ biStr bi ++ ")"
  | .forallE _ t b bi => "(forall " ++ render t ++ " " ++ render b ++ " " ++ biStr bi ++ ")"
  | .letE _ t v b _ => "(let " ++ render t ++ " " ++ render v ++ " " ++ render b ++ " default)"
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => toString (repr s)
  | .mdata _ e => render e
  | .proj n i e => "(proj " ++ n.toString ++ " " ++ toString i ++ " " ++ render e ++ ")"
def consts : Expr → List Name
  | .const n _ => [n]
  | .app f a => consts f ++ consts a
  | .lam _ t b _ => consts t ++ consts b
  | .forallE _ t b _ => consts t ++ consts b
  | .letE _ t v b _ => consts t ++ consts v ++ consts b
  | .mdata _ e => consts e
  | .proj n _ e => n :: consts e
  | _ => []
end MeasureAux

open Lean Elab Command MeasureAux in
elab "#measure" : command => do
  let env ← getEnv
  let isLocal (n : Name) : Bool := (n.toString.splitOn "Contribution").length > 1
  let some info := env.find? `Contribution.result | throwError "no result"
  let thmStr := "theorem : " ++ render info.type
  let mut total := thmStr.length
  let mut seen : List Name := []
  let mut queue : List Name := (consts info.type).filter isLocal
  let mut report := "MEASURE theorem=" ++ toString thmStr.length ++ "\n"
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if !seen.contains n then
      seen := n :: seen
      match env.find? n with
      | none => report := report ++ "MEASURE missing " ++ n.toString ++ "\n"
      | some ci =>
        let mut s := "\n" ++ n.toString ++ " : " ++ render ci.type
        let mut refs := consts ci.type
        match ci with
        | .defnInfo d => s := s ++ " := " ++ render d.value; refs := refs ++ consts d.value
        | .inductInfo d =>
          for c in d.ctors do queue := c :: queue
          queue := (n ++ `rec) :: queue
        | .recInfo d =>
          for r in d.rules do
            s := s ++ "\nrule " ++ r.ctor.toString ++ " := " ++ render r.rhs
            refs := refs ++ consts r.rhs
        | _ => pure ()
        total := total + s.length
        report := report ++ "MEASURE def " ++ n.toString ++ "=" ++ toString s.length ++ "\n"
        for r in refs do
          if isLocal r && !seen.contains r then queue := r :: queue
  report := report ++ "MEASURE total=" ++ toString total ++ " limit=32768"
  logInfo report

#measure
