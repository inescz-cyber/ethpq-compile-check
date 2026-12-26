import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.StrongBound
import Mathlib.Tactic

namespace Contribution

open OracleComp OracleSpec MerkleTreeMultiExtractability

variable {Cfg Query Address Y : Type}

/-- A sequential Merkle multi-commitment adversary that may adaptively stop:
each commitment phase either emits a configuration tag and claimed root, or
stops (`none`), after which the terminal opening phase runs immediately.
This is the executable stopping game whose absence the pinned
`MultiExtractability/Game.lean` records: "`rounds` is a fixed public
horizon. Quantifying the resulting bound over `rounds` supports an adaptive
stopping policy through a uniform maximum, but the executable game does not
itself let the adversary choose when to stop." -/
private structure StoppingAdversary (Cfg Query Address Y : Type)
    (config : Configuration Cfg Address) where
  State : Type
  initialState : State
  commit : ℕ → State → OracleComp (Query →ₒ Y) (Option (Cfg × Y) × State)
  opening : State → ExtractorState Cfg Query Address Y config →
    OracleComp (Query →ₒ Y) (List (OpeningClaim Query Y config))

/-- Extend the cumulative transcript without recording a checkpoint: the
queries made by the stopping phase itself remain part of the shared ROM
transcript seen by the terminal phase. -/
private def extendLog {config : Configuration Cfg Address}
    (e : ExtractorState Cfg Query Address Y config)
    (log : MerkleTreeExtractor.QueryLog Query Y) :
    ExtractorState Cfg Query Address Y config :=
  { cumulativeLog := e.cumulativeLog ++ log, checkpoints := e.checkpoints }

/-- Run at most `rounds` commitment phases, exiting to the terminal phase as
soon as the adversary stops. The third component reports how many dummy
phases a fixed-horizon padding needs (`none` iff every phase committed). -/
private def runStopping {config : Configuration Cfg Address}
    (A : StoppingAdversary Cfg Query Address Y config) :
    ℕ → ℕ → A.State → ExtractorState Cfg Query Address Y config →
      OracleComp (Query →ₒ Y)
        (A.State × ExtractorState Cfg Query Address Y config × Option ℕ)
  | 0, _, s, e => pure (s, e, none)
  | rounds + 1, firstRound, s, e => do
      let ((out, s'), log) ← (A.commit firstRound s).withQueryLog
      match out with
      | none => pure (s', extendLog e log, some (rounds + 1))
      | some (tag, root) =>
          runStopping A rounds (firstRound + 1) s' (e.record tag log root)

/-- The stopping game before random-oracle semantics are installed: adaptive
commitments, then terminal claims, honest verification, and the transcript
paired with the padding count. -/
private def stoppingInner [DecidableEq Y]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ)
    (A : StoppingAdversary Cfg Query Address Y config) :
    OracleComp (Query →ₒ Y)
      (Transcript Cfg Query Address Y config × Option ℕ) := do
  let (s, e, m) ← runStopping A rounds 0 A.initialState ExtractorState.empty
  let (claims, terminalSuffix) ← (A.opening s e).withQueryLog
  let attempts ← verifyOpeningClaims model claims
  return ({ extractorState := e, attempts, terminalSuffix }, m)

/-- Shared-cache random-oracle interpretation of the stopping game. -/
private def stoppingExperiment [DecidableEq Query] [DecidableEq Y]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ)
    (A : StoppingAdversary Cfg Query Address Y config) :
    OracleComp (Query →ₒ Y)
      (Transcript Cfg Query Address Y config × Option ℕ) :=
  (Query →ₒ Y).withCacheOverlay ∅ (stoppingInner model config rounds A)

/-- Append `k` dummy checkpoints (fixed tag and root, cumulative log frozen
at the stopping transcript) to an extractor state. -/
private def padState {config : Configuration Cfg Address}
    (tag₀ : Cfg) (root₀ : Y) (k : ℕ)
    (e : ExtractorState Cfg Query Address Y config) :
    ExtractorState Cfg Query Address Y config :=
  { cumulativeLog := e.cumulativeLog
    checkpoints := e.checkpoints ++
      List.replicate k ⟨tag₀, { root := root₀, cumulativeLog := e.cumulativeLog }⟩ }

/-- Strip the last `k` checkpoints, recovering the pre-padding state. -/
private def stripState {config : Configuration Cfg Address} (k : ℕ)
    (e : ExtractorState Cfg Query Address Y config) :
    ExtractorState Cfg Query Address Y config :=
  { cumulativeLog := e.cumulativeLog
    checkpoints := e.checkpoints.take (e.checkpoints.length - k) }

private theorem stripState_padState {config : Configuration Cfg Address}
    (tag₀ : Cfg) (root₀ : Y) (k : ℕ)
    (e : ExtractorState Cfg Query Address Y config) :
    stripState k (padState tag₀ root₀ k e) = e := by
  simp [stripState, padState]

private theorem padState_zero {config : Configuration Cfg Address}
    (tag₀ : Cfg) (root₀ : Y)
    (e : ExtractorState Cfg Query Address Y config) :
    padState tag₀ root₀ 0 e = e := by
  simp [padState]

/-- The fixed-horizon padding of a stopping adversary: after the stop signal
it emits pure dummy commitments `(tag₀, root₀)` for the remaining phases, and
its terminal opening strips the dummy checkpoints before delegating. -/
private def paddedAdversary {config : Configuration Cfg Address}
    (A : StoppingAdversary Cfg Query Address Y config) (tag₀ : Cfg) (root₀ : Y) :
    Adversary Cfg Query Address Y config where
  committer :=
    { State := A.State × Option ℕ
      initialState := (A.initialState, none)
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

/-- A fixed-horizon adversary viewed as a stopping adversary that never
stops. -/
private def embedStopping {config : Configuration Cfg Address}
    (A₀ : Adversary Cfg Query Address Y config) :
    StoppingAdversary Cfg Query Address Y config where
  State := A₀.committer.State
  initialState := A₀.committer.initialState
  commit := fun round s =>
    (fun (tag, root, s') => (some (tag, root), s')) <$>
      A₀.committer.commit round s
  opening := A₀.opening

private theorem withQueryLog_map {α β : Type} (f : α → β)
    (oa : OracleComp (Query →ₒ Y) α) :
    (f <$> oa).withQueryLog =
      (fun p : α × (Query →ₒ Y).QueryLog => (f p.1, p.2)) <$> oa.withQueryLog := by
  rw [map_eq_bind_pure_comp, OracleComp.withQueryLog_bind]
  simp [OracleComp.withQueryLog_pure, map_eq_bind_pure_comp]

/-- Once stopped, the padded committer emits exactly the dummy checkpoints:
no oracle queries, cumulative log frozen, one dummy per remaining phase. -/
private theorem runCommitments_padded_stopped {config : Configuration Cfg Address}
    (A : StoppingAdversary Cfg Query Address Y config) (tag₀ : Cfg) (root₀ : Y)
    (rounds firstRound : ℕ) (s : A.State) (k : ℕ)
    (e : ExtractorState Cfg Query Address Y config) :
    (paddedAdversary A tag₀ root₀).committer.runCommitments rounds firstRound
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
      show (paddedAdversary A tag₀ root₀).committer.runCommitments rounds
            (firstRound + 1) (s, some (k + 1)) (e.record tag₀ [] root₀) = _
      rw [ih]
      simp only [ExtractorState.record, List.replicate_succ, List.append_assoc,
        List.append_nil, Nat.add_assoc]
      rw [show k + (1 + rounds) = k + (rounds + 1) by omega]
      simp only [List.singleton_append]

/-- Coupling: the padded fixed-horizon runner is exactly the stopping runner
followed by appending the reported number of dummy checkpoints. The oracle
query sequence is identical; padding adds only pure dummy phases. -/
private theorem runCommitments_padded_running {config : Configuration Cfg Address}
    (A : StoppingAdversary Cfg Query Address Y config) (tag₀ : Cfg) (root₀ : Y)
    (rounds firstRound : ℕ) (s : A.State)
    (e : ExtractorState Cfg Query Address Y config) :
    (paddedAdversary A tag₀ root₀).committer.runCommitments rounds firstRound
        (s, none) e =
      (fun p : A.State × ExtractorState Cfg Query Address Y config × Option ℕ =>
        ((p.1, p.2.2), padState tag₀ root₀ (p.2.2.getD 0) p.2.1)) <$>
        runStopping A rounds firstRound s e := by
  induction rounds generalizing firstRound s e with
  | zero =>
      simp only [SequentialCommitter.runCommitments, runStopping, map_pure,
        Option.getD_none, padState_zero]
      rfl
  | succ rounds ih =>
      simp only [SequentialCommitter.runCommitments, runStopping, paddedAdversary]
      rw [withQueryLog_map]
      simp only [bind_map_left, map_bind, map_pure]
      apply bind_congr
      rintro ⟨⟨out, s'⟩, log⟩
      cases out with
      | none =>
          show (paddedAdversary A tag₀ root₀).committer.runCommitments rounds
                (firstRound + 1) (s', some 1) (e.record tag₀ log root₀) =
              (fun p : A.State × ExtractorState Cfg Query Address Y config ×
                  Option ℕ =>
                ((p.1, p.2.2), padState tag₀ root₀ (p.2.2.getD 0) p.2.1)) <$>
                pure (s', extendLog e log, some (rounds + 1))
          rw [runCommitments_padded_stopped]
          simp only [padState, extendLog, ExtractorState.record,
            List.replicate_succ, List.append_assoc, map_pure, Option.getD_some,
            List.append_nil]
          rw [show 1 + rounds = rounds + 1 by omega]
          simp only [List.singleton_append]
      | some p =>
          obtain ⟨tag, root⟩ := p
          exact ih (firstRound + 1) s' (e.record tag log root)

/-- The padded fixed-horizon inner game is the stopping inner game with the
transcript's extractor state padded by dummy checkpoints; attempts and the
terminal suffix are unchanged because the padded opening strips the dummies
before delegating. -/
private theorem extractabilityInner_padded [DecidableEq Y]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ)
    (A : StoppingAdversary Cfg Query Address Y config) (tag₀ : Cfg) (root₀ : Y) :
    extractabilityInner model config rounds (paddedAdversary A tag₀ root₀) =
      (fun p : Transcript Cfg Query Address Y config × Option ℕ =>
        { p.1 with
          extractorState :=
            padState tag₀ root₀ (p.2.getD 0) p.1.extractorState }) <$>
        stoppingInner model config rounds A := by
  unfold extractabilityInner stoppingInner
    SequentialCommitter.runFromEmpty
  rw [show (paddedAdversary A tag₀ root₀).committer.initialState =
        (A.initialState, none) from rfl,
    runCommitments_padded_running]
  show (do
      let (s, e, m) ← runStopping A rounds 0 A.initialState ExtractorState.empty
      let (claims, terminalSuffix) ←
        ((paddedAdversary A tag₀ root₀).opening (s, m)
          (padState tag₀ root₀ (m.getD 0) e)).withQueryLog
      let att ← verifyOpeningClaims model claims
      pure ({ extractorState := padState tag₀ root₀ (m.getD 0) e,
        attempts := att, terminalSuffix := terminalSuffix } :
        Transcript Cfg Query Address Y config)) =
    do
      let (s, e, m) ← runStopping A rounds 0 A.initialState ExtractorState.empty
      let (claims, terminalSuffix) ← (A.opening s e).withQueryLog
      let att ← verifyOpeningClaims model claims
      pure ({ extractorState := padState tag₀ root₀ (m.getD 0) e,
        attempts := att, terminalSuffix := terminalSuffix } :
        Transcript Cfg Query Address Y config)
  apply bind_congr
  rintro ⟨s, e, m⟩
  simp only [paddedAdversary, stripState_padState]

/-- Dummy checkpoints cannot erase a disagreement: every recorded checkpoint
of the stopping transcript remains recorded, with the same cumulative log,
attempts, and terminal suffix. -/
private theorem hasAnyDisagreement_padState [DecidableEq Address] [DecidableEq Y]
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
private theorem runStopping_embedStopping {config : Configuration Cfg Address}
    (A₀ : Adversary Cfg Query Address Y config)
    (rounds firstRound : ℕ) (s : A₀.committer.State)
    (e : ExtractorState Cfg Query Address Y config) :
    runStopping (embedStopping A₀) rounds firstRound s e =
      (fun p : A₀.committer.State × ExtractorState Cfg Query Address Y config =>
        (p.1, p.2, none)) <$>
        A₀.committer.runCommitments rounds firstRound s e := by
  induction rounds generalizing firstRound s e with
  | zero => rfl
  | succ rounds ih =>
      simp only [runStopping, SequentialCommitter.runCommitments, embedStopping]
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

Clause 2 (sharpness of the embedding): a fixed-horizon adversary that never
stops has exactly the same disagreement probability in the stopping game as
in the pinned fixed-horizon game, so the stopping game is a strict
generalization with no probability loss on the old interface. -/
theorem result [DecidableEq Query] [DecidableEq Address] [DecidableEq Y]
    [Finite Y] [UniformAnswerMeasure (Query →ₒ Y)]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ)
    (tag₀ : Cfg) (root₀ : Y)
    (A : StoppingAdversary Cfg Query Address Y config)
    (phaseQueryBound : ℕ → ℕ)
    (terminalQueryBound verifierOverhead perCheckpoint : ℕ)
    (hcommit : ∀ round s,
      IsTotalQueryBound (A.commit round s) (phaseQueryBound round))
    (hopening : ∀ s e,
      IsTotalQueryBound (A.opening s e) terminalQueryBound)
    (hverifier : ∀ s e claims,
      claims ∈ support (A.opening s e) →
        claimsQueryCount claims ≤ verifierOverhead)
    (hconfig : ∀ tag, config.nodeBudget tag ≤ perCheckpoint) :
    Pr{let z ← stoppingExperiment model config rounds A}[
        z.1.HasAnyCheckpointExtractionDisagreement model] ≤
      (multiCheckpointROMErrorNumerator (rounds * perCheckpoint) rounds
          verifierOverhead
          (commitmentQueryBudget phaseQueryBound rounds 0 +
            terminalQueryBound) : ENNReal) * (Nat.card Y : ENNReal)⁻¹ ∧
    ∀ A₀ : Adversary Cfg Query Address Y config,
      Pr{let z ← stoppingExperiment model config rounds (embedStopping A₀)}[
          z.1.HasAnyCheckpointExtractionDisagreement model] =
        Pr{let z ← extractabilityExperiment model config rounds A₀}[
          z.HasAnyCheckpointExtractionDisagreement model] := by
  constructor
  · -- Clause 1: couple to the padded fixed-horizon adversary.
    have hpad_commit : ∀ round (st : A.State × Option ℕ),
        IsTotalQueryBound
          ((paddedAdversary A tag₀ root₀).committer.commit round st)
          (phaseQueryBound round) := by
      intro round ⟨s, m⟩
      cases m with
      | some k =>
          exact IsTotalQueryBound.mono trivial (Nat.zero_le _)
      | none =>
          simp only [paddedAdversary]
          exact (isQueryBound_map_iff (A.commit round s) _
            (phaseQueryBound round) (fun _ b => 0 < b)
            (fun _ b => b - 1)).mpr (hcommit round s)
    have hpad_opening : ∀ (st : A.State × Option ℕ)
        (e : ExtractorState Cfg Query Address Y config),
        IsTotalQueryBound ((paddedAdversary A tag₀ root₀).opening st e)
          terminalQueryBound := by
      rintro ⟨s, m⟩ e
      exact hopening s (stripState (m.getD 0) e)
    have hpad_verifier :
        (paddedAdversary A tag₀ root₀).HasVerifierQueryBound verifierOverhead := by
      rintro ⟨s, m⟩ e claims hclaims
      exact hverifier s (stripState (m.getD 0) e) claims hclaims
    have hbound :=
      anyCheckpointDisagreement_rom_bound_of_phaseQueryBounds model config rounds
        (paddedAdversary A tag₀ root₀) phaseQueryBound terminalQueryBound
        (rounds * perCheckpoint) rounds verifierOverhead perCheckpoint
        hpad_commit hpad_opening hpad_verifier hconfig le_rfl le_rfl
    refine le_trans ?_ hbound
    -- Probability coupling through the cache overlay.
    have hexp : extractabilityExperiment model config rounds
          (paddedAdversary A tag₀ root₀) =
        (fun p : Transcript Cfg Query Address Y config × Option ℕ =>
          { p.1 with
            extractorState :=
              padState tag₀ root₀ (p.2.getD 0) p.1.extractorState }) <$>
          stoppingExperiment model config rounds A := by
      unfold extractabilityExperiment stoppingExperiment
        OracleSpec.withCacheOverlay
      rw [extractabilityInner_padded]
      simp [StateT.run'_eq, Functor.map_map]
    rw [hexp, prEvent_map]
    exact prEvent_mono _ _ _ fun p hp =>
      hasAnyDisagreement_padState model tag₀ root₀ (p.2.getD 0) p.1 hp
  · -- Clause 2: never-stopping embedding is exact.
    intro A₀
    have hinner : stoppingInner model config rounds (embedStopping A₀) =
        (fun t : Transcript Cfg Query Address Y config => (t, none)) <$>
          extractabilityInner model config rounds A₀ := by
      unfold stoppingInner extractabilityInner SequentialCommitter.runFromEmpty
      rw [show (embedStopping A₀).initialState =
            A₀.committer.initialState from rfl,
        runStopping_embedStopping]
      show (do
          let (s, e) ← A₀.committer.runCommitments rounds 0
            A₀.committer.initialState ExtractorState.empty
          let (claims, terminalSuffix) ←
            ((embedStopping A₀).opening s e).withQueryLog
          let att ← verifyOpeningClaims model claims
          pure (({ extractorState := e, attempts := att,
            terminalSuffix := terminalSuffix } :
            Transcript Cfg Query Address Y config), none)) =
        do
          let (s, e) ← A₀.committer.runCommitments rounds 0
            A₀.committer.initialState ExtractorState.empty
          let (claims, terminalSuffix) ← (A₀.opening s e).withQueryLog
          let att ← verifyOpeningClaims model claims
          pure (({ extractorState := e, attempts := att,
            terminalSuffix := terminalSuffix } :
            Transcript Cfg Query Address Y config), none)
      apply bind_congr
      rintro ⟨s, e⟩
      rfl
    have hexp : stoppingExperiment model config rounds (embedStopping A₀) =
        (fun t : Transcript Cfg Query Address Y config => (t, none)) <$>
          extractabilityExperiment model config rounds A₀ := by
      unfold stoppingExperiment extractabilityExperiment
        OracleSpec.withCacheOverlay
      rw [hinner]
      simp [StateT.run'_eq, Functor.map_map]
    rw [hexp, prEvent_map]

end Contribution

#print axioms Contribution.result
