import EthLib.Base.Proofs.MapM
import EthLib.Consensus.BeaconApi.Duties
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.ProposerLookahead
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

namespace Contribution

open EthLib.Base EthLib.Consensus EthLib.Consensus.BeaconApi

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- An upgrade keeps the shifted lookahead agreement: it copies the lookahead
and keeps the slot. -/
private theorem shifted_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    ProposerLookaheadShifted pre post.val := by
  have epoch : getCurrentEpoch post.val.state = getCurrentEpoch pre.state := by
    simp only [getCurrentEpoch, (upgradeFrame_upgradeNext computed).slot]
  unfold ProposerLookaheadShifted currentEpochStart
  refine ⟨Nat.le_of_eq (by rw [epoch]), fun early late _ _ _ => ?_⟩
  rw [epoch, upgradeNext_proposerLookahead computed early]

/-- One step of a run keeps the shifted lookahead agreement. A slot step is
one advance followed by the upgrades due at the slot it reaches; a block
keeps the slot and the lookahead. -/
private theorem shifted_step {x y : ForkedBeaconState preset}
    (step : Step config checks x y) : ProposerLookaheadShifted x y := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    have one : ProposerLookaheadShifted x ⟨x.fork, advanced⟩ := by
      have h := proposerLookaheadShifted_advanceSlots (config := config)
        (checks := checks) 1 (state := x.state) (after := advanced) (by
        simp only [advanceSlots, advancedOk, bind, Except.bind, pure, Except.pure])
      exact h
    exact (processUpgrades_induction
      (forked := ⟨x.fork, advanced⟩) (after := y)
      (property := fun u => x.fork ≤ u.fork ∧ ProposerLookaheadShifted x u)
      (fun {_ post} ⟨le, holds⟩ stepOk => ⟨Nat.le_trans le (Nat.le_of_lt post.property),
        holds.trans (shifted_upgradeNext stepOk) le⟩)
      ⟨Nat.le_refl _, one⟩ upgraded).2
  | @block fork state after engine signed _ ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have frame := frame_processBlock blockRun.processedOk
    have look := processBlock_proposerLookahead blockRun.processedOk
    have epoch : getCurrentEpoch blockRun.result = getCurrentEpoch state := by
      simp only [getCurrentEpoch, frame.slot]
    unfold ProposerLookaheadShifted currentEpochStart
    refine ⟨Nat.le_of_eq (by dsimp only; rw [epoch]), fun early _ _ _ _ => ?_⟩
    dsimp only
    rw [epoch, look]

/-- A whole run keeps the shifted lookahead agreement, including slots of
the epoch already running when the run started. -/
private theorem shifted_run {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : ProposerLookaheadShifted x y := by
  induction run with
  | nil => exact .refl _
  | snoc pre step ih =>
    exact ih.trans (shifted_step step) (fork_le_of_chainSteps pre.chainSteps)

/-- The current epoch never moves back along the shifted agreement. -/
private theorem current_le_of_shifted {x y : ForkedBeaconState preset}
    (shifted : ProposerLookaheadShifted x y) :
    (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat := by
  by_cases hspe : preset.SLOTS_PER_EPOCH.toNat = 0
  · rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, hspe]
    simp
  · have h := shifted.1
    unfold currentEpochStart at h
    have hpos := Nat.pos_of_ne_zero hspe
    have hdiv : (getCurrentEpoch x.state).toNat * preset.SLOTS_PER_EPOCH.toNat /
          preset.SLOTS_PER_EPOCH.toNat ≤
        (getCurrentEpoch y.state).toNat * preset.SLOTS_PER_EPOCH.toNat /
          preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right h
    rwa [Nat.mul_div_cancel _ hpos, Nat.mul_div_cancel _ hpos] at hdiv

/-- The segment of the lookahead that names the proposers of an epoch in
the window has one entry for each slot of the epoch. -/
private theorem segment_length {fork : Fork} {state : BeaconState preset fork}
    (fulu : .fusaka ≤ fork) {epoch : Epoch}
    (window : getCurrentEpoch state ≤ epoch ∧
      epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :
    (((state.proposerLookahead fulu).toList.drop
      ((epoch.toNat - (getCurrentEpoch state).toNat) *
        preset.SLOTS_PER_EPOCH.toNat)).take preset.SLOTS_PER_EPOCH.toNat).length =
      preset.SLOTS_PER_EPOCH.toNat := by
  have hcur : (getCurrentEpoch state).toNat ≤ epoch.toNat :=
    UInt64.le_iff_toNat_le.mp window.1
  have hmul : (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat =
      preset.MIN_SEED_LOOKAHEAD.toNat * preset.SLOTS_PER_EPOCH.toNat +
        preset.SLOTS_PER_EPOCH.toNat := by rw [Nat.add_mul, Nat.one_mul]
  have hle : (epoch.toNat - (getCurrentEpoch state).toNat) *
        preset.SLOTS_PER_EPOCH.toNat ≤
      preset.MIN_SEED_LOOKAHEAD.toNat * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [List.length_take, List.length_drop, Vector.length_toList]
  omega

/-- An entry of the epoch segment is the lookahead entry at its offset. -/
private theorem segment_getElem? {fork : Fork} {state : BeaconState preset fork}
    (fulu : .fusaka ≤ fork) {epoch offset : Nat}
    (inside : offset < preset.SLOTS_PER_EPOCH.toNat) :
    (((state.proposerLookahead fulu).toList.drop
      (epoch * preset.SLOTS_PER_EPOCH.toNat)).take
        preset.SLOTS_PER_EPOCH.toNat)[offset]? =
      (state.proposerLookahead fulu)[epoch * preset.SLOTS_PER_EPOCH.toNat + offset]? := by
  simp only [List.getElem?_take, inside, ↓reduceIte, List.getElem?_drop,
    Vector.getElem?_toList]

/-- Two states joined by a run name the same proposers for an epoch that
both still cover, even after the lookahead has shifted past epoch starts
between them. -/
private theorem segment_eq_of_run {x y : ForkedBeaconState preset} {epoch : Epoch}
    (run : Run config checks x y) (fulu : .fusaka ≤ x.fork)
    (window : getCurrentEpoch x.state ≤ epoch ∧
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (reached : getCurrentEpoch y.state ≤ epoch) :
    ((y.state.proposerLookahead
        (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps))).toList.drop
      ((epoch.toNat - (getCurrentEpoch y.state).toNat) *
        preset.SLOTS_PER_EPOCH.toNat)).take preset.SLOTS_PER_EPOCH.toNat =
    ((x.state.proposerLookahead fulu).toList.drop
      ((epoch.toNat - (getCurrentEpoch x.state).toNat) *
        preset.SLOTS_PER_EPOCH.toNat)).take preset.SLOTS_PER_EPOCH.toNat := by
  have shifted := shifted_run run
  have curLe := current_le_of_shifted shifted
  have hcurx : (getCurrentEpoch x.state).toNat ≤ epoch.toNat :=
    UInt64.le_iff_toNat_le.mp window.1
  have hcury : (getCurrentEpoch y.state).toNat ≤ epoch.toNat :=
    UInt64.le_iff_toNat_le.mp reached
  have windowY : getCurrentEpoch y.state ≤ epoch ∧
      epoch.toNat ≤ (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat :=
    ⟨reached, by omega⟩
  apply List.ext_getElem?
  intro i
  by_cases hi : i < preset.SLOTS_PER_EPOCH.toNat
  · rw [segment_getElem? _ hi, segment_getElem? _ hi]
    have hslotY : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + i -
          currentEpochStart y.state =
        (epoch.toNat - (getCurrentEpoch y.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat + i := by
      have hmul : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat =
          (getCurrentEpoch y.state).toNat * preset.SLOTS_PER_EPOCH.toNat +
            (epoch.toNat - (getCurrentEpoch y.state).toNat) *
              preset.SLOTS_PER_EPOCH.toNat := by
        rw [← Nat.add_mul]
        congr 1
        omega
      unfold currentEpochStart
      omega
    have hslotX : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + i -
          currentEpochStart x.state =
        (epoch.toNat - (getCurrentEpoch x.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat + i := by
      have hmul : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat =
          (getCurrentEpoch x.state).toNat * preset.SLOTS_PER_EPOCH.toNat +
            (epoch.toNat - (getCurrentEpoch x.state).toNat) *
              preset.SLOTS_PER_EPOCH.toNat := by
        rw [← Nat.add_mul]
        congr 1
        omega
      unfold currentEpochStart
      omega
    have low : currentEpochStart y.state ≤
        epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + i := by
      unfold currentEpochStart
      have hmul := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat hcury
      omega
    have high : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + i <
        currentEpochStart x.state +
          (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
      have hmul1 : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ≤
          ((getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) *
            preset.SLOTS_PER_EPOCH.toNat :=
        Nat.mul_le_mul_right _ window.2
      have hmul2 : ((getCurrentEpoch x.state).toNat +
            preset.MIN_SEED_LOOKAHEAD.toNat) * preset.SLOTS_PER_EPOCH.toNat =
          (getCurrentEpoch x.state).toNat * preset.SLOTS_PER_EPOCH.toNat +
            preset.MIN_SEED_LOOKAHEAD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
        rw [Nat.add_mul]
      have hmul3 : (preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
            preset.SLOTS_PER_EPOCH.toNat =
          preset.MIN_SEED_LOOKAHEAD.toNat * preset.SLOTS_PER_EPOCH.toNat +
            preset.SLOTS_PER_EPOCH.toNat := by rw [Nat.add_mul, Nat.one_mul]
      unfold currentEpochStart
      omega
    have h := shifted.2 fulu
      (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps))
      (epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + i) low high
    rw [hslotY, hslotX] at h
    exact h
  · have hlenY := segment_length
      (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps)) windowY
    have hlenX := segment_length fulu window
    have eY : (((y.state.proposerLookahead
        (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps))).toList.drop
      ((epoch.toNat - (getCurrentEpoch y.state).toNat) *
        preset.SLOTS_PER_EPOCH.toNat)).take preset.SLOTS_PER_EPOCH.toNat)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by omega)
    have eX : (((x.state.proposerLookahead fulu).toList.drop
      ((epoch.toNat - (getCurrentEpoch x.state).toNat) *
        preset.SLOTS_PER_EPOCH.toNat)).take preset.SLOTS_PER_EPOCH.toNat)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by omega)
    rw [eY, eX]

/-- From Fulu, the proposer list of an epoch in the window is its lookahead
segment. -/
private theorem epochProposers_eq_segment {fork : Fork}
    {state : BeaconState preset fork} (fulu : .fusaka ≤ fork) {epoch : Epoch}
    (window : getCurrentEpoch state ≤ epoch ∧
      epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :
    epochProposers state epoch = .ok
      (((state.proposerLookahead fulu).toList.drop
        ((epoch.toNat - (getCurrentEpoch state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat)).take preset.SLOTS_PER_EPOCH.toNat) := by
  simp only [epochProposers, fulu, ↓reduceDIte, window, bind, Except.bind,
    pure, Except.pure]
  rfl

/-- From Fulu, an epoch outside the lookahead window, on either side, is
exactly the invalid-epoch error with code 400, for the proposer list and
for the duties endpoint alike. -/
private theorem outside_window {fork : Fork} {state : BeaconState preset fork}
    (fulu : .fusaka ≤ fork) {epoch : Epoch}
    (outside : epoch.toNat < (getCurrentEpoch state).toNat ∨
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < epoch.toNat) :
    epochProposers state epoch = .error (invalidEpoch epoch) ∧
      proposerDuties state epoch = .error (invalidEpoch epoch) := by
  have hnot : ¬(getCurrentEpoch state ≤ epoch ∧
      epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) := by
    intro h
    have hcur : (getCurrentEpoch state).toNat ≤ epoch.toNat :=
      UInt64.le_iff_toNat_le.mp h.1
    rcases outside with h1 | h1 <;> omega
  have hprop : epochProposers state epoch = .error (invalidEpoch epoch) := by
    simp only [epochProposers, fulu, ↓reduceDIte, hnot, ↓reduceIte, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  refine ⟨hprop, ?_⟩
  simp only [proposerDuties, hprop, bind, Except.bind]

/-- Along a run that has not passed the epoch, the proposer list and the
whole duties answer for the epoch are the ones of the first state, errors
included. The registry premise is what makes the public keys agree: every
proposer the segment names already sits in the first registry, and keys
there are a prefix of the keys of every later state. -/
private theorem duties_eq_of_run {x y : ForkedBeaconState preset} {epoch : Epoch}
    (run : Run config checks x y) (fulu : .fusaka ≤ x.fork)
    (window : getCurrentEpoch x.state ≤ epoch ∧
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (registry : ∀ proposer ∈ ((x.state.proposerLookahead fulu).toList.drop
        ((epoch.toNat - (getCurrentEpoch x.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat)).take preset.SLOTS_PER_EPOCH.toNat,
      ∃ validator, getValidator x.state proposer = .ok validator)
    (before : y.fork < .pq)
    (reached : getCurrentEpoch y.state ≤ epoch) :
    epochProposers y.state epoch = epochProposers x.state epoch ∧
      proposerDuties y.state epoch = proposerDuties x.state epoch := by
  have shifted := shifted_run run
  have curLe := current_le_of_shifted shifted
  have fuluY : .fusaka ≤ y.fork :=
    Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps)
  have windowY : getCurrentEpoch y.state ≤ epoch ∧
      epoch.toNat ≤ (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat :=
    ⟨reached, by omega⟩
  have hseg := segment_eq_of_run run fulu window reached
  have hpropX := epochProposers_eq_segment fulu window
  have hpropY : epochProposers y.state epoch = .ok
      (((x.state.proposerLookahead fulu).toList.drop
        ((epoch.toNat - (getCurrentEpoch x.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat)).take preset.SLOTS_PER_EPOCH.toNat) := by
    rw [epochProposers_eq_segment fuluY windowY, hseg]
  refine ⟨by rw [hpropY, hpropX], ?_⟩
  have prefixKeys := (validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps (.inl before)).1
  unfold proposerDuties
  rw [hpropY, hpropX]
  cases hstart : computeStartSlotAtEpoch preset epoch with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok start =>
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure]
    apply mapM_congr
    intro pair member
    obtain ⟨proposer, offset⟩ := pair
    have hmember : proposer ∈ ((x.state.proposerLookahead fulu).toList.drop
        ((epoch.toNat - (getCurrentEpoch x.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat)).take preset.SLOTS_PER_EPOCH.toNat := by
      rw [List.mem_iff_getElem] at member ⊢
      obtain ⟨i, hi, hget⟩ := member
      refine ⟨i, by simpa using hi, ?_⟩
      have hzip : (((x.state.proposerLookahead fulu).toList.drop
          ((epoch.toNat - (getCurrentEpoch x.state).toNat) *
            preset.SLOTS_PER_EPOCH.toNat)).take
              preset.SLOTS_PER_EPOCH.toNat).zipIdx[i] =
          ((((x.state.proposerLookahead fulu).toList.drop
            ((epoch.toNat - (getCurrentEpoch x.state).toNat) *
              preset.SLOTS_PER_EPOCH.toNat)).take
                preset.SLOTS_PER_EPOCH.toNat)[i]'(by simpa using hi), i) := by
        simp
      rw [hzip] at hget
      exact (Prod.mk.injEq .. ▸ hget).1
    obtain ⟨validator, hvalidator⟩ := registry proposer hmember
    obtain ⟨current, hcurrent, hpubkey⟩ :=
      validators_getElem?_of_validatorKeys_prefix prefixKeys
        (getValidator_eq_ok_iff.mp hvalidator)
    have hcurrentOk : getValidator y.state proposer = .ok current :=
      getValidator_eq_ok_iff.mpr hcurrent
    have hnotY : ¬(.pq ≤ y.fork) := by
      intro h
      change Fork.pq.ctorIdx ≤ y.fork.ctorIdx at h
      change y.fork.ctorIdx < Fork.pq.ctorIdx at before
      omega
    have hnotX : ¬(.pq ≤ x.fork) :=
      fun h => hnotY (Nat.le_trans h (fork_le_of_chainSteps run.chainSteps))
    cases hadd : Uint64.addChecked start offset.toUInt64 with
    | error e => rfl
    | ok slot =>
      simp [dutyPubkey, hnotY, hnotX, hvalidator, hcurrentOk, hpubkey]

/-- Proposer duties fetched ahead are branch-stable from Fulu. For an epoch
in the lookahead window of a first state, whose segment proposers already
sit in its registry, two runs from that state give exactly its proposer
list and its duties answer for the epoch as long as neither run has passed
the epoch, including while the epoch is already running and after the
lookahead has shifted. An epoch outside the window on either side is
exactly the invalid-epoch error. And the proposer a duty slot names is the
proposer any run computes when it reaches that slot. -/
theorem result {x a b : ForkedBeaconState preset} {epoch : Epoch}
    (fulu : .fusaka ≤ x.fork)
    (window : getCurrentEpoch x.state ≤ epoch ∧
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (registry : ∀ proposer ∈ ((x.state.proposerLookahead fulu).toList.drop
        ((epoch.toNat - (getCurrentEpoch x.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat)).take preset.SLOTS_PER_EPOCH.toNat,
      ∃ validator, getValidator x.state proposer = .ok validator)
    (runA : Run config checks x a) (runB : Run config checks x b)
    (beforeA : a.fork < .pq) (beforeB : b.fork < .pq) :
    ((getCurrentEpoch a.state ≤ epoch →
        epochProposers a.state epoch = epochProposers x.state epoch ∧
          proposerDuties a.state epoch = proposerDuties x.state epoch) ∧
      (getCurrentEpoch b.state ≤ epoch →
        epochProposers b.state epoch = epochProposers x.state epoch ∧
          proposerDuties b.state epoch = proposerDuties x.state epoch)) ∧
    (∀ {fork : Fork} (state : BeaconState preset fork), .fusaka ≤ fork →
      epoch.toNat < (getCurrentEpoch state).toNat ∨
        (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < epoch.toNat →
      epochProposers state epoch = .error (invalidEpoch epoch) ∧
        proposerDuties state epoch = .error (invalidEpoch epoch)) ∧
    (∀ (y : ForkedBeaconState preset), Run config checks x y →
      ∀ (offset : Nat) (proposer : ValidatorIndex),
        (((x.state.proposerLookahead fulu).toList.drop
          ((epoch.toNat - (getCurrentEpoch x.state).toNat) *
            preset.SLOTS_PER_EPOCH.toNat)).take
              preset.SLOTS_PER_EPOCH.toNat)[offset]? = some proposer →
        offset < preset.SLOTS_PER_EPOCH.toNat →
        y.state.slot.toNat = epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + offset →
        getBeaconProposerIndex y.state = .ok proposer) := by
  refine ⟨⟨fun reached => duties_eq_of_run runA fulu window registry beforeA reached,
    fun reached => duties_eq_of_run runB fulu window registry beforeB reached⟩,
    fun state fuluState outside => outside_window fuluState outside, ?_⟩
  intro y run offset proposer hseg hoffset hslot
  have hcurx : (getCurrentEpoch x.state).toNat ≤ epoch.toNat :=
    UInt64.le_iff_toNat_le.mp window.1
  rw [segment_getElem? fulu hoffset] at hseg
  have hmul : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat =
      (getCurrentEpoch x.state).toNat * preset.SLOTS_PER_EPOCH.toNat +
        (epoch.toNat - (getCurrentEpoch x.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have started : currentEpochStart x.state ≤
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + offset := by
    unfold currentEpochStart
    omega
  have found : (x.state.proposerLookahead fulu)[
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + offset -
        currentEpochStart x.state]? = some proposer := by
    have hindex : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + offset -
          currentEpochStart x.state =
        (epoch.toNat - (getCurrentEpoch x.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat + offset := by
      unfold currentEpochStart
      omega
    rw [hindex]
    exact hseg
  exact run.getBeaconProposerIndex_of_proposerLookahead fulu started found hslot

end Contribution
#print axioms Contribution.result

open Lean in
partial def canonSize : Expr -> Nat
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
  let env <- getEnv
  match env.find? n.getId with
  | some info => logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
  | none => logError m!"not found {n.getId}"
#canon_size Contribution.result
