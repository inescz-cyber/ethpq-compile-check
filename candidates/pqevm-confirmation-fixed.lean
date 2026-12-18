import EthLib.Consensus.ForkChoice.FastConfirmation

namespace Contribution

open EthLib.Consensus
open EthLib.Base

/-- Over-100 confirmation-threshold defect in the pinned fast-confirmation
    honest-support computation
    (`EthLib.Consensus.ForkChoice.Store.computeHonestFfgSupportForCurrentTarget`,
    EthLib@7e6e4b91, `EthLib/Consensus/ForkChoice/FastConfirmation.lean`).

    The honest share of the slots to come is computed as
    `subChecked 100 config.CONFIRMATION_BYZANTINE_THRESHOLD` and fails
    with an underflow error when the config field exceeds 100, before
    any support total is returned. `Config` constrains the field in
    no way: a plain `UInt64`, 25 on mainnet. The same checked
    subtraction is unchanged on upstream master at filing time.

    The normative fast-confirmation definition instead computes the
    remaining honest weight as
    `remaining_ffg_weight // 100 * (100 - CONFIRMATION_BYZANTINE_THRESHOLD)`
    in signed arithmetic and adds it to the saturating minimum honest
    support; at the value 101 with remaining weight 100 and minimum
    honest support 1000 the normative total is 999, a plain success,
    where the pinned computation fails outright. The direction is a
    liveness failure of the confirmation check, not a silently wrong
    confirmation.

    The clauses pin the exact honest-share expression down on the
    mainnet config with only the field raised to 101, against the
    unmodified mainnet contrast:

    1. Threshold 101: the honest-share computation is the underflow
       error, so the honest-support computation fails.
    2. Contrast: unmodified mainnet honest share is 75.
    3. Store level (wave 33): for every preset, fork, config with
       threshold exactly 101, store and head, once every step before
       the honest share succeeds (current slot, pulled-up head state,
       total active balance, current-target score, epoch start, last
       slot, committee weight, remaining weight), the pinned
       `computeHonestFfgSupportForCurrentTarget` itself returns the
       arithmetic underflow error. The failure is the function's own
       result, not only of its honest-share expression. -/
theorem result :
    (∀ config : Config, config.CONFIRMATION_BYZANTINE_THRESHOLD = 101 →
        Uint64.subChecked 100 config.CONFIRMATION_BYZANTINE_THRESHOLD
          = .error (.underflow 100 101))
    ∧ Uint64.subChecked 100 Config.mainnet.CONFIRMATION_BYZANTINE_THRESHOLD
        = .ok 75
    ∧ (∀ {preset : Preset} {fork : EthLib.Base.Fork}
        (config : Config) (store : Store preset fork) (head : Root)
        (currentSlot epochStart lastSlot : Slot)
        (balanceSource : BeaconState preset fork)
        (totalActiveBalance ffgSupport ffgWeight remaining : Gwei),
        config.CONFIRMATION_BYZANTINE_THRESHOLD = 101 →
        store.getCurrentSlot config = .ok currentSlot →
        store.getPulledUpHeadState config head = .ok balanceSource →
        (getTotalActiveBalance balanceSource).mapError
            ForkChoiceError.accessor = .ok totalActiveBalance →
        store.getCurrentTargetScore config head = .ok ffgSupport →
        (computeStartSlotAtEpoch preset
            (computeEpochAtSlot preset currentSlot)).mapError
            ForkChoiceError.arith = .ok epochStart →
        (Uint64.subChecked currentSlot 1).mapError
            ForkChoiceError.arith = .ok lastSlot →
        store.computeCommitteeWeightBetweenSlots config head
            balanceSource epochStart lastSlot = .ok ffgWeight →
        (Uint64.subChecked totalActiveBalance ffgWeight).mapError
            ForkChoiceError.arith = .ok remaining →
        store.computeHonestFfgSupportForCurrentTarget config head
          = .error (.arith (.underflow 100 101)))
    -- Family (wave 36): the store-level failure is not specific
    -- to 101. For every threshold beta above 100, under the same
    -- earlier-steps-succeed hypotheses, the pinned function
    -- returns the underflow error for that beta, so no value the
    -- unconstrained UInt64 field admits above 100 ever yields a
    -- support total.
    ∧ (∀ {preset : Preset} {fork : EthLib.Base.Fork}
        (beta : UInt64)
        (config : Config) (store : Store preset fork) (head : Root)
        (currentSlot epochStart lastSlot : Slot)
        (balanceSource : BeaconState preset fork)
        (totalActiveBalance ffgSupport ffgWeight remaining : Gwei),
        100 < beta →
        config.CONFIRMATION_BYZANTINE_THRESHOLD = beta →
        store.getCurrentSlot config = .ok currentSlot →
        store.getPulledUpHeadState config head = .ok balanceSource →
        (getTotalActiveBalance balanceSource).mapError
            ForkChoiceError.accessor = .ok totalActiveBalance →
        store.getCurrentTargetScore config head = .ok ffgSupport →
        (computeStartSlotAtEpoch preset
            (computeEpochAtSlot preset currentSlot)).mapError
            ForkChoiceError.arith = .ok epochStart →
        (Uint64.subChecked currentSlot 1).mapError
            ForkChoiceError.arith = .ok lastSlot →
        store.computeCommitteeWeightBetweenSlots config head
            balanceSource epochStart lastSlot = .ok ffgWeight →
        (Uint64.subChecked totalActiveBalance ffgWeight).mapError
            ForkChoiceError.arith = .ok remaining →
        store.computeHonestFfgSupportForCurrentTarget config head
          = .error (.arith (.underflow 100 beta))) := by
  refine ⟨fun config h => h.symm ▸ rfl, rfl, ?_, ?_⟩
  · intro preset fork config store head currentSlot epochStart lastSlot
      balanceSource totalActiveBalance ffgSupport ffgWeight remaining
      hthreshold hslot hstate htotal hscore hepochStart hlast hweight
      hremaining
    simp only [Store.computeHonestFfgSupportForCurrentTarget, Bind.bind,
      Except.bind, hslot, hstate, htotal, hscore, hepochStart, hlast,
      hweight, hremaining, hthreshold]
    rfl
  · intro preset fork beta config store head currentSlot epochStart
      lastSlot balanceSource totalActiveBalance ffgSupport ffgWeight
      remaining hbeta hthreshold hslot hstate htotal hscore
      hepochStart hlast hweight hremaining
    have hsub : Uint64.subChecked 100 beta
        = .error (.underflow 100 beta) := by
      by_cases hle : beta ≤ 100
      · simp only [UInt64.le_iff_toNat_le,
          UInt64.lt_iff_toNat_lt] at hle hbeta
        omega
      · unfold Uint64.subChecked
        simp only [hle, ↓reduceIte]
    simp only [Store.computeHonestFfgSupportForCurrentTarget,
      Bind.bind, Except.bind, hslot, hstate, htotal, hscore,
      hepochStart, hlast, hweight, hremaining, hthreshold, hsub]
    rfl

end Contribution

#print axioms Contribution.result
