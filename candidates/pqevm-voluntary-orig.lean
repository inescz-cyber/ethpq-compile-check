import EthLib.Consensus.Gossip.Operations

namespace Contribution

open EthLib.Consensus
open EthLib.Networking.Gossip

/-- Pending-withdrawal demotion in voluntary-exit gossip validation
    (`validateVoluntaryExit`, EthLib@7e6e4b91,
    `EthLib/Consensus/Gossip/Operations.lean`).

    The gossip rule for a voluntary exit ignores a duplicate and a
    future epoch, and rejects every exit that fails a condition of
    `process_voluntary_exit`. From Electra one of those conditions is
    that the validator has no pending partial withdrawal queued:
    `get_pending_balance_to_withdraw(state, index) == 0` is an
    assertion of the operation, so an exit that breaks it is rejected
    and its sender penalized.

    `validateVoluntaryExit` instead returns the ignore outcome
    "validator has pending partial withdrawals" at that check, after
    the seen, clock, already-initiated, active and eligibility checks
    have all passed and before the signature is read. The module
    header states the rule this breaks: an operation that a block
    could not include is rejected, and only a duplicate or an
    operation the clock does not yet allow is ignored. The same
    ignore is still present on upstream master at filing time.

    The theorem is the exact ignore law over the pinned definition,
    quantified over every preset, fork, config, signature checks,
    seen set, store and signed exit: once the earlier checks pass in
    the stated way and the pending balance is nonzero, the result is
    that ignore, whatever the signature would say. Wave 34 contrast: with the same
    passing hypotheses, pending balance zero and a valid signature,
    the same function accepts, isolating the pending check as the
    sole cause of the ignore. -/
theorem result :
    (∀ {preset : Preset} {fork : EthLib.Base.Fork} (config : Config)
      (checks : SignatureChecks) (seen : Seen)
      (store : Store preset fork) (signed : SignedVoluntaryExit)
      (currentTimeMs : UInt64) (state : BeaconState preset fork)
      (validator : Validator) (eligible : Epoch) (pending : Gwei),
      seen.voluntaryExitIndices.contains signed.message.validatorIndex = false →
      store.isFutureEpoch config signed.message.epoch currentTimeMs = .ok false →
      store.headState config = .ok state →
      state.validators.data[signed.message.validatorIndex.toNat]? = some validator →
      (validator.exitEpoch == FAR_FUTURE_EPOCH) = true →
      isActiveValidator validator (getCurrentEpoch state) = true →
      EthLib.Base.Uint64.addChecked validator.activationEpoch
          config.SHARD_COMMITTEE_PERIOD = .ok eligible →
      (eligible ≤ getCurrentEpoch state) = true →
      pendingBalanceToWithdraw state signed.message.validatorIndex = .ok pending →
      (pending == 0) = false →
      validateVoluntaryExit config checks seen store signed currentTimeMs =
        .ok (.ignore "validator has pending partial withdrawals"))
    ∧ (∀ {preset : Preset} {fork : EthLib.Base.Fork} (config : Config)
      (checks : SignatureChecks) (seen : Seen)
      (store : Store preset fork) (signed : SignedVoluntaryExit)
      (currentTimeMs : UInt64) (state : BeaconState preset fork)
      (validator : Validator) (eligible : Epoch) (pending : Gwei),
      seen.voluntaryExitIndices.contains signed.message.validatorIndex = false →
      store.isFutureEpoch config signed.message.epoch currentTimeMs = .ok false →
      store.headState config = .ok state →
      state.validators.data[signed.message.validatorIndex.toNat]? = some validator →
      (validator.exitEpoch == FAR_FUTURE_EPOCH) = true →
      isActiveValidator validator (getCurrentEpoch state) = true →
      EthLib.Base.Uint64.addChecked validator.activationEpoch
          config.SHARD_COMMITTEE_PERIOD = .ok eligible →
      (eligible ≤ getCurrentEpoch state) = true →
      pendingBalanceToWithdraw state signed.message.validatorIndex = .ok pending →
      (pending == 0) = true →
      isValidVoluntaryExitSignature config checks state validator.pubkey signed
        = .ok true →
      validateVoluntaryExit config checks seen store signed currentTimeMs =
        .ok .accept) := by
  refine ⟨?_, ?_⟩
  ·
    intro preset fork config checks seen store signed currentTimeMs state
        validator eligible pending hseen hfuture hstate hvalidator hexit
        hactive hadded heligible hpending hnonzero
    have hle : decide (eligible ≤ getCurrentEpoch state) = true := by
        simp only [decide_eq_true_eq]
        exact heligible ▸ rfl
    simp only [validateVoluntaryExit, ignoreUnless, rejectUnless,
        ValidationResult.andThenM, Bind.bind, Except.bind, Except.mapError,
        hseen, hfuture, hstate, hvalidator, hexit, hactive, hadded,
        hle, hpending, hnonzero, Bool.not_false, ite_true, ite_false, reduceCtorEq]
    rfl
  ·
    intro preset fork config checks seen store signed currentTimeMs state
        validator eligible pending hseen hfuture hstate hvalidator hexit
        hactive hadded heligible hpending hzero hsig
    have hle : decide (eligible ≤ getCurrentEpoch state) = true := by
        simp only [decide_eq_true_eq]
        exact heligible ▸ rfl
    simp only [validateVoluntaryExit, ignoreUnless, rejectUnless,
        ValidationResult.andThenM, Bind.bind, Except.bind, Except.mapError,
        hseen, hfuture, hstate, hvalidator, hexit, hactive, hadded,
        hle, hpending, hzero, hsig, Bool.not_false, ite_true]
    rfl

end Contribution

#print axioms Contribution.result
