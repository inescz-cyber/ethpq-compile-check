import EthLib.Consensus.Transition.Withdrawals

namespace Contribution

open EthLib.Consensus
open EthLib.Base

/-- Zero withdrawals-per-payload defect in the pinned expected-withdrawals
    computation (`EthLib.Consensus.getExpectedWithdrawals` and
    `getPendingPartialWithdrawals`, EthLib@7e6e4b91,
    `EthLib/Consensus/Transition/Withdrawals.lean`).

    From Electra, `getExpectedWithdrawals` reads the queued partial
    withdrawals through `getPendingPartialWithdrawals`, which first
    computes the room left in the payload as
    `subChecked preset.MAX_WITHDRAWALS_PER_PAYLOAD 1` and fails with
    an underflow error when the preset field is 0, before reading a
    single queued withdrawal. `Preset` constrains the field in no
    way: a plain `UInt64`, 16 on mainnet. The same checked
    subtraction guards the Gloas builder-withdrawal readings.

    The normative Electra definition of the expected withdrawals
    instead stops the partial-withdrawal reading when the count
    reaches `MAX_WITHDRAWALS_PER_PAYLOAD - 1` and stops the sweep
    when it reaches `MAX_WITHDRAWALS_PER_PAYLOAD`; at the value 0
    neither stop condition fires on the first withdrawal, so the
    computation succeeds and returns the withdrawable balance of
    the sweep. The pinned computation fails outright on the same
    minimal input: an empty partial-withdrawal queue and one fully
    withdrawable validator.

    The clauses pin the exact room expression of
    `getPendingPartialWithdrawals` down on the mainnet preset with
    only the field zeroed, against the unmodified mainnet contrast:

    1. `MAX_WITHDRAWALS_PER_PAYLOAD` zeroed: the room computation
       is the underflow error, so the expected withdrawals fail.
    2. Contrast: unmodified mainnet room is 15.
    3. Function level (wave 35): for every preset with the field
       exactly 0, fork, state, Electra proof, withdrawal index and
       prior withdrawals, the pinned `getPendingPartialWithdrawals`
       itself returns the accessor arithmetic underflow error. The
       failure is the function's own result, unconditional on the
       state and queue, not only of its room expression. -/
theorem result :
    (∀ preset : Preset, preset.MAX_WITHDRAWALS_PER_PAYLOAD = 0 →
        Uint64.subChecked preset.MAX_WITHDRAWALS_PER_PAYLOAD 1
          = .error (.underflow 0 1))
    ∧ Uint64.subChecked Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD 1 = .ok 15
    ∧ ∀ {preset : Preset} {fork : EthLib.Base.Fork}
        (state : BeaconState preset fork) (electra : .pectra ≤ fork)
        (withdrawalIndex : WithdrawalIndex) (prior : Array Withdrawal),
        preset.MAX_WITHDRAWALS_PER_PAYLOAD = 0 →
        getPendingPartialWithdrawals state electra withdrawalIndex prior
          = .error (.accessor (.arith (.underflow 0 1))) := by
  refine ⟨fun preset h => h.symm ▸ rfl, rfl, ?_⟩
  intro preset fork state electra withdrawalIndex prior hzero
  simp only [getPendingPartialWithdrawals, Bind.bind, Except.bind,
    liftAccessor, liftArith, Except.mapError, hzero]
  rfl

end Contribution

#print axioms Contribution.result
