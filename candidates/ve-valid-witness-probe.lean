-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import Security.LeanVmCompleteness
import Spec.Prover.Columns

set_option autoImplicit false

namespace Contribution

open LeanVM LeanVM.Parameters LeanVM.Semantics

/-- The (c) statement, elaborated root-zero over Spec/Security only. -/
def stmt : Prop :=
  ∀ c : LeanVM.CompletenessChoice, c.Valid →
    (LeanVM.Prover.witness? c.program c.input c.execution).isSome = true

#check @LeanVM.Prover.witness?
#check @LeanVM.CompletenessChoice.Valid
#check stmt

/-- `K.lane_injective`, reproved narrowly from `Spec.Field` alone. -/
theorem lane_injective : Function.Injective K.lane := fun a b h => by
  cases a
  cases b
  cases h
  rfl

theorem g_ne_zero : g ≠ 0 := by decide

/-- One Pohlig-Hellman base check by kernel computation on `K` directly,
without the upstream `PowN`/`MulN` word machinery. -/
theorem phBase3_check :
    g ^ ((2 ^ 64 - 1) / 3) = K.ofBits 0x19c9369f278adc02 := by
  decide +kernel

end Contribution

#print axioms Contribution.lane_injective
#print axioms Contribution.phBase3_check
