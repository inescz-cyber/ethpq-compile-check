import Mathlib.Tactic.NormNum

namespace Contribution

/-- PoseidonTweakHash compile-time guards transcribed from
    `PoseidonTweakHash::apply` at leanEthereum/leanSig c08a3bae74b0
    (src/symmetric/tweak_hash/poseidon.rs:318-374). Parameters:
    (parameterLen, hashLen, tweakLen, capacity). Note the asymmetry:
    HASH_LEN and PARAMETER_LEN get explicit non-empty (>= 1)
    asserts, CAPACITY gets only the upper bound CAPACITY < 24.
    bits_per_fe = ilog2(2^31 - 2^24 + 1) = 30. -/
def tweakHashGuard (parameterLen hashLen tweakLen capacity : Nat) : Prop :=
  1 ≤ hashLen ∧ 1 ≤ parameterLen ∧ capacity < 24 ∧
  parameterLen + tweakLen + hashLen ≤ 16 ∧
  parameterLen + tweakLen + 2 * hashLen ≤ 24 ∧
  30 * 24 ≥ 128 ∧ 30 * tweakLen ≥ 56

/-- Sponge guard in `poseidon_replacement_sponge`
    (poseidon.rs:197-215): only capacity_value.len() < WIDTH.
    The doc comment above it says domain separation is achieved
    by injecting a capacity_value into the state, and the leaf
    branch (poseidon.rs:424-441) derives that value from the
    lengths [PARAMETER_LEN, TWEAK_LEN, NUM_CHUNKS, HASH_LEN] via
    poseidon_safe_domain_separator::<CAPACITY> (:146-162), whose
    output length is exactly CAPACITY. -/
def spongeGuard (capacity : Nat) : Prop := capacity < 24

/-- Length of the domain-separator capacity value as a function
    of the lengths tuple: it is CAPACITY, independent of every
    entry of the tuple. NUM_CHUNKS enters `apply`'s sponge
    branch only through this value. -/
def capacityValueLen (capacity _numChunks : Nat) : Nat := capacity

theorem result :
    -- Classification: the guard domain admits CAPACITY = 0 with
    -- otherwise shipped aborting parameters (PARAMETER_LEN 5,
    -- HASH_LEN 8, TWEAK_LEN 2, NUM_CHUNKS = DIMENSION 46;
    -- instantiations_aborting.rs:16-52 with CAPACITY 9 -> 0).
    tweakHashGuard 5 8 2 0
    ∧ spongeGuard 0
    -- At CAPACITY = 0 the domain separator is empty for every
    -- NUM_CHUNKS, so apply's sponge branch cannot bind the
    -- lengths tuple: 46, 47 and 256 are indistinguishable.
    ∧ capacityValueLen 0 46 = 0
    ∧ capacityValueLen 0 47 = 0
    ∧ capacityValueLen 0 256 = 0
    ∧ capacityValueLen 0 46 = capacityValueLen 0 47
    -- Rate becomes the full width 24; the shipped leaf input
    -- 5 + 2 + 46 * 8 = 375 field elements leaves remainder 15.
    ∧ 24 - 0 = 24
    ∧ 5 + 2 + 46 * 8 = 375
    ∧ 375 = 15 * 24 + 15
    -- Shipped contrast CAPACITY = 9: guard passes too, rate 15,
    -- leaf input is exactly 25 full blocks, and the capacity
    -- value has 9 cells binding the lengths tuple.
    ∧ tweakHashGuard 5 8 2 9
    ∧ 24 - 9 = 15
    ∧ 375 = 25 * 15
    ∧ capacityValueLen 9 46 = 9
    -- Wave 34 exact classification: for the shipped tuple the guard
    -- is exactly the upper bound, no lower bound at all; and the
    -- separator is empty for every NUM_CHUNKS, not just 46/47/256.
    ∧ (∀ c : Nat, tweakHashGuard 5 8 2 c ↔ c < 24)
    ∧ (∀ n : Nat, capacityValueLen 0 n = 0) := by
  refine ⟨by unfold tweakHashGuard; norm_num, by unfold spongeGuard; norm_num, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, by unfold tweakHashGuard; norm_num, rfl, rfl, rfl,
    by intro c; unfold tweakHashGuard; omega, fun _ => rfl⟩

end Contribution

#print axioms Contribution.result
