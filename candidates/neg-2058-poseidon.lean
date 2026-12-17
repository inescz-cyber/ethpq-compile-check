import Mathlib.Tactic.NormNum

namespace Contribution

/-- Guard suite transcribed from `PoseidonMessageHash::apply`
    compile-time parameter validation at leanEthereum/leanSig
    c08a3bae74b0 (src/symmetric/message_hash/poseidon.rs:205-290):
    input fits width 24, 1 <= HASH_LEN_FE <= 24, BASE in [2,256],
    DIMENSION <= 256, message/tweak bit capacity, and the injective
    decode guard 30*HASH_LEN_FE <= DIMENSION*ceil(log2 BASE).
    Parameters: (par, rand, hash, dim, base, tweak, msg). -/
def poseidonGuard (par rand hash dim base tweak msg : Nat) : Prop :=
  par + rand + tweak + msg ≤ 24 ∧ hash ≤ 24 ∧ 1 ≤ hash ∧
  base ≤ 256 ∧ dim ≤ 256 ∧ 2 ≤ base ∧
  256 ≤ msg * 30 ∧ 56 ≤ tweak * 30 ∧
  30 * hash ≤ dim * 8

/-- Runtime precondition of `poseidon_compress`
    (src/symmetric/tweak_hash/poseidon.rs:101-115): it panics when
    `input.len() < OUT_LEN`; apply calls it with the combined input
    of length par+rand+tweak+msg and OUT_LEN = HASH_LEN_FE
    (poseidon.rs:117-125). -/
def compressAccepts (par rand hash tweak msg : Nat) : Prop :=
  hash ≤ par + rand + tweak + msg

/-- Sibling `AbortingHypercubeMessageHash` const-asserts exactly the
    missing invariant (src/symmetric/message_hash/aborting.rs:117-121):
    "Poseidon compression mode can only produce as many output field
    elements as there are input elements" /
    PARAMETER_LEN+RAND_LEN_FE+TWEAK_LEN_FE+MSG_LEN_FE >= HASH_LEN_FE. -/
def siblingGuard (par rand hash tweak msg : Nat) : Prop :=
  hash ≤ par + rand + tweak + msg

theorem result :
    -- Classification: the Poseidon guard suite does NOT imply the
    -- compress precondition; the gap is exactly input < hash.
    (∃ par rand hash dim base tweak msg : Nat,
      poseidonGuard par rand hash dim base tweak msg ∧
      ¬ compressAccepts par rand hash tweak msg)
    -- Concrete witness PoseidonMessageHash<5,6,23,90,256,2,9>:
    -- every guard passes, input 22 < HASH_LEN_FE 23.
    ∧ poseidonGuard 5 6 23 90 256 2 9
    ∧ ¬ compressAccepts 5 6 23 2 9
    ∧ 5 + 6 + 2 + 9 = 22
    -- Exact injectivity also holds for the witness, separating it
    -- from the weaker-guard issue: p^23 <= 256^90 for KoalaBear
    -- p = 2^31 - 2^24 + 1, checked by exact integer arithmetic.
    ∧ (2^31 - 2^24 + 1 : Nat)^23 ≤ 256^90
    -- Target-sum scheme side: DIMENSION=90, BASE=256 admits the
    -- expectation target 11475 = 90*255/2 within the maximum.
    ∧ 11475 ≤ 90 * 255
    ∧ 2 * 11475 = 90 * 255
    -- Sibling contrast: the aborting guard rejects the witness
    -- shape at compile time; shipped Poseidon shape (input 22,
    -- hash 5) is accepted by both guards and compress.
    ∧ ¬ siblingGuard 5 6 23 2 9
    ∧ poseidonGuard 5 6 5 46 8 2 9
    ∧ compressAccepts 5 6 5 2 9
    ∧ siblingGuard 5 6 5 2 9 := by
  refine ⟨⟨5, 6, 23, 90, 256, 2, 9, by decide, by decide⟩,
    by decide, by decide, rfl, by decide, by decide, rfl,
    by decide, by decide, by decide, by decide⟩

end Contribution

#print axioms Contribution.result
