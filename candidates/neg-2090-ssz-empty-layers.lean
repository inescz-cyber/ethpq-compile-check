import Mathlib.Tactic.NormNum

namespace Contribution

/-- Secret-key SSZ decode guards transcribed from
    `GeneralizedXMSSSecretKey::from_ssz_bytes` at
    leanEthereum/leanSig c08a3bae74b0
    (src/signature/generalized_xmss.rs:335-487), for the shipped
    aborting lifetime-2^32 instantiation
    (instantiations_aborting.rs:16,47-52): PRF key 32 bytes,
    parameter FieldArray<5> = 20 bytes, so
    min_fixed = 32 + 20 + 24 + 12 = 88. The decoder checks only
    total length >= min_fixed, fixed part ends at offset_top_tree
    (pos = 88), and offsets monotone within bounds
    (offset_top <= offset_left <= offset_right <= len).
    No check on activation/num_active, tree depth, or layers.
    Parameters: (totalLen, offTop, offLeft, offRight). -/
def skDecodeGuard (totalLen offTop offLeft offRight : Nat) : Prop :=
  32 + 20 + 24 + 12 ≤ totalLen ∧ offTop = 32 + 20 + 24 + 12 ∧
  offTop ≤ offLeft ∧ offLeft ≤ offRight ∧ offRight ≤ totalLen

/-- Subtree SSZ decode guards transcribed from
    `HashSubTree::from_ssz_bytes`
    (src/symmetric/tweak_hash_tree.rs:209-251): slice length at
    least the 20-byte fixed part (depth u64, lowest_layer u64,
    offset u32) and offset = 20; the remaining bytes decode as
    `Vec<HashTreeLayer>`, so a 20-byte slice yields layers = [].
    Depth and lowest_layer values are never validated.
    Parameters: (sliceLen, offset). -/
def subtreeDecodeGuard (sliceLen offset : Nat) : Prop :=
  20 ≤ sliceLen ∧ offset = 20

/-- Empty-list SSZ encoding: zero bytes remain after the fixed
    part, so `Vec<HashTreeLayer>` decodes to layers = []. -/
def emptyLayersEncoding (sliceLen layersCount : Nat) : Prop :=
  sliceLen = 20 ∧ layersCount = 0

/-- Runtime precondition of `HashSubTree::root`
    (src/symmetric/tweak_hash_tree.rs:499-503): "The tree must
    have at least one layer"; it does
    `layers.last().expect("Hash-Tree must have at least one
    layer").nodes[0]`, panicking on empty layers.
    `get_public_key` (generalized_xmss.rs:1006-1011) calls
    `sk.top_tree.root()` unconditionally. -/
def rootPrecondition (layersCount : Nat) : Prop :=
  1 ≤ layersCount

/-- Contrast: signature verification guards that DO reject
    malformed input with `false` instead of panicking:
    verify (generalized_xmss.rs:937-965) returns false when
    epoch >= LIFETIME = 2^32 or hashes.len() != DIMENSION (46
    for the aborting lifetime-32 instantiation), and
    hash_tree_verify (tweak_hash_tree.rs:597-629) returns false
    when co-path depth > 32 or position >= 2^depth.
    Parameters: (epoch, hashesLen, dimension, depth). -/
def verifyGuard (epoch hashesLen dimension depth : Nat) : Prop :=
  epoch < 2^32 ∧ hashesLen = dimension ∧ depth ≤ 32 ∧
  epoch < 2^depth

theorem result :
    -- Classification: the SSZ decode-guard domain does NOT imply
    -- the root() invariant; a guard-valid secret key can carry
    -- empty layers in every subtree.
    (∃ totalLen offTop offLeft offRight sliceLen offset layers : Nat,
      skDecodeGuard totalLen offTop offLeft offRight ∧
      subtreeDecodeGuard sliceLen offset ∧
      emptyLayersEncoding sliceLen layers ∧
      ¬ rootPrecondition layers)
    -- Concrete 148-byte witness: fixed part 88 bytes
    -- (32 PRF + 20 parameter + 16 epochs + 4 offset + 8 index
    -- + 8 offsets), three 20-byte empty-layer subtrees at
    -- offsets 88 / 108 / 128, total 148. Every decode guard
    -- passes; layers = 0 violates the root precondition.
    ∧ skDecodeGuard 148 88 108 128
    ∧ subtreeDecodeGuard 20 20
    ∧ emptyLayersEncoding 20 0
    ∧ ¬ rootPrecondition 0
    ∧ 32 + 20 + 24 + 12 = 88
    ∧ 88 + 20 = 108 ∧ 108 + 20 = 128 ∧ 128 + 20 = 148
    ∧ 148 - 88 = 60 ∧ 60 = 3 * 20
    -- Witness field values are in-range for the shipped
    -- lifetime-32 scheme: activation 0, num_active 2^32,
    -- depth 0 / lowest_layer 0 unchecked by the decoder.
    ∧ (0 : Nat) < 2^32 ∧ (2^32 : Nat) = 4294967296
    -- Honest-key contrast: a key_gen top tree has at least one
    -- layer (root layer), so root() is safe there; the defect
    -- is purely that decode admits what key_gen never produces.
    ∧ rootPrecondition 1 ∧ rootPrecondition 17
    -- Verify-side contrast: the analogous malformed-input
    -- guards on the signature path reject with false
    -- (epoch out of range, wrong hashes length, depth > 32),
    -- while the well-formed shape passes.
    ∧ verifyGuard 0 46 46 32
    ∧ ¬ verifyGuard (2^32) 46 46 32
    ∧ ¬ verifyGuard 0 45 46 32
    ∧ ¬ verifyGuard 0 46 46 33 := by
  refine ⟨⟨148, 88, 108, 128, 20, 20, 0, by decide, by decide,
    by decide, by decide⟩, by decide, by decide, by decide,
    by decide, rfl, rfl, rfl,
    rfl, rfl, rfl, by decide, rfl, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end Contribution

#print axioms Contribution.result
