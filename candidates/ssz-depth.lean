import Mathlib.Tactic.NormNum

namespace Contribution

/-- Secret-key SSZ decode guards transcribed from
    `GeneralizedXMSSSecretKey::from_ssz_bytes` at
    leanEthereum/leanSig c08a3bae74b0
    (src/signature/generalized_xmss.rs:335-487), shipped aborting
    lifetime-2^32 instantiation (instantiations_aborting.rs:16,47-52):
    PRF key 32 bytes, parameter FieldArray<5> = 20 bytes,
    min_fixed = 88. Only size, fixed-part end, and monotone offsets
    are checked. Parameters: (totalLen, offTop, offLeft, offRight). -/
def skDecodeGuard (totalLen offTop offLeft offRight : Nat) : Prop :=
  32 + 20 + 24 + 12 ≤ totalLen ∧ offTop = 32 + 20 + 24 + 12 ∧
  offTop ≤ offLeft ∧ offLeft ≤ offRight ∧ offRight ≤ totalLen

/-- Subtree SSZ decode guards transcribed from
    `HashSubTree::from_ssz_bytes`
    (src/symmetric/tweak_hash_tree.rs:209-251) and
    `HashTreeLayer::from_ssz_bytes` (:49-82): slice at least 20
    bytes, offset = 20, layers decode as SSZ list; each layer at
    least 12 bytes with offset = 12 and nodes a list of 32-byte
    FieldArray<8> domains. Depth, lowest_layer, layer count and
    node count are never cross-validated.
    Parameters: (sliceLen, offset, layersCount, layerLen, nodesCount). -/
def subtreeDecodeGuard (sliceLen offset layersCount layerLen nodesCount : Nat) : Prop :=
  20 ≤ sliceLen ∧ offset = 20 ∧
  sliceLen = 20 + 4 * layersCount + layersCount * layerLen ∧
  12 ≤ layerLen ∧ layerLen = 12 + 32 * nodesCount

/-- Runtime precondition of `HashSubTree::path`
    (tweak_hash_tree.rs:513-545): the loop runs
    `for l in 0 .. depth - lowest_layer` indexing `layers[l]`,
    breaking early only when a layer has at most one node. So a
    first layer with at least two nodes needs
    `depth - lowest_layer ≤ layersCount`, otherwise layers[l]
    indexes out of bounds. `combined_path` (:557-590) only checks
    equal even depths and start-index alignment, and `sign`
    (generalized_xmss.rs:847-876) calls it after the activation
    and prepared-interval asserts.
    Parameters: (depth, lowestLayer, layersCount, firstNodes). -/
def pathPrecondition (depth lowestLayer layersCount firstNodes : Nat) : Prop :=
  firstNodes ≤ 1 ∨ depth - lowestLayer ≤ layersCount

/-- Contrast: `root()` (tweak_hash_tree.rs:499-503) only needs a
    non-empty last layer with a node, so this witness passes
    get_public_key; the defect is specific to sign/path, unlike
    the empty-layers witness. Parameters: (layersCount, lastNodes). -/
def rootPrecondition (layersCount lastNodes : Nat) : Prop :=
  1 ≤ layersCount ∧ 1 ≤ lastNodes

/-- Sign-entry guards the witness satisfies: epoch 0 in activation
    [0, 2^32) and prepared [0, 2 * 2^16), LOG_LIFETIME = 32, equal
    even subtree depths, start index 0 aligned to 2^16.
    Parameters: (epoch, depth). -/
def signGuard (epoch depth : Nat) : Prop :=
  epoch < 2^32 ∧ epoch < 2 * 2^16 ∧ depth = 32 ∧ depth % 2 = 0 ∧
  0 % 2^16 = 0

theorem result :
    -- Classification: the SSZ decode-guard domain does NOT imply
    -- the path() precondition; a guard-valid secret key can carry
    -- depth 32 with a single two-node layer.
    (∃ totalLen offTop offLeft offRight sliceLen offset layers layerLen nodes depth lowest : Nat,
      skDecodeGuard totalLen offTop offLeft offRight ∧
      subtreeDecodeGuard sliceLen offset layers layerLen nodes ∧
      depth = 32 ∧ lowest = 0 ∧ ¬ pathPrecondition depth lowest layers nodes)
    -- Concrete 388-byte witness: fixed part 88, three 100-byte
    -- subtrees (20 fixed + 4 list offset + 76 layer = 12 + 2*32)
    -- at offsets 88 / 188 / 288.
    ∧ skDecodeGuard 388 88 188 288
    ∧ subtreeDecodeGuard 100 20 1 76 2
    ∧ ¬ pathPrecondition 32 0 1 2
    ∧ 32 + 20 + 24 + 12 = 88
    ∧ 88 + 100 = 188 ∧ 188 + 100 = 288 ∧ 288 + 100 = 388
    ∧ 20 + 4 + 76 = 100 ∧ 12 + 2 * 32 = 76
    -- The loop reaches l = 1 with layersCount = 1: out of bounds.
    ∧ 1 < 32 - 0 ∧ ¬ (1 < 1)
    -- Root/get_public_key contrast: this witness is NOT the
    -- empty-layers defect; root() succeeds on it.
    ∧ rootPrecondition 1 2
    -- Sign guards pass for epoch 0, so sign reaches combined_path.
    ∧ signGuard 0 32
    -- Honest-key contrast: a key_gen bottom/top tree has
    -- depth - lowest_layer layers (17 for the top tree at
    -- LOG_LIFETIME 32, lowest 16) and satisfies the precondition.
    ∧ pathPrecondition 32 16 17 2
    ∧ pathPrecondition 32 0 33 2
    -- Wave 34 family: every depth >= 2 with one two-node layer
    -- fails path while passing root; depth 32 is not special, so
    -- an empty-layers-only fix cannot close the gap at any depth.
    ∧ (∀ depth : Nat, 2 ≤ depth →
        ¬ pathPrecondition depth 0 1 2 ∧ rootPrecondition 1 2) := by
  refine ⟨⟨388, 88, 188, 288, 100, 20, 1, 76, 2, 32, 0,
    by unfold skDecodeGuard; norm_num,
    by unfold subtreeDecodeGuard; norm_num, rfl, rfl,
    by unfold pathPrecondition; norm_num⟩,
    by unfold skDecodeGuard; norm_num,
    by unfold subtreeDecodeGuard; norm_num,
    by unfold pathPrecondition; norm_num, rfl,
    rfl, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num,
    by unfold rootPrecondition; norm_num,
    by refine ⟨?_, by norm_num, rfl, rfl, rfl⟩
       exact Nat.pow_pos (by norm_num),
    by unfold pathPrecondition; norm_num,
    by unfold pathPrecondition; norm_num,
    by intro depth hdepth
       refine ⟨by unfold pathPrecondition; omega,
         by unfold rootPrecondition; norm_num⟩⟩

end Contribution

#print axioms Contribution.result
