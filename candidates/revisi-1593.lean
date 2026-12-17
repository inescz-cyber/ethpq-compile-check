import Mathlib.Tactic.NormNum

namespace Contribution

/-- Domain the public `GeneralizedXMSSSignatureScheme::key_gen` const
    block accepts for `LOG_LIFETIME` at leanEthereum/leanSig
    c08a3bae74b0 (src/signature/generalized_xmss.rs:708-727): even,
    at least 2 ("The smallest valid even LOG_LIFETIME is 2, giving
    L = 4 epochs, a top tree of depth 1, and 2 bottom trees of
    depth 1"), at most 32. -/
def keyGenDomain (l : Nat) : Prop :=
  l % 2 = 0 ∧ 2 ≤ l ∧ l ≤ 32

/-- Domain `HashSubTree::new_bottom_tree` accepts for its `depth`
    argument (src/symmetric/tweak_hash_tree.rs:449-452):
    `depth > 2 && depth.is_multiple_of(2)`. key_gen calls it
    unconditionally, via bottom_tree_from_prf_key, with
    depth = LOG_LIFETIME for the left and right bottom trees
    (generalized_xmss.rs:629-634, 790-805). -/
def bottomTreeDomain (l : Nat) : Prop :=
  2 < l ∧ l % 2 = 0

/-- Domain `HashSubTree::new_top_tree` accepts
    (tweak_hash_tree.rs:421-424): even depth only. -/
def topTreeDomain (l : Nat) : Prop :=
  l % 2 = 0

/-- Epochs in the lifetime, L = 2^LOG_LIFETIME
    (generalized_xmss.rs:654). -/
def lifetime (l : Nat) : Nat := 2 ^ l

/-- Leaves per bottom tree, 2^(LOG_LIFETIME/2)
    (generalized_xmss.rs:614); new_bottom_tree separately asserts
    leafs.len() = 1 << (depth/2) (tweak_hash_tree.rs:454-457),
    which the caller satisfies by construction at every l. -/
def leafsPerBottomTree (l : Nat) : Nat := 2 ^ (l / 2)

theorem result :
    -- Exact mismatch law: inside the domain key_gen's own const
    -- block declares valid, the bottom-tree constructor rejects
    -- exactly l = 2 and nothing else.
    (∀ l : Nat, keyGenDomain l → (¬ bottomTreeDomain l ↔ l = 2))
    -- The minimal valid input: l = 2 is accepted by key_gen and by
    -- new_top_tree, rejected only by new_bottom_tree, so key_gen
    -- panics ("Depth must be even and more than 2") on its first
    -- bottom tree instead of returning a key pair.
    ∧ keyGenDomain 2
    ∧ topTreeDomain 2
    ∧ ¬ bottomTreeDomain 2
    -- Shape at l = 2 exactly as the key_gen comment spells out:
    -- 4 epochs, 2 leaves per bottom tree, 2 bottom trees.
    ∧ lifetime 2 = 4
    ∧ leafsPerBottomTree 2 = 2
    ∧ lifetime 2 / leafsPerBottomTree 2 = 2
    -- Contrast: the next valid height works through both asserts.
    ∧ keyGenDomain 4
    ∧ bottomTreeDomain 4
    ∧ lifetime 4 = 16
    ∧ leafsPerBottomTree 4 = 4
    -- Classification (wave 36): inside the declared domain the
    -- bottom-tree constructor accepts exactly the heights from 4
    -- up, so raising the key_gen minimum to 4 is the exact fix
    -- boundary and no declared height above 2 is affected.
    ∧ (∀ l : Nat, keyGenDomain l → (bottomTreeDomain l ↔ 4 ≤ l))
    -- Shape at every declared height (wave 36): the top tree
    -- accepts it and the two bottom trees exactly tile the
    -- lifetime, leafsPerBottomTree squared equals lifetime, so
    -- the height-2 shape above is the smallest case of the
    -- general tiling, not a degenerate exception.
    ∧ (∀ l : Nat, keyGenDomain l →
        topTreeDomain l ∧
        leafsPerBottomTree l * leafsPerBottomTree l = lifetime l) := by
  refine ⟨?_, by unfold keyGenDomain; norm_num, rfl, by unfold bottomTreeDomain; norm_num, rfl, rfl, rfl,
    by unfold keyGenDomain; norm_num, by unfold bottomTreeDomain; norm_num, rfl, rfl, ?_, ?_⟩
  · intro l hl
    obtain ⟨heven, hge, _⟩ := hl
    constructor
    · intro h
      rcases Nat.eq_or_lt_of_le hge with h2 | h2
      · exact h2.symm
      · exact absurd ⟨h2, heven⟩ h
    · intro h
      subst h
      unfold bottomTreeDomain; norm_num
  · intro l hl
    obtain ⟨heven, hge, _⟩ := hl
    constructor
    · intro h
      obtain ⟨hgt, -⟩ := h
      omega
    · intro h
      exact ⟨by omega, heven⟩
  · intro l hl
    obtain ⟨heven, -, -⟩ := hl
    refine ⟨heven, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, l = 2 * k := ⟨l / 2, by omega⟩
    unfold leafsPerBottomTree lifetime
    rw [Nat.mul_div_cancel_left k (by norm_num : 0 < 2), ← pow_add]
    congr 1
    omega

end Contribution

#print axioms Contribution.result
