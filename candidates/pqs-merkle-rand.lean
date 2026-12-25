import VCVio.CryptoFoundations.MerkleTree.Addressed.Extractability
import Mathlib.Tactic

namespace Contribution

open OracleComp OracleSpec

/-- The exact ROM error numerator is monotone in the total query budget:
every fresh-commit count feasible at budget `a` is feasible at budget
`b ≥ a`, and its energy term `min (2·leafCount-1) (2m+1) · (qb-m+depth)`
only grows. -/
private theorem numerator_mono (s : BinaryTree.Skeleton) {a b : ℕ}
    (hab : a ≤ b) :
    MerkleTreeExtractability.extractabilityROMErrorNumerator s a ≤
      MerkleTreeExtractability.extractabilityROMErrorNumerator s b := by
  unfold MerkleTreeExtractability.extractabilityROMErrorNumerator
  apply Finset.sup_le
  intro m hm
  rw [Finset.mem_range] at hm
  refine le_trans ?_ (Finset.le_sup (Finset.mem_range.mpr (by omega : m < b + 1)))
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (by omega : a - m + s.depth ≤ b - m + s.depth)) _

/-- Averaging a per-coin bound `p ω ≤ n ω / Yc` over uniform private coins
gives the coin-dependent numerator average, with no loss of the `|Ω|`
factor. -/
private theorem avg_le_of_per_coin {Ω : Type} [Fintype Ω]
    {p : Ω → ENNReal} {n : Ω → ℕ} {Yc : ℕ}
    (h : ∀ ω, p ω ≤ (n ω : ENNReal) * (Yc : ENNReal)⁻¹) :
    (∑ ω, p ω) / (Fintype.card Ω : ENNReal) ≤
      ((∑ ω, n ω : ℕ) : ENNReal) /
        ((Fintype.card Ω : ENNReal) * (Yc : ENNReal)) := by
  calc (∑ ω, p ω) / (Fintype.card Ω : ENNReal)
      ≤ (∑ ω, (n ω : ENNReal) * (Yc : ENNReal)⁻¹) /
          (Fintype.card Ω : ENNReal) := by
        gcongr with ω
        exact h ω
    _ = ((∑ ω, n ω : ℕ) : ENNReal) /
          ((Fintype.card Ω : ENNReal) * (Yc : ENNReal)) := by
        rw [← Finset.sum_mul]
        push_cast
        rw [show ((∑ i, (n i : ENNReal)) * (Yc : ENNReal)⁻¹) /
              (Fintype.card Ω : ENNReal) =
            ((∑ i, (n i : ENNReal)) / (Yc : ENNReal)) /
              (Fintype.card Ω : ENNReal) by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]]
        rw [div_div, mul_comm (Yc : ENNReal)]

/-- The coin-dependent average numerator is at most the uniform-budget
numerator at any common budget cap `Q`, by monotonicity. -/
private theorem avg_rhs_le_uniform {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {n : Ω → ℕ} {Q Yc : ℕ} (h : ∀ ω, n ω ≤ Q) :
    ((∑ ω, n ω : ℕ) : ENNReal) /
        ((Fintype.card Ω : ENNReal) * (Yc : ENNReal)) ≤
      (Q : ENNReal) / (Yc : ENNReal) := by
  have hsum : (∑ ω, n ω) ≤ Fintype.card Ω * Q := by
    calc (∑ ω, n ω) ≤ ∑ _ω : Ω, Q :=
          Finset.sum_le_sum fun ω _ => h ω
      _ = Fintype.card Ω * Q := by simp
  calc ((∑ ω, n ω : ℕ) : ENNReal) /
          ((Fintype.card Ω : ENNReal) * (Yc : ENNReal))
      ≤ ((Fintype.card Ω * Q : ℕ) : ENNReal) /
          ((Fintype.card Ω : ENNReal) * (Yc : ENNReal)) := by
        gcongr
    _ = (Q : ENNReal) / (Yc : ENNReal) := by
        push_cast
        exact ENNReal.mul_div_mul_left _ _
          (by exact_mod_cast (Fintype.card_pos (α := Ω)).ne')
          (by simp)

/-- Randomized-adversary Merkle extractability with a coin-dependent query
budget, closing the randomized-adversary limitation stated in the pinned
`MerkleTree/Extractability.lean`: the upstream theorem supports only
deterministic `OracleComp` adversaries, and randomized adversaries are
separate work.

Private coins `ω` are drawn uniformly from a nonempty finite `Ω` before the
experiment; for each coin the adversary `𝒜 ω` is a two-phase adversary with
its own total query bound `qb ω`, and each coin runs the shared-cache
experiment from an empty cache. The randomized failure probability is the
uniform average of the per-coin failure probabilities. It is bounded by the
average of the exact stopping-time numerators at the coin-dependent
budgets, not by the numerator at the maximum budget. The numerator is
monotone in the budget, so the coin-dependent bound relaxes to the
uniform-budget bound at any common cap, and the relaxation is strict on an
explicit witness: on the one-leaf skeleton the numerators at budgets `0`
and `10` are `0` and `45`, so the two-coin average numerator `45/2` is
strictly below the uniform numerator `45`. The deterministic upstream bound
is recovered exactly at `Ω = Unit`. The configured clause instantiates the
complete addressed-node query model (`addressKey` need not be injective) on
a FORS-shaped skeleton with `1024` leaves, depth `10`, and `128`-bit node
values, where the average is also bounded by the evaluated coarse numerator
`max (2047·qb) (qb.choose 2) + 20470` per coin. -/
theorem result :
    (∀ (Query Address Y : Type) [DecidableEq Query] [DecidableEq Address]
        [DecidableEq Y] [Fintype Y] [UniformAnswerMeasure (Query →ₒ Y)]
        (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
        {s : BinaryTree.Skeleton}
        (addressKey : BinaryTree.SkeletonInternalIndex s → Address)
        (Ω : Type) [Fintype Ω] [Nonempty Ω]
        (𝒜 : Ω → MerkleTreeExtractability.Adversary Query Y s) (qb : Ω → ℕ)
        (_h : ∀ ω, (𝒜 ω).IsTwoPhaseTotalQueryBound (qb ω)),
      (∑ ω, Pr{let z ← MerkleTreeExtractability.extractabilityExperiment model addressKey (𝒜 ω)}[MerkleTreeExtractability.OpeningExtractionFailure z]) /
          (Fintype.card Ω : ENNReal) ≤
        ((∑ ω, MerkleTreeExtractability.extractabilityROMErrorNumerator
            s (qb ω) : ℕ) : ENNReal) /
          ((Fintype.card Ω : ENNReal) * (Fintype.card Y : ENNReal)) ∧
      (∀ Q : ℕ, (∀ ω, qb ω ≤ Q) →
        ((∑ ω, MerkleTreeExtractability.extractabilityROMErrorNumerator
            s (qb ω) : ℕ) : ENNReal) /
            ((Fintype.card Ω : ENNReal) * (Fintype.card Y : ENNReal)) ≤
          (MerkleTreeExtractability.extractabilityROMErrorNumerator s Q :
            ENNReal) / (Fintype.card Y : ENNReal)) ∧
      (∀ (𝒜₀ : MerkleTreeExtractability.Adversary Query Y s) (qb₀ : ℕ),
        𝒜₀.IsTwoPhaseTotalQueryBound qb₀ →
        (∑ _ω : Unit, Pr{let z ← MerkleTreeExtractability.extractabilityExperiment model addressKey 𝒜₀}[MerkleTreeExtractability.OpeningExtractionFailure z]) /
            (Fintype.card Unit : ENNReal) =
          Pr{let z ← MerkleTreeExtractability.extractabilityExperiment model addressKey 𝒜₀}[MerkleTreeExtractability.OpeningExtractionFailure z] ∧
        Pr{let z ← MerkleTreeExtractability.extractabilityExperiment model addressKey 𝒜₀}[MerkleTreeExtractability.OpeningExtractionFailure z] ≤
          (MerkleTreeExtractability.extractabilityROMErrorNumerator s qb₀ :
            ENNReal) / (Fintype.card Y : ENNReal))) ∧
    (∀ (s : BinaryTree.Skeleton) (a b : ℕ), a ≤ b →
      MerkleTreeExtractability.extractabilityROMErrorNumerator s a ≤
        MerkleTreeExtractability.extractabilityROMErrorNumerator s b) ∧
    (∀ (Address Y : Type) [DecidableEq Address] [DecidableEq Y] [Fintype Y]
        [UniformAnswerMeasure (AddressedMerkleTree.nodeSpec Address Y)]
        {s : BinaryTree.Skeleton}
        (addressKey : BinaryTree.SkeletonInternalIndex s → Address)
        (_hsL : s.leafCount = 1024) (_hsd : s.depth = 10)
        (_hY : Fintype.card Y = 2 ^ 128)
        (Ω : Type) [Fintype Ω] [Nonempty Ω]
        (𝒜 : Ω → MerkleTreeExtractability.Adversary
          (AddressedMerkleTree.NodeQuery Address Y) Y s) (qb : Ω → ℕ)
        (_h : ∀ ω, (𝒜 ω).IsTwoPhaseTotalQueryBound (qb ω)),
      (∑ ω, Pr{let z ← AddressedMerkleTree.Extractability.experiment addressKey (𝒜 ω)}[MerkleTreeExtractability.OpeningExtractionFailure z]) /
          (Fintype.card Ω : ENNReal) ≤
        min
          (((∑ ω, MerkleTreeExtractability.extractabilityROMErrorNumerator
              s (qb ω) : ℕ) : ENNReal) /
            ((Fintype.card Ω : ENNReal) * ((2 ^ 128 : ℕ) : ENNReal)))
          (((∑ ω, max (2047 * qb ω) ((qb ω).choose 2) + 20470 : ℕ) :
              ENNReal) /
            ((Fintype.card Ω : ENNReal) * ((2 ^ 128 : ℕ) : ENNReal)))) ∧
    MerkleTreeExtractability.extractabilityROMErrorNumerator
        BinaryTree.Skeleton.leaf 0 = 0 ∧
    MerkleTreeExtractability.extractabilityROMErrorNumerator
        BinaryTree.Skeleton.leaf 10 = 45 ∧
    MerkleTreeExtractability.extractabilityROMErrorNumerator
          BinaryTree.Skeleton.leaf 0 +
        MerkleTreeExtractability.extractabilityROMErrorNumerator
          BinaryTree.Skeleton.leaf 10 <
      2 * MerkleTreeExtractability.extractabilityROMErrorNumerator
        BinaryTree.Skeleton.leaf 10 := by
  refine ⟨?_, fun s a b hab => numerator_mono s hab, ?_, by decide, by decide,
    by decide⟩
  · intro Query Address Y _ _ _ _ _ model s addressKey Ω _ _ 𝒜 qb h
    refine ⟨?_, ?_, ?_⟩
    · exact avg_le_of_per_coin fun ω =>
        MerkleTreeExtractability.extractability_rom_bound
          model addressKey (𝒜 ω) (qb ω) (h ω)
    · intro Q hQ
      exact avg_rhs_le_uniform fun ω => numerator_mono s (hQ ω)
    · intro 𝒜₀ qb₀ h₀
      constructor
      · simp
      · have hbound := MerkleTreeExtractability.extractability_rom_bound
          model addressKey 𝒜₀ qb₀ h₀
        exact hbound.trans_eq (by rw [ENNReal.div_eq_inv_mul, mul_comm])
  · intro Address Y _ _ _ _ s addressKey hsL hsd hY Ω _ _ 𝒜 qb h
    apply le_min
    · refine avg_le_of_per_coin (Ω := Ω) (Yc := 2 ^ 128)
        (p := fun ω => Pr{let z ← AddressedMerkleTree.Extractability.experiment addressKey (𝒜 ω)}[MerkleTreeExtractability.OpeningExtractionFailure z])
        (n := fun ω => MerkleTreeExtractability.extractabilityROMErrorNumerator s (qb ω))
        fun ω => ?_
      have hbound := AddressedMerkleTree.Extractability.rom_bound
        addressKey (𝒜 ω) (qb ω) (h ω)
      rwa [hY] at hbound
    · refine avg_le_of_per_coin (Ω := Ω) (Yc := 2 ^ 128)
        (p := fun ω => Pr{let z ← AddressedMerkleTree.Extractability.experiment addressKey (𝒜 ω)}[MerkleTreeExtractability.OpeningExtractionFailure z])
        (n := fun ω => MerkleTreeExtractability.extractabilityROMErrorNumerator s (qb ω))
        fun ω => ?_
      have hbound := AddressedMerkleTree.Extractability.rom_bound_coarse
        addressKey (𝒜 ω) (qb ω) (h ω)
      rw [hsL, hsd, hY] at hbound
      norm_num at hbound ⊢
      exact hbound

end Contribution

#print axioms Contribution.result
