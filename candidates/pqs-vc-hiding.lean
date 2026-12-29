import VCVio.CryptoFoundations.VectorCommitment.Hiding

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Contribution

open OracleComp OracleSpec VectorCommitment MeasureTheory
open scoped ENNReal

/-- Query the single oracle input. -/
private def ask (ℓ : ℕ) : OracleComp (unifSpec + (Unit →ₒ Fin (ℓ + 1))) (Fin (ℓ + 1)) :=
  liftM ((unifSpec + (Unit →ₒ Fin (ℓ + 1))).query (Sum.inr ()))

/-- A set of `q` positions avoiding position `0`, for `q < ℓ`. -/
private def QOf (ℓ q : ℕ) (hq : q < ℓ) : Finset (Fin ℓ) :=
  Finset.univ.image (fun i : Fin q => ⟨i.val + 1, by have hi := i.isLt; omega⟩)

private lemma card_QOf (ℓ q : ℕ) (hq : q < ℓ) : (QOf ℓ q hq).card = q := by
  rw [QOf, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    simp only [Fin.mk.injEq] at hij
    exact Fin.ext (by omega)

private lemma zero_notMem_QOf (ℓ q : ℕ) (hq : q < ℓ) (hℓ : 1 ≤ ℓ) :
    (⟨0, hℓ⟩ : Fin ℓ) ∉ QOf ℓ q hq := by
  simp [QOf]

/-- The sharpness scheme: commit queries the oracle, obtaining `r` uniform in
`Fin (ℓ + 1)`, and stores `r` with the first message bit; opening a set `Q`
leaks that bit exactly when `|Q| = r` and `0 ∉ Q`. -/
private def vcOf (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    VectorCommitment Unit (Fin (ℓ + 1)) Bool Unit (Fin (ℓ + 1) × Bool)
      (Option Bool) ℓ where
  commit m := do
    let r ← ask ℓ
    return ((), (r, m ⟨0, hℓ⟩))
  opening Q td := pure (if Q.card = td.1.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q
    then some td.2 else none)
  check _ _ _ := pure true

/-- The simulator: query the oracle; on the leak event guess the bit uniformly,
else return `none`, matching the real opening's shape. -/
private def simOf (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    HidingSimulator Unit (Fin (ℓ + 1)) Bool Unit (Option Bool) ℓ :=
  fun Q _ => do
    let r ← ask ℓ
    if Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q then do
      let b ← liftM ($ᵗ Bool : ProbComp Bool)
      return ((), some b)
    else return ((), none)

/-- The adaptive adversary: query `r`; if `r < ℓ` open `r` positions avoiding
`0` with messages differing only at `0`, and output the leaked bit; else open
everything with equal messages. -/
private def advOf (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    TwoMessageHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit (Option Bool) ℓ where
  State := Unit
  choose := do
    let r ← ask ℓ
    if hr : r.val < ℓ then
      return (fun _ => false, fun i => decide (i = ⟨0, hℓ⟩), QOf ℓ r.val hr, ())
    else
      return (fun _ => false, fun _ => false, Finset.univ, ())
  distinguish _ _ pf := pure (decide (pf = some true))

/-- The per-size attainment adversary for `q < ℓ`: open `q` positions avoiding
`0`, commit to the constant-`true` message, output whether the proof is
`some true`. -/
private def attainOf (ℓ q : ℕ) (hq : q < ℓ) :
    SimulationHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit (Option Bool) ℓ where
  State := Unit
  choose := pure (fun _ => true, QOf ℓ q hq, ())
  distinguish _ _ pf := pure (decide (pf = some true))

/-- Probability of `true` after a bind, as a lintegral. -/
private lemma prob_true_bind {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (oa : ProbComp α) (ob : α → ProbComp Bool) :
    𝒟[oa >>= ob] {true} = ∫⁻ x, 𝒟[ob x] {true} ∂𝒟[oa] := by
  rw [evalDist_bind_of_discrete]
  exact Measure.bind_apply (measurableSet_singleton true)
    Measurable.of_discrete.aemeasurable

/-- Query bounds for the simulator: one oracle query, then coins only. -/
private lemma simOf_makesAtMostQueries (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (simOf ℓ hℓ).MakesAtMostQueries 1 := by
  intro Q ans
  simp only [simOf, ask]
  refine isQueryBoundP_bind (n := 1) (m := 0) ?_ ?_
  · rw [isQueryBoundP_query_iff]
    intro _
    exact Nat.one_pos
  · intro r _
    by_cases h : Q.card = r.val ∧ (⟨0, hℓ⟩ : Fin ℓ) ∉ Q <;> simp only [h, if_true, if_false]
    · refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
      · exact isQueryBoundP_liftM_isRight _
      · intro b _
        exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

/-- Query bound for the adaptive adversary: one oracle query. -/
private lemma advOf_makesAtMostQueries (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (advOf ℓ hℓ).MakesAtMostQueries 1 := by
  intro cm pf
  simp only [advOf, ask]
  refine isQueryBoundP_bind (n := 1) (m := 0) ?_ ?_
  · rw [isQueryBoundP_query_iff]
    intro _
    exact Nat.one_pos
  · intro r _
    by_cases hr : r.val < ℓ <;> simp only [hr, dif_pos, dif_neg, pure_bind]
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

/-- The attainment adversary makes no oracle queries. -/
private lemma attainOf_makesAtMostQueries (ℓ q : ℕ) (hq : q < ℓ) :
    (attainOf ℓ q hq).MakesAtMostQueries 0 := by
  intro cm pf
  simp only [attainOf, pure_bind]
  exact isQueryBoundP_pure _ _ _

/-- The attainment adversary opens exactly `q` positions. -/
private lemma attainOf_opensExactly (ℓ q : ℕ) (hq : q < ℓ) :
    (attainOf ℓ q hq).OpensExactly q := by
  intro c hc
  simp only [attainOf, Set.mem_singleton_iff] at hc
  obtain rfl := hc
  exact card_QOf ℓ q hq
end Contribution

open OracleComp OracleSpec VectorCommitment MeasureTheory
open scoped ENNReal
example (ℓ : ℕ) : ($ᵗ Fin (ℓ + 1) : ProbComp (Fin (ℓ + 1))) = unifSpec.query ℓ := rfl
example : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 := by simp
example (ℓ : ℕ) (f : Fin (ℓ + 1) → ℝ≥0∞) :
    ∫⁻ r, f r ∂𝒟[($ᵗ Fin (ℓ + 1) : ProbComp (Fin (ℓ + 1)))] =
      ((ℓ + 1 : ℝ≥0∞))⁻¹ * ∑ r, f r := by
  simp [uniformSample]
#check @OracleSpec.AnswerMeasure.toMeasure
#check @SampleableType.sample
