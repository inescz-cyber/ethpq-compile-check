import VCVio.OracleComp.QueryTracking.Birthday

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Kill-gate spike (reserve only, NOT a candidate bundle)

Potential `Phi r M left c`: probability that `left` further uniform
answers over `Fin M`, added to the current count profile `c`, create
some value with count at least `r`.  One-step recursion is the
uniform average over the next answer.  This file only checks that
the potential definition, its one-step equation, the hit case, and
the `≤ 1` bound compile against pinned VCVio
`QueryTracking.Birthday` (de1c84d6), and that the intended upper
statement shape elaborates.  No bundle, no submission.
-/

open OracleComp OracleSpec ENNReal Finset

namespace RWaySpike

/-- Occupancy-completion potential, recursion on remaining queries. -/
noncomputable def Phi (r M : ℕ) : ℕ → (Fin M → ℕ) → ℝ≥0∞
  | 0, c => if ∃ v, r ≤ c v then 1 else 0
  | left + 1, c =>
      if ∃ v, r ≤ c v then 1
      else (∑ v, Phi r M left (Function.update c v (c v + 1))) / M

theorem phi_hit (r M left : ℕ) (c : Fin M → ℕ) (h : ∃ v, r ≤ c v) :
    Phi r M left c = 1 := by
  cases left <;> simp [Phi, h]

theorem phi_zero_not_hit (r M : ℕ) (c : Fin M → ℕ) (h : ¬ ∃ v, r ≤ c v) :
    Phi r M 0 c = 0 := by
  simp [Phi, h]

/-- One-step recursion: uniform average over the next answer. -/
theorem phi_succ_not_hit (r M left : ℕ) (c : Fin M → ℕ)
    (h : ¬ ∃ v, r ≤ c v) :
    Phi r M (left + 1) c =
      (∑ v, Phi r M left (Function.update c v (c v + 1))) / M := by
  simp [Phi, h]

theorem phi_le_one (r M : ℕ) (hM : 0 < M) :
    ∀ (left : ℕ) (c : Fin M → ℕ), Phi r M left c ≤ 1 := by
  intro left
  induction left with
  | zero =>
    intro c
    by_cases h : ∃ v, r ≤ c v <;> simp [Phi, h]
  | succ left ih =>
    intro c
    by_cases h : ∃ v, r ≤ c v
    · rw [phi_hit r M (left + 1) c h]
    · rw [phi_succ_not_hit r M left c h, div_eq_mul_inv]
      calc (∑ v, Phi r M left (Function.update c v (c v + 1))) * (M : ℝ≥0∞)⁻¹
          ≤ (∑ _v : Fin M, (1 : ℝ≥0∞)) * (M : ℝ≥0∞)⁻¹ := by
            gcongr
            exact ih _
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
            exact ENNReal.mul_inv_cancel
              (by exact_mod_cast hM.ne') (by simp)

/-- Occupancy count ratio at the empty profile, as intended for the
root statement (cardinality written out, no new root definition). -/
noncomputable def occRatio (n M r : ℕ) : ℝ≥0∞ :=
  ((Finset.univ.filter (fun f : Fin n → Fin M =>
      ∃ v, r ≤ (Finset.univ.filter (fun i => f i = v)).card)).card :
    ℝ≥0∞) / (M : ℝ≥0∞) ^ n

/-- Intended upper-statement shape, elaboration check only (a `Prop`
definition, not a theorem; nothing is claimed or proved here). -/
def UpperShape : Prop :=
  ∀ {ι α : Type} {spec : OracleSpec.{0, 0} ι} [UniformAnswerMeasure spec]
    [∀ t, Fintype (spec.Range t)] (M n r : ℕ), 1 ≤ M →
    (∀ t, spec.Range t = Fin M) →
    ∀ (oa : OracleComp spec α), IsTotalQueryBound oa n →
    Pr{let z ← (simulateQ loggingOracle oa).run}[∃ ks : List ℕ, ks.length = r ∧ ks.Nodup ∧
        (∀ k ∈ ks, k < z.2.length) ∧
        (∀ k ∈ ks, ∀ l ∈ ks, k ≠ l → ∀ (hk : k < z.2.length)
          (hl : l < z.2.length), z.2[k].1 ≠ z.2[l].1) ∧
        ∃ (t₀ : spec.Domain) (u₀ : spec.Range t₀), ∀ k ∈ ks,
          ∃ (t : spec.Domain) (v : spec.Range t),
            z.2[k]? = some (⟨t, v⟩ : (t : spec.Domain) × spec.Range t) ∧
            HEq u₀ v] ≤ occRatio n M r

-- Consumer names at the pin must resolve.
#check @OracleComp.prEvent_logCollision_le_birthday_total_tight
#check @OracleComp.prEvent_pair_collision_le
#check @OracleSpec.loggingOracle
#check @IsTotalQueryBound
#check @UniformAnswerMeasure

#print axioms phi_le_one
#print axioms phi_succ_not_hit

end RWaySpike
