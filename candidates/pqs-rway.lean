import VCVio.OracleComp.QueryTracking.Birthday
import VCVio.OracleComp.EvalDist.Sum

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Exact r-way collision occupancy frontier for the pinned logging oracle

PR #4805 proved the multi-collision birthday bound `C(n,r)/M^(r-1)` for
`loggingOracle` and stated it is not claimed tight for `r ≥ 3`: the union
bound over position sets is the only step that loses.  This file gives the
exact value.  For the homogeneous spec `Fin n →ₒ Fin M`, every adaptive
program with total query bound `n` creates an `r`-way collision (distinct
log positions, pairwise distinct inputs, one common output) with
probability at most the occupancy ratio
`#{f : Fin n → Fin M | some value is taken at least r times} / M^n`;
querying the `n` distinct inputs in order attains the ratio exactly; and
for `r ≥ 3`, `n ≥ r + 1` the ratio is strictly below the union bound
`C(n,r)/M^(r-1)`, because the constant function is counted by at least two
position sets.  The upper bound is a profile potential `Phi`: the exact
occupancy-completion probability from a count profile with a given number
of queries remaining, and adaptivity cannot beat its one-step average.
-/

namespace Contribution

open OracleComp OracleSpec ENNReal Finset

variable {n M r : ℕ}

/-- Occupancy-completion potential: probability that `left` further uniform
answers over `Fin M`, added to the count profile `c`, create a value with
count at least `r`. -/
private noncomputable def Phi (r M : ℕ) : ℕ → (Fin M → ℕ) → ℝ≥0∞
  | 0, c => if ∃ v, r ≤ c v then 1 else 0
  | left + 1, c =>
      if ∃ v, r ≤ c v then 1
      else (∑ v, Phi r M left (Function.update c v (c v + 1))) / M

private theorem phi_hit (left : ℕ) (c : Fin M → ℕ) (h : ∃ v, r ≤ c v) :
    Phi r M left c = 1 := by
  cases left <;> simp [Phi, h]

private theorem phi_succ_not_hit (left : ℕ) (c : Fin M → ℕ)
    (h : ¬ ∃ v, r ≤ c v) :
    Phi r M (left + 1) c =
      (∑ v, Phi r M left (Function.update c v (c v + 1))) / M := by
  simp [Phi, h]

/-- The profile `c` plus the outputs in `log` already contain an `r`-fold
value. -/
private def Hit (r : ℕ) (c : Fin M → ℕ)
    (log : QueryLog (Fin n →ₒ Fin M)) : Prop :=
  ∃ v, r ≤ c v + (log.filter (fun e => e.2 = v)).length

private theorem hit_cons_iff (c : Fin M → ℕ) (t : Fin n) (u : Fin M)
    (log : QueryLog (Fin n →ₒ Fin M)) :
    Hit r c ((⟨t, u⟩ : (i : Fin n) × Fin M) :: log) ↔
      Hit r (Function.update c u (c u + 1)) log := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    by_cases hvu : v = u
    · subst hvu
      simp only [List.filter_cons, decide_eq_true_eq] at hv
      rw [if_pos rfl] at hv
      simp only [List.length_cons] at hv
      rw [Function.update_self]
      omega
    · have hne : u ≠ v := fun h => hvu h.symm
      simp only [List.filter_cons, decide_eq_true_eq] at hv
      rw [if_neg hne] at hv
      rw [Function.update_noteq hvu]
      exact hv
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    by_cases hvu : v = u
    · subst hvu
      rw [Function.update_self] at hv
      simp only [List.filter_cons, decide_eq_true_eq, if_pos rfl,
        List.length_cons]
      omega
    · have hne : u ≠ v := fun h => hvu h.symm
      rw [Function.update_noteq hvu] at hv
      simp only [List.filter_cons, decide_eq_true_eq, if_neg hne]
      exact hv

/-- One logging-oracle query step averages the continuation event over the
uniform answer, updating the profile. -/
private theorem prEvent_hit_query_bind (hM : 1 ≤ M) (c : Fin M → ℕ)
    (t : Fin n) {α : Type} (mx : Fin M → OracleComp (Fin n →ₒ Fin M) α) :
    Pr{let z ← (simulateQ loggingOracle (liftM (query t) >>= mx)).run}[Hit r c z.2] =
      (∑ u, Pr{let z ← (simulateQ loggingOracle (mx u)).run}[
        Hit r (Function.update c u (c u + 1)) z.2]) / M := by
  rw [run_simulateQ_loggingOracle_query_bind, prEvent_bind_eq_tsum,
    tsum_fintype]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hsing : Pr{let y ← (query t : OracleComp (Fin n →ₒ Fin M) (Fin M))}[y = u] =
      (M : ℝ≥0∞)⁻¹ := by
    rw [prEvent_query_eq_card_div]
    simp
  rw [hsing, prEvent_map]
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  refine prEvent_congr _ _ fun z => ?_
  exact hit_cons_iff c t u z.2

/-- Adaptive upper bound: no program with `left` queries remaining beats
the profile potential. -/
private theorem prEvent_hit_le_phi (hM : 1 ≤ M) {α : Type}
    (oa : OracleComp (Fin n →ₒ Fin M) α) :
    ∀ (left : ℕ) (c : Fin M → ℕ), IsTotalQueryBound oa left →
      Pr{let z ← (simulateQ loggingOracle oa).run}[Hit r c z.2] ≤
        Phi r M left c := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro left c _
    by_cases h : ∃ v, r ≤ c v
    · rw [phi_hit left c h]
      exact prEvent_le_one _
    · refine le_of_eq_of_le
        (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hhit => ?_) bot_le
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨v, hv⟩ := hhit
      simp at hv
      exact h ⟨v, hv⟩
  | query_bind t mx ih =>
    intro left c hbound
    rw [isTotalQueryBound_query_bind_iff] at hbound
    obtain ⟨hpos, hrest⟩ := hbound
    by_cases h : ∃ v, r ≤ c v
    · rw [phi_hit left c h]
      exact prEvent_le_one _
    · obtain ⟨L, rfl⟩ : ∃ L, left = L + 1 := ⟨left - 1, by omega⟩
      rw [phi_succ_not_hit L c h, prEvent_hit_query_bind hM c t mx]
      gcongr
      exact ih _ L _ (hrest _)

/-- The nonadaptive program querying a list of inputs in order. -/
private def progList : List (Fin n) → OracleComp (Fin n →ₒ Fin M) Unit
  | [] => pure ()
  | t :: ts => liftM (query t) >>= fun _ => progList ts

private theorem progList_bound (ts : List (Fin n)) :
    IsTotalQueryBound (progList ts) ts.length := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    rw [progList, isTotalQueryBound_query_bind_iff]
    exact ⟨Nat.succ_pos _, fun _ => ih⟩

/-- Attainment step: the list program realizes the potential exactly. -/
private theorem prEvent_hit_progList (hM : 1 ≤ M) (ts : List (Fin n)) :
    ∀ c : Fin M → ℕ,
      Pr{let z ← (simulateQ loggingOracle (progList ts)).run}[Hit r c z.2] =
        Phi r M ts.length c := by
  induction ts with
  | nil =>
    intro c
    by_cases h : ∃ v, r ≤ c v
    · have hphi : Phi r M 0 c = 1 := phi_hit 0 c h
      rw [hphi]
      refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
      simp only [progList, simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨v, hv⟩ := h
      exact ⟨v, by simpa using hv⟩
    · have hphi : Phi r M 0 c = 0 := by simp [Phi, h]
      rw [hphi]
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hhit => ?_
      simp only [progList, simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨v, hv⟩ := hhit
      simp at hv
      exact h ⟨v, hv⟩
  | cons t ts ih =>
    intro c
    by_cases h : ∃ v, r ≤ c v
    · rw [phi_hit _ c h]
      refine prEvent_eq_one_of_forall_mem_support _ _ fun z _ => ?_
      obtain ⟨v, hv⟩ := h
      exact ⟨v, by omega⟩
    · show Pr{let z ← (simulateQ loggingOracle
          (liftM (query t) >>= fun _ => progList ts)).run}[Hit r c z.2] = _
      rw [prEvent_hit_query_bind hM c t (fun _ => progList ts),
        phi_succ_not_hit ts.length c h]
      congr 1
      exact Finset.sum_congr rfl fun u _ => ih _
