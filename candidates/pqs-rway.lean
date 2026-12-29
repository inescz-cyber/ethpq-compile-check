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

variable {n M r k : ℕ} [UniformAnswerMeasure (Fin n →ₒ Fin M)]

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

private theorem ennreal_sum_div {ι : Type} (s : Finset ι) (f : ι → ℝ≥0∞)
    (a : ℝ≥0∞) : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (div_eq_mul_inv _ _).symm

/-- The profile `c` plus the outputs in `log` already contain an `r`-fold
value. -/
private def Hit (r : ℕ) (c : Fin M → ℕ)
    (log : QueryLog (Fin n →ₒ Fin M)) : Prop :=
  ∃ v, r ≤ c v + (log.filter (fun e => e.2 = v)).length

private theorem hit_cons_iff (c : Fin M → ℕ) (t : Fin n) (u : Fin M)
    (log : QueryLog (Fin n →ₒ Fin M)) :
    Hit r c ((⟨t, u⟩ : (i : Fin n) × Fin M) :: log) ↔
      Hit r (Function.update c u (c u + 1)) log := by
  have hcount : ∀ v : Fin M,
      ((((⟨t, u⟩ : (i : Fin n) × Fin M) :: log).filter
        (fun e => e.2 = v)).length =
        (if u = v then 1 else 0) +
          (log.filter (fun e => e.2 = v)).length) := by
    intro v
    by_cases h : u = v <;> simp [h, Nat.add_comm]
  have hupdate : ∀ v : Fin M,
      Function.update c u (c u + 1) v = c v + (if u = v then 1 else 0) := by
    intro v
    by_cases h : u = v
    · subst h
      simp
    · have hne : v ≠ u := fun hh => h hh.symm
      simp [h, Function.update_of_ne hne]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, by rw [hcount v] at hv; rw [hupdate v]; omega⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, by rw [hcount v]; rw [hupdate v] at hv; omega⟩

/-- One logging-oracle query step averages the continuation event over the
uniform answer, updating the profile. -/
private theorem prEvent_hit_query_bind (hM : 1 ≤ M) (c : Fin M → ℕ)
    (t : Fin n) {α : Type} (mx : Fin M → OracleComp (Fin n →ₒ Fin M) α) :
    Pr{let z ← (simulateQ loggingOracle ((liftM (OracleSpec.query (spec := Fin n →ₒ Fin M) t) : OracleComp (Fin n →ₒ Fin M) (Fin M)) >>= mx)).run}[Hit r c z.2] =
      (∑ u, Pr{let z ← (simulateQ loggingOracle (mx u)).run}[
        Hit r (Function.update c u (c u + 1)) z.2]) / M := by
  rw [run_simulateQ_loggingOracle_query_bind, prEvent_bind_eq_tsum,
    tsum_fintype]
  rw [ennreal_sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hsing : Pr{let y ← (OracleSpec.query (spec := Fin n →ₒ Fin M) t : OracleComp (Fin n →ₒ Fin M) (Fin M))}[y = u] =
      (M : ℝ≥0∞)⁻¹ := by
    rw [prEvent_liftM_query_eq_card_div]
    have hfilter : Finset.univ.filter (fun y : Fin M => y = u) = {u} := by
      ext y
      simp [eq_comm]
    rw [hfilter]
    simp
  rw [hsing, prEvent_map]
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply prEvent_congr
  intro z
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
private def progList (n M : ℕ) : List (Fin n) → OracleComp (Fin n →ₒ Fin M) Unit
  | [] => pure ()
  | t :: ts => (liftM (OracleSpec.query (spec := Fin n →ₒ Fin M) t) : OracleComp (Fin n →ₒ Fin M) (Fin M)) >>= fun _ => progList n M ts

private theorem progList_bound (ts : List (Fin n)) :
    IsTotalQueryBound (progList n M ts) ts.length := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    show IsTotalQueryBound
      ((liftM (OracleSpec.query (spec := Fin n →ₒ Fin M) t) : OracleComp (Fin n →ₒ Fin M) (Fin M)) >>=
        fun _ => progList n M ts) (t :: ts).length
    rw [isTotalQueryBound_query_bind_iff]
    exact ⟨Nat.succ_pos _, fun _ => ih⟩

/-- Attainment step: the list program realizes the potential exactly. -/
private theorem prEvent_hit_progList (hM : 1 ≤ M) (ts : List (Fin n)) :
    ∀ c : Fin M → ℕ,
      Pr{let z ← (simulateQ loggingOracle (progList n M ts)).run}[Hit r c z.2] =
        Phi r M ts.length c := by
  induction ts with
  | nil =>
    intro c
    by_cases h : ∃ v, r ≤ c v
    · have hphi : Phi r M 0 c = 1 := phi_hit 0 c h
      show _ = Phi r M 0 c
      rw [hphi]
      refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
      simp only [progList, simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨v, hv⟩ := h
      exact ⟨v, by simpa using hv⟩
    · have hphi : Phi r M 0 c = 0 := by simp [Phi, h]
      show _ = Phi r M 0 c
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
          ((liftM (OracleSpec.query (spec := Fin n →ₒ Fin M) t) : OracleComp (Fin n →ₒ Fin M) (Fin M)) >>= fun _ => progList n M ts)).run}[Hit r c z.2] =
        Phi r M (ts.length + 1) c
      rw [prEvent_hit_query_bind hM c t (fun _ => progList n M ts),
        phi_succ_not_hit ts.length c h]
      congr 1
      exact Finset.sum_congr rfl fun u _ => ih _

/-- Number of answer functions on `k` positions completing the profile. -/
private noncomputable def occCard (r M k : ℕ) (c : Fin M → ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin k → Fin M =>
    ∃ v, r ≤ c v + (Finset.univ.filter (fun i => f i = v)).card)).card

private theorem count_succ (f : Fin (k + 1) → Fin M) (v : Fin M) :
    (Finset.univ.filter (fun i => f i = v)).card =
      (if f 0 = v then 1 else 0) +
        (Finset.univ.filter (fun i : Fin k => Fin.tail f i = v)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  congr 1

private theorem occCard_succ (k : ℕ) (c : Fin M → ℕ) :
    occCard r M (k + 1) c =
      ∑ u, occCard r M k (Function.update c u (c u + 1)) := by
  classical
  unfold occCard
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun f : Fin (k + 1) → Fin M =>
      ∃ v, r ≤ c v + (Finset.univ.filter (fun i => f i = v)).card))
    (t := Finset.univ) (f := fun f => f 0) (fun f _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.card_bij (fun f _ => Fin.tail f) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    obtain ⟨⟨v, hv⟩, hf0⟩ := hf
    refine ⟨v, ?_⟩
    rw [count_succ f v, hf0] at hv
    by_cases hvu : v = u
    · subst hvu
      rw [Function.update_self]
      simp at hv
      omega
    · rw [Function.update_of_ne hvu]
      have hne : u ≠ v := fun h => hvu h.symm
      simp only [ite_eq_right hne, zero_add] at hv
      exact hv
  · intro f hf g hg hfg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
    have := Fin.cons_self_tail f
    have := Fin.cons_self_tail g
    rw [← Fin.cons_self_tail f, ← Fin.cons_self_tail g, hf.2, hg.2, hfg]
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨Fin.cons u g, ?_, Fin.tail_cons (α := fun _ => Fin M) u g⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨v, hv⟩ := hg
    constructor
    · refine ⟨v, ?_⟩
      rw [count_succ (Fin.cons u g) v]
      rw [Fin.cons_zero, Fin.tail_cons]
      by_cases hvu : v = u
      · subst hvu
        rw [Function.update_self] at hv
        simp
        omega
      · rw [Function.update_of_ne hvu] at hv
        have hne : u ≠ v := fun h => hvu h.symm
        simp only [ite_eq_right hne, zero_add]
        exact hv
    · exact Fin.cons_zero (α := fun _ => Fin M) u g

/-- The potential at the empty profile is the occupancy ratio; more
generally it is the completing-function count over `M^k`. -/
private theorem phi_eq_occCard (hM : 1 ≤ M) :
    ∀ (k : ℕ) (c : Fin M → ℕ),
      Phi r M k c = (occCard r M k c : ℝ≥0∞) / (M : ℝ≥0∞) ^ k := by
  intro k
  induction k with
  | zero =>
    intro c
    by_cases h : ∃ v, r ≤ c v
    · rw [phi_hit 0 c h]
      have : occCard r M 0 c = 1 := by
        unfold occCard
        rw [Finset.card_eq_one]
        refine ⟨fun i => i.elim0, ?_⟩
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro _
          funext i
          exact i.elim0
        · intro _
          obtain ⟨v, hv⟩ := h
          exact ⟨v, by simpa using hv⟩
      rw [this]
      simp
    · have hphi : Phi r M 0 c = 0 := by simp [Phi, h]
      rw [hphi]
      have : occCard r M 0 c = 0 := by
        unfold occCard
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _
        rintro ⟨v, hv⟩
        simp at hv
        exact h ⟨v, hv⟩
      rw [this]
      simp
  | succ k ih =>
    intro c
    by_cases h : ∃ v, r ≤ c v
    · rw [phi_hit _ c h]
      have hcard : occCard r M (k + 1) c = M ^ (k + 1) := by
        unfold occCard
        rw [Finset.filter_true_of_mem (fun f _ => by
          obtain ⟨v, hv⟩ := h
          exact ⟨v, le_trans hv (Nat.le_add_right _ _)⟩)]
        simp
      rw [hcard]
      rw [Nat.cast_pow]
      exact (ENNReal.div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr
        (Nat.one_le_iff_ne_zero.mp hM))) (by simp)).symm
    · rw [phi_succ_not_hit k c h, occCard_succ k c]
      rw [Finset.sum_congr rfl (fun u _ => ih (Function.update c u (c u + 1)))]
      rw [ennreal_sum_div]
      have hterm : ∀ u ∈ Finset.univ,
          (occCard r M k (Function.update c u (c u + 1)) : ℝ≥0∞) /
              (M : ℝ≥0∞) ^ k / (M : ℝ≥0∞) =
            (occCard r M k (Function.update c u (c u + 1)) : ℝ≥0∞) /
              (M : ℝ≥0∞) ^ (k + 1) := by
        intro u _
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top M))
            (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top M))),
          pow_succ]
      rw [Finset.sum_congr rfl hterm, ← ennreal_sum_div, Nat.cast_sum]

private theorem two_le_choose (hr : 3 ≤ r) (hn : r + 1 ≤ n) :
    2 ≤ n.choose r := by
  have h := Nat.choose_le_choose r hn
  rw [Nat.choose_succ_self_right] at h
  omega

/-- Strictness counting: the occupancy count is strictly below the union
bound count, since the constant function lies in at least two position
sets. -/
private theorem occCard_zero_lt (hM : 1 ≤ M) (hr : 3 ≤ r) (hn : r + 1 ≤ n) :
    occCard r M n 0 < n.choose r * M ^ (n - r + 1) := by
  classical
  set P := Finset.powersetCard r (Finset.univ : Finset (Fin n)) with hP
  set A : Finset (Fin n) → Finset (Fin n → Fin M) := fun S =>
    Finset.univ.filter (fun f => ∃ v, ∀ i ∈ S, f i = v) with hA
  set occSet : Finset (Fin n → Fin M) := Finset.univ.filter (fun f =>
    ∃ v, r ≤ (0 : Fin M → ℕ) v +
      (Finset.univ.filter (fun i => f i = v)).card) with hocc
  have hoccCard : occCard r M n 0 = occSet.card := rfl
  have hUnion : occSet = P.biUnion A := by
    ext f
    simp only [hocc, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, hP, Finset.mem_powersetCard, Finset.subset_univ,
      hA]
    constructor
    · rintro ⟨v, hv⟩
      simp only [Pi.zero_apply, zero_add] at hv
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hv
      exact ⟨S, hScard, v, fun i hi =>
        (Finset.mem_filter.mp (hSsub hi)).2⟩
    · rintro ⟨S, hScard, v, hv⟩
      refine ⟨v, ?_⟩
      simp only [Pi.zero_apply, zero_add]
      rw [← hScard]
      refine Finset.card_le_card fun i hi => ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv i hi⟩
  have hsumCard : ∑ S ∈ P, (A S).card =
      ∑ f : Fin n → Fin M, (P.filter (fun S => f ∈ A S)).card := by
    calc ∑ S ∈ P, (A S).card
        = ∑ S ∈ P, ∑ f : Fin n → Fin M, (if f ∈ A S then 1 else 0) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun f _ => ?_
          simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
      _ = ∑ f : Fin n → Fin M, ∑ S ∈ P, (if f ∈ A S then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ f : Fin n → Fin M, (P.filter (fun S => f ∈ A S)).card := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.card_filter]
  have hcardOcc : occSet.card =
      ∑ f : Fin n → Fin M, (if f ∈ occSet then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [hocc, Finset.mem_filter, Finset.mem_univ, true_and]
  have hstrict : occSet.card < ∑ S ∈ P, (A S).card := by
    rw [hcardOcc, hsumCard]
    refine Finset.sum_lt_sum (fun f _ => ?_) ?_
    · by_cases hf : f ∈ occSet
      · rw [ite_eq_left hf]
        rw [hUnion] at hf
        obtain ⟨S, hSP, hfA⟩ := Finset.mem_biUnion.mp hf
        have : S ∈ P.filter (fun S => f ∈ A S) :=
          Finset.mem_filter.mpr ⟨hSP, hfA⟩
        have := Finset.card_pos.mpr ⟨S, this⟩
        omega
      · rw [ite_eq_right hf]
        exact Nat.zero_le _
    · refine ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      have hconstOcc : (fun _ => (⟨0, by omega⟩ : Fin M)) ∈ occSet := by
        simp only [hocc, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp
        omega
      rw [ite_eq_left hconstOcc]
      have hmemb : (P.filter (fun S =>
          (fun _ => (⟨0, by omega⟩ : Fin M)) ∈ A S)) = P := by
        refine Finset.filter_true_of_mem fun S _ => ?_
        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨0, by omega⟩, fun i _ => rfl⟩
      rw [hmemb, hP, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
      exact two_le_choose hr hn
  have hcardA : ∀ S ∈ P, (A S).card ≤ M ^ (n - r + 1) := by
    intro S hSP
    rw [hP, Finset.mem_powersetCard] at hSP
    obtain ⟨-, hScard⟩ := hSP
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos, hScard]
      omega
    obtain ⟨i0, hi0⟩ := hSne
    have hinj : Set.InjOn
        (fun f : Fin n → Fin M => (f i0, fun i : ↥Sᶜ => f i))
        (A S : Set (Fin n → Fin M)) := by
      intro f hf g hg hfg
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hf).2
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hg).2
      have h1 : f i0 = g i0 := congrArg Prod.fst hfg
      funext i
      by_cases hiS : i ∈ S
      · rw [hv i hiS, hw i hiS, ← hv i0 hi0, ← hw i0 hi0, h1]
      · have h2 := congrFun (congrArg Prod.snd hfg) ⟨i, by
          simp [Finset.mem_compl, hiS]⟩
        exact h2
    calc (A S).card
        ≤ (Finset.univ : Finset (Fin M × (↥Sᶜ → Fin M))).card :=
          Finset.card_le_card_of_injOn _ (fun f _ => Finset.mem_univ _) hinj
      _ = M ^ (n - r + 1) := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_coe, Finset.card_compl, hScard, Fintype.card_fin, ← pow_succ']
  have hsumLe : ∑ S ∈ P, (A S).card ≤ n.choose r * M ^ (n - r + 1) := by
    calc ∑ S ∈ P, (A S).card
        ≤ ∑ _S ∈ P, M ^ (n - r + 1) := Finset.sum_le_sum hcardA
      _ = n.choose r * M ^ (n - r + 1) := by
          rw [Finset.sum_const, hP, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [hoccCard]
  exact lt_of_lt_of_le hstrict hsumLe

/-- Distinct positions with one common output force the profile hit. -/
private theorem hit_of_positions (log : QueryLog (Fin n →ₒ Fin M))
    (ks : List ℕ) (hnd : ks.Nodup) (v : Fin M)
    (hpos : ∀ k ∈ ks, ∃ hk : k < log.length, (log[k]'hk).2 = v) :
    ks.length ≤ (log.filter (fun e => e.2 = v)).length := by
  induction log generalizing ks with
  | nil =>
    cases ks with
    | nil => simp
    | cons k ks =>
      obtain ⟨hk, -⟩ := hpos k (by simp)
      simp at hk
  | cons e log ih =>
    by_cases h0 : 0 ∈ ks
    · have hlen : ks.length = (ks.erase 0).length + 1 := by
        rw [List.length_erase_of_mem h0]
        have := List.length_pos_of_mem h0
        omega
      have hposs : ∀ k ∈ ks.erase 0, k ≠ 0 := fun k hk hk0 => by
        subst hk0
        exact (List.Nodup.not_mem_erase hnd) hk
      have hshift : ((ks.erase 0).map (· - 1)).length ≤
          (log.filter (fun e => e.2 = v)).length := by
        refine ih _ ?_ ?_
        · refine List.Nodup.map_on (fun a ha b hb hab => ?_)
            (hnd.erase 0)
          have ha' := hposs a ha
          have hb' := hposs b hb
          omega
        · intro k hk
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
          obtain ⟨hklen, hkout⟩ := hpos k' (List.mem_of_mem_erase hk')
          have hk0 : k' ≠ 0 := hposs k' hk'
          refine ⟨by simp at hklen ⊢; omega, ?_⟩
          have : (e :: log)[k']'hklen = log[k' - 1]'(by
            simp at hklen ⊢; omega) := by
            obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
            simp
          rw [this] at hkout
          exact hkout
      rw [List.length_map] at hshift
      obtain ⟨hk0len, h0out⟩ := hpos 0 h0
      simp only [List.getElem_cons_zero] at h0out
      rw [hlen]
      simp only [List.filter_cons, decide_eq_true_eq]
      rw [ite_eq_left h0out]
      simp only [List.length_cons]
      omega
    · have hposs : ∀ k ∈ ks, k ≠ 0 := fun k hk hk0 => h0 (hk0 ▸ hk)
      have hshift : (ks.map (· - 1)).length ≤
          (log.filter (fun e => e.2 = v)).length := by
        refine ih _ ?_ ?_
        · refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd
          have ha' := hposs a ha
          have hb' := hposs b hb
          omega
        · intro k hk
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
          obtain ⟨hklen, hkout⟩ := hpos k' hk'
          have hk0 : k' ≠ 0 := hposs k' hk'
          refine ⟨by simp at hklen ⊢; omega, ?_⟩
          have : (e :: log)[k']'hklen = log[k' - 1]'(by
            simp at hklen ⊢; omega) := by
            obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
            simp
          rw [this] at hkout
          exact hkout
      rw [List.length_map] at hshift
      simp only [List.filter_cons, decide_eq_true_eq]
      split
      · simp only [List.length_cons]
        omega
      · exact hshift

private theorem progList_support_fst (ts : List (Fin n))
    (z : Unit × QueryLog (Fin n →ₒ Fin M))
    (hz : z ∈ support ((simulateQ loggingOracle (progList n M ts)).run)) :
    z.2.map Sigma.fst = ts := by
  induction ts generalizing z with
  | nil =>
    simp only [progList, simulateQ_pure, WriterT.run_pure', support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    rfl
  | cons t ts ih =>
    have hprog : progList n M (t :: ts) =
        liftM (OracleSpec.query (spec := Fin n →ₒ Fin M) t) >>= fun _ => progList n M ts := rfl
    rw [hprog, run_simulateQ_loggingOracle_query_bind, support_bind] at hz
    simp only [Set.mem_iUnion, support_map] at hz
    obtain ⟨u, -, z', hz', rfl⟩ := hz
    simp [ih z' hz']

private theorem card_positions_eq_filter_length
    (log : QueryLog (Fin n →ₒ Fin M)) (v : Fin M) :
    (Finset.univ.filter (fun k : Fin log.length =>
      (log[k.val]'k.isLt).2 = v)).card =
      (log.filter (fun e => e.2 = v)).length := by
  induction log with
  | nil => simp
  | cons e log ih =>
    show (Finset.univ.filter (fun k : Fin (log.length + 1) =>
      ((e :: log)[k.val]'(by simp [k.isLt])).2 = v)).card = _
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.filter_cons, decide_eq_true_eq]
    by_cases he : e.2 = v <;> simp only [he, ite_true, ite_false,
      List.length_cons]
    · rw [← ih, Finset.card_filter]
      change (if e.2 = v then 1 else 0) + _ = _ + 1
      simp [he, Nat.add_comm]
    · rw [← ih, Finset.card_filter]
      change (if e.2 = v then 1 else 0) + _ = _
      simp [he]


private theorem hit_of_event {α : Type} (z : α × QueryLog (Fin n →ₒ Fin M))
    (hz : ∃ ks : List ℕ, ks.length = r ∧ ks.Nodup ∧
        (∀ k ∈ ks, k < z.2.length) ∧
        (∀ k ∈ ks, ∀ l ∈ ks, k ≠ l → ∀ (hk : k < z.2.length)
          (hl : l < z.2.length), (z.2[k]'hk).1 ≠ (z.2[l]'hl).1) ∧
        ∃ (t₀ : Fin n) (u₀ : Fin M), ∀ k ∈ ks,
          ∃ (t : Fin n) (v : Fin M),
            z.2[k]? = some (⟨t, v⟩ : (i : Fin n) × Fin M) ∧ HEq u₀ v) :
    Hit r 0 z.2 := by
  obtain ⟨ks, hlen, hnd, hlt, -, t₀, u₀, hmatch⟩ := hz
  refine ⟨u₀, ?_⟩
  simp only [Pi.zero_apply, zero_add]
  rw [← hlen]
  refine hit_of_positions z.2 ks hnd u₀ fun k hk => ?_
  obtain ⟨t, v, hlog, hheq⟩ := hmatch k hk
  refine ⟨hlt k hk, ?_⟩
  rw [List.getElem?_eq_getElem (hlt k hk)] at hlog
  have hentry := Option.some.inj hlog
  rw [hentry]
  exact (eq_of_heq hheq).symm

/-- On the attainment program's traces, the collision event is exactly the
profile hit. -/
private theorem event_iff_hit_of_progList (hn : 0 < n)
    (z : Unit × QueryLog (Fin n →ₒ Fin M))
    (hzfst : z.2.map Sigma.fst = List.finRange n) :
    (∃ ks : List ℕ, ks.length = r ∧ ks.Nodup ∧
        (∀ k ∈ ks, k < z.2.length) ∧
        (∀ k ∈ ks, ∀ l ∈ ks, k ≠ l → ∀ (hk : k < z.2.length)
          (hl : l < z.2.length), (z.2[k]'hk).1 ≠ (z.2[l]'hl).1) ∧
        ∃ (t₀ : Fin n) (u₀ : Fin M), ∀ k ∈ ks,
          ∃ (t : Fin n) (v : Fin M),
            z.2[k]? = some (⟨t, v⟩ : (i : Fin n) × Fin M) ∧ HEq u₀ v) ↔
      Hit r 0 z.2 := by
  constructor
  · exact hit_of_event z
  · rintro ⟨v, hv⟩
    simp only [Pi.zero_apply, zero_add] at hv
    have hloglen : z.2.length = n := by
      have := congrArg List.length hzfst
      simpa using this
    rw [← card_positions_eq_filter_length z.2 v] at hv
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hv
    refine ⟨Finset.sort (S.image Fin.val) (· ≤ ·), ?_,
      Finset.sort_nodup _ _, ?_, ?_, ⟨0, by omega⟩, v, ?_⟩
    · rw [Finset.length_sort,
        Finset.card_image_of_injOn (fun a _ b _ hab => Fin.ext hab), hScard]
    · intro k hk
      rw [Finset.mem_sort] at hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
      exact j.isLt
    · intro k hk l hl hkl hklen hllen hinput
      have hfst : ∀ (m : ℕ) (hm : m < z.2.length),
          (z.2[m]'hm).1 = ⟨m, by rw [← hloglen]; exact hm⟩ := by
        intro m hm
        have hmn : m < n := by rw [← hloglen]; exact hm
        have h : (z.2.map Sigma.fst)[m]? = some ⟨m, hmn⟩ := by
          rw [hzfst]
          simp [hmn]
        have h2 : (z.2.map Sigma.fst)[m]? = some (z.2[m]'hm).1 := by
          simp [List.getElem?_map, List.getElem?_eq_getElem hm]
        exact Option.some.inj (h2.symm.trans h)
      rw [hfst k hklen, hfst l hllen] at hinput
      exact hkl (congrArg Fin.val hinput)
    · intro k hk
      rw [Finset.mem_sort] at hk
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hk
      have hkout : (z.2[j.val]'j.isLt).2 = v :=
        (Finset.mem_filter.mp (hSsub hjS)).2
      refine ⟨(z.2[j.val]'j.isLt).1, v, ?_, HEq.rfl⟩
      rw [List.getElem?_eq_getElem j.isLt]
      congr 1
      exact Sigma.ext rfl (by simpa using hkout)

/-- **Exact r-way collision occupancy frontier.**  For `r ≥ 3` and
`n ≥ r + 1`, the occupancy ratio is the exact adaptive maximum, attained
by querying distinct inputs, and is strictly below the union bound of
#4805. -/
theorem result (M n r : ℕ) [UniformAnswerMeasure (Fin n →ₒ Fin M)] (hM : 1 ≤ M) (hr : 3 ≤ r) (hn : r + 1 ≤ n) :
    (∀ {α : Type} (oa : OracleComp (Fin n →ₒ Fin M) α),
        IsTotalQueryBound oa n →
        Pr{let z ← (simulateQ loggingOracle oa).run}[∃ ks : List ℕ,
            ks.length = r ∧ ks.Nodup ∧ (∀ k ∈ ks, k < z.2.length) ∧
            (∀ k ∈ ks, ∀ l ∈ ks, k ≠ l → ∀ (hk : k < z.2.length)
              (hl : l < z.2.length), (z.2[k]'hk).1 ≠ (z.2[l]'hl).1) ∧
            ∃ (t₀ : Fin n) (u₀ : Fin M), ∀ k ∈ ks,
              ∃ (t : Fin n) (v : Fin M),
                z.2[k]? = some (⟨t, v⟩ : (i : Fin n) × Fin M) ∧ HEq u₀ v] ≤
          ((Finset.univ.filter (fun f : Fin n → Fin M =>
              ∃ v, r ≤ (Finset.univ.filter (fun i => f i = v)).card)).card :
            ℝ≥0∞) / (M : ℝ≥0∞) ^ n) ∧
    (∃ oa : OracleComp (Fin n →ₒ Fin M) Unit,
        IsTotalQueryBound oa n ∧
        Pr{let z ← (simulateQ loggingOracle oa).run}[∃ ks : List ℕ,
            ks.length = r ∧ ks.Nodup ∧ (∀ k ∈ ks, k < z.2.length) ∧
            (∀ k ∈ ks, ∀ l ∈ ks, k ≠ l → ∀ (hk : k < z.2.length)
              (hl : l < z.2.length), (z.2[k]'hk).1 ≠ (z.2[l]'hl).1) ∧
            ∃ (t₀ : Fin n) (u₀ : Fin M), ∀ k ∈ ks,
              ∃ (t : Fin n) (v : Fin M),
                z.2[k]? = some (⟨t, v⟩ : (i : Fin n) × Fin M) ∧ HEq u₀ v] =
          ((Finset.univ.filter (fun f : Fin n → Fin M =>
              ∃ v, r ≤ (Finset.univ.filter (fun i => f i = v)).card)).card :
            ℝ≥0∞) / (M : ℝ≥0∞) ^ n) ∧
    ((Finset.univ.filter (fun f : Fin n → Fin M =>
        ∃ v, r ≤ (Finset.univ.filter (fun i => f i = v)).card)).card :
      ℝ≥0∞) / (M : ℝ≥0∞) ^ n <
      (n.choose r : ℝ≥0∞) / (M : ℝ≥0∞) ^ (r - 1) := by
  have hocc : occCard r M n 0 =
      (Finset.univ.filter (fun f : Fin n → Fin M =>
        ∃ v, r ≤ (Finset.univ.filter (fun i => f i = v)).card)).card := by
    unfold occCard
    congr 1
    refine Finset.filter_congr fun f _ => ?_
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, by simpa using hv⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, by simpa using hv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro α oa hbound
    refine le_trans (prEvent_mono _ _ _ fun z hz => ?_)
      (le_trans (prEvent_hit_le_phi (r := r) hM oa n 0 hbound) ?_)
    · exact hit_of_event (r := r) z hz
    · rw [phi_eq_occCard (r := r) hM n 0, hocc]
  · refine ⟨progList n M (List.finRange n), ?_, ?_⟩
    · have h := progList_bound (n := n) (M := M) (List.finRange n)
      rwa [List.length_finRange] at h
    · have heq : Pr{let z ← (simulateQ loggingOracle
            (progList n M (List.finRange n))).run}[∃ ks : List ℕ,
              ks.length = r ∧ ks.Nodup ∧ (∀ k ∈ ks, k < z.2.length) ∧
              (∀ k ∈ ks, ∀ l ∈ ks, k ≠ l → ∀ (hk : k < z.2.length)
                (hl : l < z.2.length), (z.2[k]'hk).1 ≠ (z.2[l]'hl).1) ∧
              ∃ (t₀ : Fin n) (u₀ : Fin M), ∀ k ∈ ks,
                ∃ (t : Fin n) (v : Fin M),
                  z.2[k]? = some (⟨t, v⟩ : (i : Fin n) × Fin M) ∧ HEq u₀ v] =
          Pr{let z ← (simulateQ loggingOracle
            (progList n M (List.finRange n))).run}[Hit r 0 z.2] := by
        refine le_antisymm
          (prEvent_mono _ _ _ fun z hz => hit_of_event (r := r) z hz)
          (prEvent_mono_of_support _ _ _ fun z hz hhit => ?_)
        exact (event_iff_hit_of_progList (r := r) (by omega) z
          (progList_support_fst (List.finRange n) z hz)).mpr hhit
      rw [heq, prEvent_hit_progList (r := r) hM (List.finRange n) 0,
        List.length_finRange, phi_eq_occCard (r := r) hM n 0, hocc]
  · have hlt := occCard_zero_lt (r := r) hM hr hn
    rw [← hocc]
    have hMpos : (0 : ℝ≥0∞) < (M : ℝ≥0∞) ^ n := by positivity
    have hMfin : (M : ℝ≥0∞) ^ n ≠ ⊤ := by simp
    have hrhs : (n.choose r : ℝ≥0∞) / (M : ℝ≥0∞) ^ (r - 1) =
        (n.choose r * M ^ (n - r + 1) : ℕ) / (M : ℝ≥0∞) ^ n := by
      rw [Nat.cast_mul, Nat.cast_pow,
        ← ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr
          (by omega : M ≠ 0))) (by simp), ← pow_add]
      congr 2
      omega
    rw [hrhs]
    exact ENNReal.div_lt_div_right hMpos.ne' hMfin (by exact_mod_cast hlt)

end Contribution

#print axioms Contribution.result

partial def canonSize : Lean.Expr → Nat
  | .app f a => 7 + canonSize f + canonSize a
  | .lam _ t b _ => 10 + canonSize t + canonSize b
  | .forallE _ t b _ => 10 + canonSize t + canonSize b
  | .letE _ t v b _ => 8 + canonSize t + canonSize v + canonSize b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort _ => 8
  | .lit (.natVal n) => (toString n).length
  | .lit (.strVal s) => s.length + 2
  | .proj n i e => 8 + n.toString.length + (toString i).length + canonSize e
  | .mdata _ e => canonSize e
  | _ => 4
open Lean Elab Command in
elab "#canon_size" n:ident : command => do
  let env ← getEnv
  match env.find? n.getId with
  | some info => logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
  | none => logError m!"not found {n.getId}"
#canon_size Contribution.result
