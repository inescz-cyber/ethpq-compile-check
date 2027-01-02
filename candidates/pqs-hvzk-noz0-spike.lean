import VCVio.CryptoFoundations.IdenSchemeWithAbort
import VCVio.OracleComp.Constructions.SampleableType.Measure

-- HVZK grinding without z0: exact accidental-mass frontier.
-- Reserve candidate (1 Jan 2027 malam): proof attempt v2, NOT yet submitted.
-- Definitions accB/grind/advOf/runOf follow merged #6055 shape (prior art #5867/#6055).
namespace Contribution

open OracleComp OracleSpec
open scoped ENNReal

variable {Stmt Wit Commit PrvState Chal Resp : Type}
  {rel : Stmt → Wit → Bool} [SampleableType Chal] [DecidableEq Chal]

def accB (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
    (s : Stmt) : Option (Commit × Chal × Resp) → Bool
  | some (cm, c, z) => ids.verify s cm c z
  | none => false

def grind (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
    (sim : Stmt → ProbComp (Option (Commit × Chal × Resp))) (s : Stmt) :
    ℕ → ProbComp (Option (Commit × Chal × Resp))
  | 0 => pure none
  | n + 1 => sim s >>= fun t => if accB ids s t then pure t else grind ids sim s n

def advOf (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
    (mx : ProbComp (Option (Commit × Chal × Resp))) (cm0 : Commit) (z0 : Resp) :
    ids.ImpAdversary (Option (Chal × Resp)) where
  commit _ := (fun t => match t with
    | some (cm, c, z) => (cm, some (c, z))
    | none => (cm0, none)) <$> mx
  respond _ c' st := pure (match st with
    | some (c, z) => if c' = c then z else z0
    | none => z0)

def runOf (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
    (s : Stmt) (cm0 : Commit) (z0 : Resp)
    (t : Option (Commit × Chal × Resp)) : ProbComp Bool :=
  (fun c' => match t with
    | some (cm, c, z) => ids.verify s cm c' (if c' = c then z else z0)
    | none => ids.verify s cm0 c' z0) <$> ($ᵗ Chal)

omit [DecidableEq Chal] in
theorem accB_iff {ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel}
    {s : Stmt} {t : Option (Commit × Chal × Resp)} :
    accB ids s t = true ↔ ∃ cm c z, t = some (cm, c, z) ∧ ids.verify s cm c z = true := by
  cases t with
  | none => simp [accB]
  | some t =>
    obtain ⟨cm, c, z⟩ := t
    simp only [accB, Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨cm, c, z, ⟨rfl, rfl, rfl⟩, h⟩
    · rintro ⟨cm', c', z', ⟨rfl, rfl, rfl⟩, h⟩; exact h

open MeasureTheory in
theorem bindDep {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (mx : ProbComp α) (p : α → Prop) [DecidablePred p]
    (yes : α → ProbComp β) (no : ProbComp β) (q : β → Prop) :
    Pr{let y ← mx >>= fun x => if p x then yes x else no}[q y] =
      (∫⁻ x in {x | p x}, Pr{let y ← yes x}[q y] ∂𝒟[mx]) +
        Pr{let x ← mx}[¬ p x] * Pr{let y ← no}[q y] := by
  classical
  have hpt : ∀ x, Pr{let y ← (if p x then yes x else no)}[q y] =
      {x | p x}.indicator (fun x => Pr{let y ← yes x}[q y]) x +
        {x | ¬ p x}.indicator (fun _ => Pr{let y ← no}[q y]) x := by
    intro x
    by_cases hx : p x <;> simp [hx]
  rw [prEvent_bind_eq_lintegral_of_discrete, lintegral_congr hpt,
    lintegral_add_left Measurable.of_discrete,
    lintegral_indicator MeasurableSet.of_discrete,
    lintegral_indicator MeasurableSet.of_discrete]
  congr 1
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [← prEvent_eq_evalDist_of_discrete mx (fun x => ¬ p x), mul_comm]

theorem result [Fintype Chal] [Nonempty Commit]
    (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
    (sim : Stmt → ProbComp (Option (Commit × Chal × Resp))) (s : Stmt)
    (cm0 : Commit) (d : Resp) :
    ∃ adv : ℕ → ids.ImpAdversary (Option (Chal × Resp)),
      (∀ n,
        Pr{let b ← ids.impExperiment (adv n) s}[b = true] =
            (∑ i ∈ Finset.range n,
              Pr{let t ← sim s}[¬ ∃ cm c z, t = some (cm, c, z) ∧
                ids.verify s cm c z = true] ^ i) *
              (Pr{let t ← sim s}[∃ cm c z, t = some (cm, c, z) ∧
                  ids.verify s cm c z = true] *
                (Fintype.card Chal : ℝ≥0∞)⁻¹ +
                Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
                  t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
                  c' ≠ c ∧ ids.verify s cm c' d = true]) +
            Pr{let t ← sim s}[¬ ∃ cm c z, t = some (cm, c, z) ∧
              ids.verify s cm c z = true] ^ n *
              Pr{let c' ← $ᵗ Chal}[ids.verify s cm0 c' d = true] ∧
        ((∀ cm c, ids.verify s cm c d = false) →
          Pr{let b ← ids.impExperiment (adv n) s}[b = true] =
            (Pr{let t ← sim s}[∃ cm c z, t = some (cm, c, z) ∧
                ids.verify s cm c z = true] *
              ∑ i ∈ Finset.range n,
                Pr{let t ← sim s}[¬ ∃ cm c z, t = some (cm, c, z) ∧
                  ids.verify s cm c z = true] ^ i) *
              (Fintype.card Chal : ℝ≥0∞)⁻¹)) ∧
      (Pr{let t ← sim s}[∃ cm c z, t = some (cm, c, z) ∧
          ids.verify s cm c z = true] = 1 →
        0 < Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
          t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
          c' ≠ c ∧ ids.verify s cm c' d = true] →
        (Fintype.card Chal : ℝ≥0∞)⁻¹ <
          Pr{let b ← ids.impExperiment (adv 1) s}[b = true]) := by
  classical
  let : MeasurableSpace (Option (Commit × Chal × Resp)) := ⊤
  let : MeasurableSpace Chal := ⊤
  refine ⟨fun n => advOf ids (grind ids sim s n) cm0 d, ?_⟩
  have hprog : ∀ mx : ProbComp (Option (Commit × Chal × Resp)),
      ids.impExperiment (advOf ids mx cm0 d) s = mx >>= runOf ids s cm0 d := by
    intro mx
    unfold IdenSchemeWithAbort.impExperiment
    simp only [advOf, map_eq_bind_pure_comp, bind_assoc, pure_bind]
    congr 1
    funext t
    cases t with
    | none => simp only [runOf, map_eq_bind_pure_comp, Function.comp_apply,
        Function.comp_def, pure_bind]
    | some t =>
      obtain ⟨cm, c, z⟩ := t
      simp only [runOf, map_eq_bind_pure_comp, Function.comp_apply,
        Function.comp_def, pure_bind]
  -- joint accidental mass as a lintegral over the simulator output
  have hacc_eq :
      Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
          t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
          c' ≠ c ∧ ids.verify s cm c' d = true] =
        ∫⁻ t, Pr{let c' ← $ᵗ Chal}[∃ cm c z,
          t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
          c' ≠ c ∧ ids.verify s cm c' d = true] ∂𝒟[sim s] :=
    by
      simpa only [prEvent_norm] using
        prEvent_bind_eq_lintegral_of_discrete (sim s)
          (fun t => (fun c' => ∃ cm c z,
            t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
            c' ≠ c ∧ ids.verify s cm c' d = true) <$> ($ᵗ Chal))
          (fun b : Prop => b)
  -- price of one accepting transcript
  have hrun : ∀ t, accB ids s t = true →
      Pr{let b ← runOf ids s cm0 d t}[b = true] =
        (Fintype.card Chal : ℝ≥0∞)⁻¹ +
          Pr{let c' ← $ᵗ Chal}[∃ cm c z,
            t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
            c' ≠ c ∧ ids.verify s cm c' d = true] := by
    intro t ht
    obtain ⟨cm, c, z, rfl, hv⟩ := accB_iff.mp ht
    have hL : Pr{let b ← runOf ids s cm0 d (some (cm, c, z))}[b = true] =
        Pr{let c' ← $ᵗ Chal}[c' = c ∨ (c' ≠ c ∧ ids.verify s cm c' d = true)] := by
      simp only [runOf, prEvent_map]
      apply prEvent_congr
      intro c'
      by_cases h : c' = c
      · subst h; simp [hv]
      · simp [h]
    have hR : Pr{let c' ← $ᵗ Chal}[∃ cm' c'' z',
          some (cm, c, z) = some (cm', c'', z') ∧ ids.verify s cm' c'' z' = true ∧
          c' ≠ c'' ∧ ids.verify s cm' c' d = true] =
        Pr{let c' ← $ᵗ Chal}[c' ≠ c ∧ ids.verify s cm c' d = true] := by
      apply prEvent_congr
      intro c'
      constructor
      · rintro ⟨cm', c'', z', h, -, hne, hvd⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hne, hvd⟩
      · rintro ⟨hne, hvd⟩
        exact ⟨cm, c, z, rfl, hv, hne, hvd⟩
    have hsplit : Pr{let c' ← $ᵗ Chal}[c' = c ∨ (c' ≠ c ∧ ids.verify s cm c' d = true)] =
        Pr{let c' ← $ᵗ Chal}[c' = c] +
          Pr{let c' ← $ᵗ Chal}[c' ≠ c ∧ ids.verify s cm c' d = true] := by
      rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
        prEvent_eq_evalDist_of_discrete]
      have hset : {c' : Chal | c' = c ∨ (c' ≠ c ∧ ids.verify s cm c' d = true)} =
          {c} ∪ {c' : Chal | c' ≠ c ∧ ids.verify s cm c' d = true} := by
        ext x
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rw [hset, MeasureTheory.measure_union]
      · congr 1
      · rw [Set.disjoint_left]
        rintro x rfl ⟨hx, -⟩
        exact hx rfl
      · exact MeasurableSet.of_discrete
    rw [hL, hsplit, SampleableType.prEvent_uniformSample_eq_singleton, hR]
  -- the accepting-branch integral
  have hI :
      (∫⁻ t in {t | accB ids s t = true},
          Pr{let b ← runOf ids s cm0 d t}[b = true] ∂𝒟[sim s]) =
        Pr{let t ← sim s}[∃ cm c z, t = some (cm, c, z) ∧
            ids.verify s cm c z = true] * (Fintype.card Chal : ℝ≥0∞)⁻¹ +
          Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
            t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
            c' ≠ c ∧ ids.verify s cm c' d = true] := by
    have hJzero : ∀ t, ¬ accB ids s t = true →
        Pr{let c' ← $ᵗ Chal}[∃ cm c z,
          t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
          c' ≠ c ∧ ids.verify s cm c' d = true] = 0 := by
      intro t ht
      refine prEvent_eq_zero_of_forall_not _ _ fun c' hc' => ?_
      obtain ⟨cm, c, z, rfl, hv, -, -⟩ := hc'
      exact ht (accB_iff.mpr ⟨cm, c, z, rfl, hv⟩)
    have hpt : ∀ t,
        {t | accB ids s t = true}.indicator
            (fun t => Pr{let b ← runOf ids s cm0 d t}[b = true]) t =
          {t | accB ids s t = true}.indicator
              (fun _ => (Fintype.card Chal : ℝ≥0∞)⁻¹) t +
            Pr{let c' ← $ᵗ Chal}[∃ cm c z,
              t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
              c' ≠ c ∧ ids.verify s cm c' d = true] := by
      intro t
      by_cases ht : accB ids s t = true
      · rw [Set.indicator_of_mem (s := {t | accB ids s t = true}) ht,
          Set.indicator_of_mem (s := {t | accB ids s t = true}) ht]
        exact hrun t ht
      · rw [Set.indicator_of_notMem (s := {t | accB ids s t = true}) ht,
          Set.indicator_of_notMem (s := {t | accB ids s t = true}) ht,
          hJzero t ht, add_zero]
    calc (∫⁻ t in {t | accB ids s t = true},
            Pr{let b ← runOf ids s cm0 d t}[b = true] ∂𝒟[sim s])
        = ∫⁻ t, {t | accB ids s t = true}.indicator
            (fun t => Pr{let b ← runOf ids s cm0 d t}[b = true]) t ∂𝒟[sim s] :=
          (MeasureTheory.lintegral_indicator MeasurableSet.of_discrete _).symm
      _ = ∫⁻ t, ({t | accB ids s t = true}.indicator
              (fun _ => (Fintype.card Chal : ℝ≥0∞)⁻¹) t +
            Pr{let c' ← $ᵗ Chal}[∃ cm c z,
              t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
              c' ≠ c ∧ ids.verify s cm c' d = true]) ∂𝒟[sim s] :=
          MeasureTheory.lintegral_congr hpt
      _ = (∫⁻ t, {t | accB ids s t = true}.indicator
              (fun _ => (Fintype.card Chal : ℝ≥0∞)⁻¹) t ∂𝒟[sim s]) +
            ∫⁻ t, Pr{let c' ← $ᵗ Chal}[∃ cm c z,
              t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
              c' ≠ c ∧ ids.verify s cm c' d = true] ∂𝒟[sim s] :=
          MeasureTheory.lintegral_add_left Measurable.of_discrete _
      _ = Pr{let t ← sim s}[∃ cm c z, t = some (cm, c, z) ∧
              ids.verify s cm c z = true] * (Fintype.card Chal : ℝ≥0∞)⁻¹ +
            Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
              t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
              c' ≠ c ∧ ids.verify s cm c' d = true] := by
          rw [← hacc_eq, MeasureTheory.lintegral_indicator MeasurableSet.of_discrete]
          congr 1
          simp only [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ]
          rw [mul_comm, ← prEvent_eq_evalDist_of_discrete (sim s)
            (fun t => accB ids s t = true)]
          congr 1
          exact prEvent_congr _ _ _ fun t => accB_iff
  -- recursion / closed form
  have hrec : ∀ n,
      Pr{let b ← ids.impExperiment (advOf ids (grind ids sim s n) cm0 d) s}[b = true] =
        (∑ i ∈ Finset.range n,
          Pr{let t ← sim s}[¬ ∃ cm c z, t = some (cm, c, z) ∧
            ids.verify s cm c z = true] ^ i) *
          (Pr{let t ← sim s}[∃ cm c z, t = some (cm, c, z) ∧
              ids.verify s cm c z = true] * (Fintype.card Chal : ℝ≥0∞)⁻¹ +
            Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
              t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
              c' ≠ c ∧ ids.verify s cm c' d = true]) +
        Pr{let t ← sim s}[¬ ∃ cm c z, t = some (cm, c, z) ∧
          ids.verify s cm c z = true] ^ n *
          Pr{let c' ← $ᵗ Chal}[ids.verify s cm0 c' d = true] := by
    intro n
    induction n with
    | zero =>
      simp only [hprog, grind, pure_bind, runOf, prEvent_map, Finset.range_zero,
        Finset.sum_empty, pow_zero, one_mul, zero_mul, zero_add]
    | succ n ih =>
      have hstep :
          Pr{let b ← ids.impExperiment (advOf ids (grind ids sim s (n + 1)) cm0 d) s}[b = true] =
            (Pr{let t ← sim s}[∃ cm c z, t = some (cm, c, z) ∧
                ids.verify s cm c z = true] * (Fintype.card Chal : ℝ≥0∞)⁻¹ +
              Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
                t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
                c' ≠ c ∧ ids.verify s cm c' d = true]) +
            Pr{let t ← sim s}[¬ ∃ cm c z, t = some (cm, c, z) ∧
                ids.verify s cm c z = true] *
              Pr{let b ← ids.impExperiment (advOf ids (grind ids sim s n) cm0 d) s}[b = true] := by
        have hgrind : grind ids sim s (n + 1) >>= runOf ids s cm0 d =
            sim s >>= fun t => if accB ids s t = true then runOf ids s cm0 d t
              else (grind ids sim s n >>= runOf ids s cm0 d) := by
          rw [grind, bind_assoc]
          congr 1
          funext t
          by_cases ht : accB ids s t = true
          · simp [ht]
          · simp [ht]
        rw [hprog, hgrind, bindDep, hI]
        congr 1
        rw [← hprog (grind ids sim s n)]
        congr 1
        exact prEvent_congr _ _ _ fun t => not_congr accB_iff
      have hsum : (∑ i ∈ Finset.range n,
            Pr{let t ← sim s}[¬ ∃ cm c z, t = some (cm, c, z) ∧
              ids.verify s cm c z = true] ^ (i + 1)) =
          Pr{let t ← sim s}[¬ ∃ cm c z, t = some (cm, c, z) ∧
              ids.verify s cm c z = true] *
            ∑ i ∈ Finset.range n,
              Pr{let t ← sim s}[¬ ∃ cm c z, t = some (cm, c, z) ∧
                ids.verify s cm c z = true] ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => pow_succ' _ _
      rw [hstep, ih, Finset.sum_range_succ', hsum]
      simp only [pow_zero, pow_succ']
      ring
  refine ⟨fun n => ⟨hrec n, fun hz0 => ?_⟩, fun ha haccpos => ?_⟩
  · have hacc0 :
        Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
          t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
          c' ≠ c ∧ ids.verify s cm c' d = true] = 0 := by
      rw [hacc_eq]
      have hz : ∀ t, Pr{let c' ← $ᵗ Chal}[∃ cm c z,
            t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
            c' ≠ c ∧ ids.verify s cm c' d = true] = 0 := by
        intro t
        refine prEvent_eq_zero_of_forall_not _ _ fun c' hc' => ?_
        obtain ⟨cm, c, z, -, -, -, hvd⟩ := hc'
        rw [hz0 cm c'] at hvd
        cases hvd
      simp only [hz, MeasureTheory.lintegral_zero]
    have hpdef0 : Pr{let c' ← $ᵗ Chal}[ids.verify s cm0 c' d = true] = 0 := by
      refine prEvent_eq_zero_of_forall_not _ _ fun c' hc' => ?_
      rw [hz0 cm0 c'] at hc'
      cases hc'
    rw [hrec n, hacc0, hpdef0]
    simp only [add_zero, mul_zero, add_zero]
    ring
  · have hnonempty : Nonempty Chal := by
      by_contra hne
      have hempty : IsEmpty Chal := not_nonempty_iff.mp hne
      have hacc0 :
          Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
            t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
            c' ≠ c ∧ ids.verify s cm c' d = true] = 0 := by
        rw [hacc_eq]
        have hz : ∀ t, Pr{let c' ← $ᵗ Chal}[∃ cm c z,
              t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
              c' ≠ c ∧ ids.verify s cm c' d = true] = 0 := by
          intro t
          refine prEvent_eq_zero_of_forall_not _ _ fun c' _ => ?_
          exact (IsEmpty.false c').elim
        simp only [hz, MeasureTheory.lintegral_zero]
      rw [hacc0] at haccpos
      exact lt_irrefl 0 haccpos
    have hcard : (Fintype.card Chal : ℝ≥0∞) ≠ 0 := by
      obtain ⟨c⟩ := hnonempty
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨c⟩).ne'
    have h1 := hrec 1
    rw [ha] at h1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, one_mul] at h1
    rw [h1]
    calc (Fintype.card Chal : ℝ≥0∞)⁻¹
        < (Fintype.card Chal : ℝ≥0∞)⁻¹ +
            Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
              t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
              c' ≠ c ∧ ids.verify s cm c' d = true] :=
          ENNReal.lt_add_right (ENNReal.inv_ne_top.mpr hcard) haccpos.ne'
      _ ≤ ((Fintype.card Chal : ℝ≥0∞)⁻¹ +
            Pr{let t ← sim s; let c' ← $ᵗ Chal}[∃ cm c z,
              t = some (cm, c, z) ∧ ids.verify s cm c z = true ∧
              c' ≠ c ∧ ids.verify s cm c' d = true]) +
            Pr{let t ← sim s}[¬ ∃ cm c z, t = some (cm, c, z) ∧
              ids.verify s cm c z = true] *
              Pr{let c' ← $ᵗ Chal}[ids.verify s cm0 c' d = true] :=
          le_self_add

end Contribution

-- ===== canonical direct measurement probe (not part of bundle) =====
open Lean in
partial def canonSizeP : Expr → Nat
  | .app f a => 7 + canonSizeP f + canonSizeP a
  | .lam _ t b _ => 10 + canonSizeP t + canonSizeP b
  | .forallE _ t b _ => 10 + canonSizeP t + canonSizeP b
  | .letE _ t v b _ => 8 + canonSizeP t + canonSizeP v + canonSizeP b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort _ => 8
  | .lit (.natVal n) => (toString n).length
  | .lit (.strVal s) => s.length + 2
  | .proj n i e => 8 + n.toString.length + (toString i).length + canonSizeP e
  | .mdata _ e => canonSizeP e
  | _ => 4

open Lean in
def dispName (n : Name) : String :=
  let s := n.toString
  if s == "Contribution" then "SELF"
  else if s.startsWith "Contribution." then "SELF." ++ (s.drop 13)
  else s

open Lean in
partial def levelLen (params : List Name) : Level → Nat
  | .zero => 1
  | .succ u => 7 + levelLen params u
  | .max u v => 6 + levelLen params u + levelLen params v
  | .imax u v => 7 + levelLen params u + levelLen params v
  | .param n => 1 + (toString (params.findIdx (· == n))).length
  | .mvar _ => 4

open Lean in
-- returns (rendered byte length per export.py semantics render, local consts encountered)
partial def renderLen (env : Environment) (params : List Name) : Expr → Nat × List Name
  | .bvar i => (1 + (toString i).length, [])
  | .fvar _ => (4, [])
  | .mvar _ => (4, [])
  | .sort u => (7 + levelLen params u, [])
  | .const n lv =>
      let base := (dispName n).toUTF8.size
      let lvLen := if lv.isEmpty then 0
        else 3 + (lv.map (levelLen params)).sum + (lv.length - 1)
      (base + lvLen, if (env.getModuleIdxFor? n).isNone then [n] else [])
  | .app f a =>
      let (lf, cf) := renderLen env params f
      let (la, ca) := renderLen env params a
      (7 + lf + la, cf ++ ca)
  | .lam _ t b _ =>
      let (lt, ct) := renderLen env params t
      let (lb, cb) := renderLen env params b
      (10 + lt + lb, ct ++ cb)
  | .forallE _ t b _ =>
      let (lt, ct) := renderLen env params t
      let (lb, cb) := renderLen env params b
      (9 + lt + lb, ct ++ cb)
  | .letE _ t v b _ =>
      let (lt, ct) := renderLen env params t
      let (lv, cv) := renderLen env params v
      let (lb, cb) := renderLen env params b
      (8 + lt + lv + lb, ct ++ cv ++ cb)
  | .lit (.natVal n) => ((toString n).length, [])
  | .lit (.strVal s) => (s.toUTF8.size + 2, [])
  | .proj n i e =>
      let (le, ce) := renderLen env params e
      (8 + (dispName n).toUTF8.size + (toString i).length + le,
       (if (env.getModuleIdxFor? n).isNone then [n] else []) ++ ce)
  | .mdata _ e => renderLen env params e

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some info := env.find? `Contribution.result | throwError "result not found"
  let (typeLen, c0) := renderLen env info.levelParams info.type
  let mut total := 10 + typeLen
  let mut pending : List Name := c0.eraseDup
  let mut done : List Name := []
  let mut report : List String := []
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if done.contains n then continue
    done := n :: done
    let some ci := env.find? n | throwError s!"semantic def missing {n}"
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
      | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
    let (lt, ct) := renderLen env ci.levelParams ci.type
    let mut seg := 1 + kind.length + 1 + (dispName n).toUTF8.size + 3 + lt
    let mut news := ct
    match ci.value? with
    | some v =>
        if kind != "thm" then
          let (lv, cv) := renderLen env ci.levelParams v
          seg := seg + 4 + lv
          news := news ++ cv
    | none => pure ()
    total := total + seg
    report := report ++ [s!"SEMDEF {n} kind={kind} segBytes={seg}"]
    for m in news.eraseDup do
      if !done.contains m && !pending.contains m then pending := m :: pending
  logInfo m!"CANON_SEMANTICS_TOTAL {total}"
  logInfo m!"CANON_THEOREM_TYPE_RENDER {typeLen}"
  for r in report do logInfo m!"{r}"
  logInfo m!"CANON_BYTES_APPROX {10 + canonSizeP info.type}"
  let ppAll ← liftTermElabM do
    withOptions (fun o => o.setBool `pp.all true |>.setBool `pp.universes true
        |>.setBool `pp.explicit true |>.setNat `pp.maxSteps 10000000) do
      let stx ← Lean.PrettyPrinter.delab info.type
      let fmt ← Lean.PrettyPrinter.ppTerm stx
      pure (fmt.pretty 1000000)
  logInfo m!"CANON_PPALL_BYTES {ppAll.toUTF8.size}"
  logInfo m!"CANON_PPALL_CHARS {ppAll.length}"
#print axioms Contribution.result
