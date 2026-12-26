import VCVio.CryptoFoundations.CoordinateFork.Extraction
import VCVio.OracleComp.QueryTracking.ExpectedQueryCount
import Mathlib.Tactic

namespace Contribution

open OracleComp OracleSpec SigmaProtocol MeasureTheory
open scoped ENNReal


variable {Stmt Wit Commit PrvState Resp ι S : Type} {rel : Stmt → Wit → Bool}
variable [DecidableEq ι] [Fintype ι] [DecidableEq S] [Fintype S] [DecidableEq Resp]
variable [SampleableType (ι → S)]

/-- Oracle spec: public uniform sampling plus table lookups. -/
private abbrev TableSpec (ι S Resp : Type) : OracleSpec (ℕ ⊕ (ι → S)) :=
  unifSpec + ((ι → S) →ₒ Resp)

private def charged : (ℕ ⊕ (ι → S)) → Prop := fun t => Sum.isRight t = true

private instance : DecidablePred (charged (ι := ι) (S := S)) := fun t =>
  inferInstanceAs (Decidable (Sum.isRight t = true))

/-- Table handler: uniform queries answered uniformly, table queries from the
fixed response table held in the state, which never changes. -/
private def handler :
    QueryImpl (TableSpec ι S Resp) (StateT ((ι → S) → Resp) ProbComp) :=
  fun t => match t with
    | .inl n => fun τ => (fun i => (i, τ)) <$> $[0..n]
    | .inr c => fun τ => pure (τ c, τ)

private def liftProb {α : Type} (mx : ProbComp α) :
    OracleComp (TableSpec ι S Resp) α :=
  simulateQ (fun n => liftM ((TableSpec ι S Resp).query (Sum.inl n))) mx

private def queryTable (c : ι → S) : OracleComp (TableSpec ι S Resp) Resp :=
  liftM ((TableSpec ι S Resp).query (Sum.inr c))

private def interp (τ : (ι → S) → Resp) {α : Type}
    (oa : OracleComp (TableSpec ι S Resp) α) : ProbComp α :=
  Prod.fst <$> (simulateQ handler oa).run τ

private noncomputable def ecount (τ : (ι → S) → Resp) {α : Type}
    (oa : OracleComp (TableSpec ι S Resp) α) : ℝ≥0∞ :=
  expectedSimulatedQueryCount handler charged oa τ

/-- One coordinate of Figure 11 as an oracle program: sample a pool position
with public randomness, look the updated challenge up in the table oracle,
recurse without replacement until `r` accepting values are collected. -/
private def draws (V : (ι → S) → Resp → Bool) (c₀ : ι → S) (j : ι) :
    ℕ → List S → OracleComp (TableSpec ι S Resp) (List (S × Resp))
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | r + 1, x :: xs => do
      let i ← liftProb $[0..xs.length]
      let y := (x :: xs)[(i : ℕ)]'(by simpa using i.isLt)
      let resp ← queryTable (Function.update c₀ j y)
      let rest ← draws V c₀ j
        (if V (Function.update c₀ j y) resp then r else r + 1)
        ((x :: xs).eraseIdx i)
      pure ((y, resp) :: rest)
  termination_by _ pool => pool.length
  decreasing_by
    have hi : (i : ℕ) < (x :: xs).length := by simpa using i.isLt
    rw [List.length_eraseIdx_of_lt hi]
    simp only [List.length_cons] at hi ⊢
    omega

/-- All coordinates, sequentially, accumulating the drawn pairs per
coordinate into a function. -/
private noncomputable def coordSeq (V : (ι → S) → Resp → Bool) (k : ℕ) (c₀ : ι → S) :
    List ι → (ι → List (S × Resp)) →
      OracleComp (TableSpec ι S Resp) (ι → List (S × Resp))
  | [], acc => pure acc
  | j :: js, acc => do
      let pairs ← draws V c₀ j (k - 1) (altPool c₀ j)
      coordSeq V k c₀ js (Function.update acc j pairs)

/-- Accepting transcripts read off the answers actually queried. -/
private def transcriptsAns (V : (ι → S) → Resp → Bool) (c₀ : ι → S)
    (resp₀ : Resp) (d : ι → List (S × Resp)) :
    Finset ((ι → S) × Resp) :=
  insert (c₀, resp₀) (Finset.univ.biUnion fun j =>
    ((d j).filter fun p => V (Function.update c₀ j p.1) p.2).map
      (fun p => (Function.update c₀ j p.1, p.2)) |>.toFinset)

/-- The Figure 11 extractor as an oracle program over public randomness plus
the response-table oracle. -/
private noncomputable def program
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel)
    (k : ℕ) (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit)
    (x : Stmt) (pc : Commit) :
    OracleComp (TableSpec ι S Resp) (Option Wit) := do
  let c₀ ← liftProb ($ᵗ (ι → S))
  let resp₀ ← queryTable c₀
  if σ.verify x pc c₀ resp₀ then do
    let d ← coordSeq (σ.verify x pc) k c₀ Finset.univ.toList (fun _ => [])
    if ∀ j, ((d j).filter fun p =>
        σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1 then
      some <$> liftProb (ext x pc (transcriptsAns (σ.verify x pc) c₀ resp₀ d))
    else pure none
  else pure none


/-- Clean map/bind equation for OracleComp: the generic
`map_eq_bind_pure_comp` for ProbComp depends on `sorryAx` through the
upstream LawfulFunctor instance, so we prove the equation by induction. -/
private theorem map_eq_bind_clean {α β : Type} (f : α → β)
    (mx : OracleComp (TableSpec ι S Resp) α) :
    f <$> mx = mx >>= pure ∘ f := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp only [map_pure, pure_bind, Function.comp_apply]
  | query_bind t k ih =>
      rw [map_bind, bind_assoc]
      exact bind_congr fun i => ih i

private theorem map_eq_bind_clean_prob {α β : Type} (f : α → β)
    (mx : ProbComp α) : f <$> mx = mx >>= pure ∘ f := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp only [map_pure, pure_bind, Function.comp_apply]
  | query_bind t k ih =>
      rw [map_bind, bind_assoc]
      exact bind_congr fun i => ih i

private theorem map_map_clean {α β γ : Type} (f : β → γ) (g : α → β)
    (mx : OracleComp (TableSpec ι S Resp) α) :
    f <$> g <$> mx = (f ∘ g) <$> mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp only [map_pure, Function.comp_apply]
  | query_bind t k ih =>
      rw [map_bind, map_bind, map_bind]
      exact bind_congr fun i => ih i

private theorem map_map_clean_prob {α β γ : Type} (f : β → γ) (g : α → β)
    (mx : ProbComp α) : f <$> g <$> mx = (f ∘ g) <$> mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp only [map_pure, Function.comp_apply]
  | query_bind t k ih =>
      rw [map_bind, map_bind, map_bind]
      exact bind_congr fun i => ih i

private theorem map_id_clean_prob {α : Type} (mx : ProbComp α) :
    (fun a => a) <$> mx = mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp only [map_pure]
  | query_bind t k ih =>
      rw [map_bind]
      exact bind_congr fun i => ih i


private theorem interp_pure (τ : (ι → S) → Resp) {α : Type} (a : α) :
    interp τ (pure a : OracleComp (TableSpec ι S Resp) α) = pure a := by
  simp [interp]


private theorem fst_map_clean (τ : (ι → S) → Resp) {α : Type}
    (mx : ProbComp α) : Prod.fst <$> ((fun a => (a, τ)) <$> mx) = mx := by
  rw [map_map_clean_prob,
    show Prod.fst ∘ (fun a => (a, τ)) = fun a => a from funext fun a => rfl]
  exact map_id_clean_prob mx

private theorem interp_unfold (τ : (ι → S) → Resp) {α : Type}
    (oa : OracleComp (TableSpec ι S Resp) α) :
    interp τ oa = Prod.fst <$> (simulateQ handler oa).run τ := rfl

private theorem run_eq_map_interp (τ : (ι → S) → Resp) {α : Type}
    (oa : OracleComp (TableSpec ι S Resp) α) :
    (simulateQ handler oa).run τ = (fun a => (a, τ)) <$> interp τ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      rw [interp_pure, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind t k ih =>
      cases t with
      | inl n =>
          have hrun : (simulateQ handler
                (liftM ((TableSpec ι S Resp).query (Sum.inl n)) >>= k)).run τ
              = $[0..n] >>= fun i => (simulateQ handler (k i)).run τ := by
            rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
            show ((fun i => (i, τ)) <$> $[0..n]) >>=
                (fun p => (simulateQ handler (k p.1)).run p.2) = _
            rw [bind_map_left]
          have h2 : interp τ
                (liftM ((TableSpec ι S Resp).query (Sum.inl n)) >>= k)
              = $[0..n] >>= fun i => interp τ (k i) := by
            rw [interp_unfold, hrun, map_bind]
            refine bind_congr fun i => ?_
            rw [ih i]
            exact fst_map_clean τ _
          rw [hrun, h2, map_bind]
          exact bind_congr fun i => ih i
      | inr c =>
          have hrun : (simulateQ handler
                (liftM ((TableSpec ι S Resp).query (Sum.inr c)) >>= k)).run τ
              = (simulateQ handler (k (τ c))).run τ := by
            rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
            show (pure (τ c, τ) : ProbComp (Resp × ((ι → S) → Resp))) >>=
                (fun p => (simulateQ handler (k p.1)).run p.2) = _
            rw [pure_bind]
          have h2 : interp τ
                (liftM ((TableSpec ι S Resp).query (Sum.inr c)) >>= k)
              = interp τ (k (τ c)) := by
            rw [interp_unfold, hrun, ih (τ c)]
            exact fst_map_clean τ _
          rw [hrun, h2]
          exact ih (τ c)

private theorem interp_bind (τ : (ι → S) → Resp) {α β : Type}
    (oa : OracleComp (TableSpec ι S Resp) α)
    (ob : α → OracleComp (TableSpec ι S Resp) β) :
    interp τ (oa >>= ob) = interp τ oa >>= fun a => interp τ (ob a) := by
  rw [interp_unfold, simulateQ_bind, StateT.run_bind, run_eq_map_interp,
    bind_map_left, map_bind]
  exact bind_congr fun a => (interp_unfold τ (ob a)).symm

private theorem interp_map (τ : (ι → S) → Resp) {α β : Type} (f : α → β)
    (oa : OracleComp (TableSpec ι S Resp) α) :
    interp τ (f <$> oa) = f <$> interp τ oa := by
  rw [map_eq_bind_clean, interp_bind, map_eq_bind_clean_prob]
  refine bind_congr fun a => ?_
  simp only [Function.comp_apply, interp_pure]

private theorem ecount_pure (τ : (ι → S) → Resp) {α : Type} (a : α) :
    ecount τ (pure a : OracleComp (TableSpec ι S Resp) α) = 0 := by
  simp [ecount]

private theorem ecount_bind (τ : (ι → S) → Resp) {α β : Type}
    (oa : OracleComp (TableSpec ι S Resp) α)
    (ob : α → OracleComp (TableSpec ι S Resp) β) :
    ecount τ (oa >>= ob) = ecount τ oa +
      ∫⁻ r, r ∂𝒟[(fun a => ecount τ (ob a)) <$> interp τ oa] := by
  rw [ecount, expectedSimulatedQueryCount_bind, run_eq_map_interp]
  congr 1
  simp only [map_map_clean_prob, Function.comp_def, ecount]

private theorem lintegral_id_map_const {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) :
    ∫⁻ r, r ∂𝒟[(fun _ => c) <$> mx] = c := by
  let _ : MeasurableSpace α := ⊤
  let _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [map_eq_bind_clean_prob,
    lintegral_evalDist_bind_of_discrete _ _ (g := fun n : ℝ≥0∞ => n)
      measurable_id]
  simp only [Function.comp_apply, evalDist_pure, MeasureTheory.lintegral_dirac]
  rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

private theorem ecount_map (τ : (ι → S) → Resp) {α β : Type} (f : α → β)
    (oa : OracleComp (TableSpec ι S Resp) α) :
    ecount τ (f <$> oa) = ecount τ oa := by
  rw [map_eq_bind_clean, ecount_bind,
    show (fun a => ecount τ ((pure ∘ f) a)) = fun _ => (0 : ℝ≥0∞) from
      funext fun a => ecount_pure τ (f a),
    lintegral_id_map_const, add_zero]

private theorem interp_queryTable (τ : (ι → S) → Resp) (c : ι → S) :
    interp τ (queryTable c) = pure (τ c) := by
  show Prod.fst <$> (simulateQ handler (queryTable c)).run τ = pure (τ c)
  rw [queryTable, simulateQ_spec_query]
  show Prod.fst <$> (pure (τ c, τ) : ProbComp (Resp × ((ι → S) → Resp)))
      = pure (τ c)
  rw [map_pure]

private theorem ecount_queryTable (τ : (ι → S) → Resp) (c : ι → S) :
    ecount τ (queryTable c) = 1 := by
  rw [ecount, queryTable, expectedSimulatedQueryCount_query]
  simp [charged]

private theorem interp_queryInl (τ : (ι → S) → Resp) (n : ℕ) :
    interp τ (liftM ((TableSpec ι S Resp).query (Sum.inl n))) = $[0..n] := by
  show Prod.fst <$> (simulateQ handler
      (liftM ((TableSpec ι S Resp).query (Sum.inl n)))).run τ = $[0..n]
  rw [simulateQ_spec_query]
  show Prod.fst <$> ((fun i => (i, τ)) <$> $[0..n]) = $[0..n]
  rw [map_map_clean_prob]
  exact map_id_clean_prob _

private theorem ecount_queryInl (τ : (ι → S) → Resp) (n : ℕ) :
    ecount τ (liftM ((TableSpec ι S Resp).query (Sum.inl n))) = 0 := by
  rw [ecount, expectedSimulatedQueryCount_query]
  simp [charged]

private theorem liftProb_pure {α : Type} (a : α) :
    (liftProb (pure a : ProbComp α) : OracleComp (TableSpec ι S Resp) α) = pure a := by
  simp [liftProb]

private theorem liftProb_bind {α β : Type} (mx : ProbComp α)
    (f : α → ProbComp β) :
    (liftProb (mx >>= f) : OracleComp (TableSpec ι S Resp) β) =
      liftProb mx >>= fun a => liftProb (f a) := by
  simp [liftProb, simulateQ_bind]

private theorem liftProb_query (n : ℕ) :
    (liftProb (liftM (unifSpec.query n)) :
      OracleComp (TableSpec ι S Resp) (Fin (n + 1))) =
        liftM ((TableSpec ι S Resp).query (Sum.inl n)) := by
  rw [liftProb, simulateQ_spec_query]

private theorem uniformFin_eq_query (n : ℕ) :
    ($[0..n] : ProbComp (Fin (n + 1))) = liftM (unifSpec.query n) := rfl

private theorem liftProb_bind_query_clean {α : Type} (n : ℕ)
    (k : Fin (n + 1) → ProbComp α) :
    liftProb (liftM (unifSpec.query n) >>= k)
      = liftM ((TableSpec ι S Resp).query (Sum.inl n)) >>=
        fun i => liftProb (k i) :=
  (liftProb_bind _ _).trans
    (congrArg (· >>= fun i => liftProb (k i)) (liftProb_query n))

private theorem interp_liftProb_query (τ : (ι → S) → Resp) (n : ℕ) :
    interp τ (liftProb (liftM (unifSpec.query n))) = $[0..n] := by
  rw [liftProb_query, interp_queryInl]

private theorem ecount_liftProb_query (τ : (ι → S) → Resp) (n : ℕ) :
    ecount τ (liftProb (liftM (unifSpec.query n))) = 0 := by
  rw [liftProb_query, ecount_queryInl]

private theorem interp_liftProb (τ : (ι → S) → Resp) {α : Type}
    (mx : ProbComp α) : interp τ (liftProb mx) = mx :=
  OracleComp.inductionOn
    (C := fun mx => ∀ τ : (ι → S) → Resp, interp τ (liftProb mx) = mx)
    (fun a τ => by rw [liftProb_pure, interp_pure])
    (fun n k ih τ => by
      rw [liftProb_bind, interp_bind, interp_liftProb_query,
        uniformFin_eq_query]
      exact bind_congr fun i => ih i τ)
    mx τ

private theorem ecount_liftProb (τ : (ι → S) → Resp) {α : Type}
    (mx : ProbComp α) : ecount τ (liftProb mx) = 0 :=
  OracleComp.inductionOn
    (C := fun mx => ∀ τ : (ι → S) → Resp, ecount τ (liftProb mx) = 0)
    (fun a τ => by rw [liftProb_pure, ecount_pure])
    (fun n k ih τ => by
      rw [liftProb_bind, ecount_bind, ecount_liftProb_query,
        interp_liftProb_query,
        show (fun i => ecount τ (liftProb (k i))) = fun _ => (0 : ℝ≥0∞) from
          funext fun i => ih i τ,
        lintegral_id_map_const, add_zero])
    mx τ

private theorem draws_cons_eq (V : (ι → S) → Resp → Bool) (c₀ : ι → S) (j : ι)
    (r : ℕ) (x : S) (xs : List S) :
    draws V c₀ j (r + 1) (x :: xs) =
      liftProb $[0..xs.length] >>= fun i =>
        queryTable (Function.update c₀ j ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))) >>=
          fun resp =>
            draws V c₀ j
              (if V (Function.update c₀ j ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))) resp
                then r else r + 1)
              ((x :: xs).eraseIdx i) >>= fun rest =>
            pure (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt), resp) :: rest) := by
  rw [draws]

private theorem interp_draws (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (c₀ : ι → S) (j : ι) :
    ∀ (n r : ℕ) (pool : List S), pool.length = n →
      interp τ (draws V c₀ j r pool) =
        (fun d => d.map fun y => (y, τ (Function.update c₀ j y))) <$>
          ProbComp.drawUntil
            (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y))) r pool := by
  intro n
  induction n with
  | zero =>
      intro r pool hpool
      obtain rfl : pool = [] := List.length_eq_zero_iff.mp hpool
      cases r <;> simp [draws, interp_pure]
  | succ n ih =>
      intro r pool hpool
      cases r with
      | zero => simp [draws, interp_pure]
      | succ r =>
          obtain ⟨x, xs, rfl⟩ : ∃ x xs, pool = x :: xs := by
            cases pool with
            | nil => simp at hpool
            | cons x xs => exact ⟨x, xs, rfl⟩
          rw [draws_cons_eq, interp_bind, interp_liftProb,
            ProbComp.drawUntil_cons, map_bind]
          refine bind_congr fun i => ?_
          have hi : (i : ℕ) < (x :: xs).length := by simpa using i.isLt
          have hlen : ((x :: xs).eraseIdx i).length = n := by
            rw [List.length_eraseIdx_of_lt hi]
            simp only [List.length_cons] at hpool ⊢
            omega
          rw [interp_bind, interp_queryTable]
          simp only [pure_bind]
          rw [interp_bind, ih _ _ hlen]
          simp only [interp_pure]
          simp [map_eq_bind_clean_prob, map_map_clean_prob, bind_map_left]


private theorem lintegral_uniform_length_cons {n : ℕ} (y : Fin (n + 1) → S) (f : Fin (n + 1) → ℝ≥0∞)
    (g : Fin (n + 1) → ProbComp (List S))
    (hf : ∀ i, f i = 1 + ∫⁻ m, (m : ℝ≥0∞) ∂𝒟[List.length <$> g i]) :
    ∫⁻ r, r ∂𝒟[f <$> $[0..n]] =
      ∫⁻ m, (m : ℝ≥0∞) ∂𝒟[List.length <$>
        ($[0..n] >>= fun i => (fun z => y i :: z) <$> g i)] := by
  rw [map_bind]
  let _ : MeasurableSpace (Fin (n + 1)) := ⊤
  let _ : DiscreteMeasurableSpace (Fin (n + 1)) := ⟨fun _ => trivial⟩
  rw [map_eq_bind_clean_prob,
    lintegral_evalDist_bind_of_discrete _ _
      (g := fun n : ℝ≥0∞ => n) measurable_id,
    lintegral_evalDist_bind_of_discrete _ _
      (g := fun m : ℕ => (m : ℝ≥0∞)) Measurable.of_discrete]
  refine lintegral_congr fun i => ?_
  rw [Function.comp_apply, evalDist_pure, MeasureTheory.lintegral_dirac,
    hf i, ProbComp.lintegral_evalDist_length_cons_map, add_comm]



private theorem ecount_query_draws_cons (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (c₀ : ι → S) (j : ι) (r : ℕ) (x : S) (xs : List S)
    (i : Fin (xs.length + 1)) :
    ecount τ (queryTable
        (Function.update c₀ j ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))) >>=
      fun resp =>
        draws V c₀ j
          (if V (Function.update c₀ j
              ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))) resp
            then r else r + 1)
          ((x :: xs).eraseIdx i) >>= fun rest =>
        pure (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt), resp) :: rest))
    = 1 + ecount τ (draws V c₀ j
          (if V (Function.update c₀ j
              ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))
              (τ (Function.update c₀ j
                ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))))
            then r else r + 1)
          ((x :: xs).eraseIdx i) >>= fun rest =>
        pure (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt),
          τ (Function.update c₀ j
            ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))) :: rest)) := by
  rw [ecount_bind, ecount_queryTable, interp_queryTable, map_pure,
    evalDist_pure, MeasureTheory.lintegral_dirac]


private theorem probe_hlen {n : ℕ} (x : S) (xs : List S)
    (hpool : (x :: xs).length = n + 1) (i : Fin (xs.length + 1)) :
    ((x :: xs).eraseIdx i).length = n := by
  have hi : (i : ℕ) < (x :: xs).length := i.isLt
  rw [List.length_eraseIdx_of_lt hi, hpool]
  exact Nat.add_sub_cancel n 1

private theorem probe_ecount_pure_cons (τ : (ι → S) → Resp)
    (c₀ : ι → S) (j : ι) (x : S) (xs : List S) (i : Fin (xs.length + 1)) :
    (fun rest => ecount τ (pure
        (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt),
          τ (Function.update c₀ j
            ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))) :: rest))) =
        fun _ => (0 : ℝ≥0∞) :=
  funext fun rest => ecount_pure τ _

private theorem ecount_draws_cons_pure (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (c₀ : ι → S) (j : ι) (n r : ℕ) (x : S) (xs : List S)
    (hpool : (x :: xs).length = n + 1)
    (ih : ∀ (r : ℕ) (pool : List S), pool.length = n →
      ecount τ (draws V c₀ j r pool) =
        ∫⁻ m, (m : ℝ≥0∞) ∂𝒟[List.length <$>
          ProbComp.drawUntil
            (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y))) r pool])
    (i : Fin (xs.length + 1)) :
    ecount τ (draws V c₀ j
          (if V (Function.update c₀ j
              ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))
              (τ (Function.update c₀ j
                ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))))
            then r else r + 1)
          ((x :: xs).eraseIdx i) >>= fun rest =>
        pure (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt),
          τ (Function.update c₀ j
            ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))) :: rest))
    = ∫⁻ m, (m : ℝ≥0∞) ∂𝒟[List.length <$>
        ProbComp.drawUntil
          (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y)))
          (if V (Function.update c₀ j
              ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))
              (τ (Function.update c₀ j
                ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))))
            then r else r + 1)
          ((x :: xs).eraseIdx i)] := by
  have hi : (i : ℕ) < (x :: xs).length := i.isLt
  have hlen : ((x :: xs).eraseIdx i).length = n := by
    rw [List.length_eraseIdx_of_lt hi, List.length_cons] at hpool ⊢
    omega
  rw [ecount_bind, ih _ _ hlen,
    show (fun rest => ecount τ (pure
        (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt),
          τ (Function.update c₀ j
            ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))) :: rest))) =
        fun _ => (0 : ℝ≥0∞) from
      funext fun rest => ecount_pure τ _,
    lintegral_id_map_const, add_zero]

private theorem ecount_draws_cons_pure (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (c₀ : ι → S) (j : ι) (n r : ℕ) (x : S) (xs : List S)
    (hpool : (x :: xs).length = n + 1)
    (ih : ∀ (r : ℕ) (pool : List S), pool.length = n →
      ecount τ (draws V c₀ j r pool) =
        ∫⁻ m, (m : ℝ≥0∞) ∂𝒟[List.length <$>
          ProbComp.drawUntil
            (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y))) r pool])
    (i : Fin (xs.length + 1)) :
    ecount τ (draws V c₀ j
          (if V (Function.update c₀ j
              ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))
              (τ (Function.update c₀ j
                ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))))
            then r else r + 1)
          ((x :: xs).eraseIdx i) >>= fun rest =>
        pure (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt),
          τ (Function.update c₀ j
            ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))) :: rest))
    = ∫⁻ m, (m : ℝ≥0∞) ∂𝒟[List.length <$>
        ProbComp.drawUntil
          (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y)))
          (if V (Function.update c₀ j
              ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))
              (τ (Function.update c₀ j
                ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))))
            then r else r + 1)
          ((x :: xs).eraseIdx i)] := by
  have hi : (i : ℕ) < (x :: xs).length := i.isLt
  have hlen : ((x :: xs).eraseIdx i).length = n := by
    rw [List.length_eraseIdx_of_lt hi, List.length_cons] at hpool ⊢
    omega
  rw [ecount_bind, ih _ _ hlen,
    show (fun rest => ecount τ (pure
        (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt),
          τ (Function.update c₀ j
            ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))) :: rest))) =
        fun _ => (0 : ℝ≥0∞) from
      funext fun rest => ecount_pure τ _,
    lintegral_id_map_const, add_zero]

private theorem probe_step (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (c₀ : ι → S) (j : ι) (n r : ℕ) (x : S) (xs : List S)
    (hpool : (x :: xs).length = n + 1)
    (ih : ∀ (r : ℕ) (pool : List S), pool.length = n →
      ecount τ (draws V c₀ j r pool) =
        ∫⁻ m, (m : ℝ≥0∞) ∂𝒟[List.length <$>
          ProbComp.drawUntil
            (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y))) r pool])
    (i : Fin (xs.length + 1)) :
    ecount τ (queryTable
        (Function.update c₀ j ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))) >>=
      fun resp =>
        draws V c₀ j
          (if V (Function.update c₀ j
              ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))) resp
            then r else r + 1)
          ((x :: xs).eraseIdx i) >>= fun rest =>
        pure (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt), resp) :: rest))
    = 1 + ∫⁻ m, (m : ℝ≥0∞) ∂𝒟[List.length <$>
        ProbComp.drawUntil
          (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y)))
          (if V (Function.update c₀ j
              ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))
              (τ (Function.update c₀ j
                ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))))
            then r else r + 1)
          ((x :: xs).eraseIdx i)] := by
  have hi : (i : ℕ) < (x :: xs).length := i.isLt
  have hlen : ((x :: xs).eraseIdx i).length = n := by
    rw [List.length_eraseIdx_of_lt hi, List.length_cons] at hpool ⊢
    omega
  rw [ecount_bind, ecount_queryTable, interp_queryTable, map_pure,
    evalDist_pure, MeasureTheory.lintegral_dirac, ecount_bind, ih _ _ hlen,
    show (fun rest => ecount τ (pure
        (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt),
          τ (Function.update c₀ j
            ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))) :: rest))) =
        fun _ => (0 : ℝ≥0∞) from
      funext fun rest => ecount_pure τ _,
    lintegral_id_map_const, add_zero]

private theorem ecount_draws (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (c₀ : ι → S) (j : ι) :
    ∀ (n r : ℕ) (pool : List S), pool.length = n →
      ecount τ (draws V c₀ j r pool) =
        ∫⁻ m, (m : ℝ≥0∞) ∂𝒟[List.length <$>
          ProbComp.drawUntil
            (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y))) r pool] := by
  intro n
  induction n with
  | zero =>
      intro r pool hpool
      obtain rfl : pool = [] := List.length_eq_zero_iff.mp hpool
      cases r <;> rw [draws, ecount_pure, ProbComp.drawUntil_nil, map_pure,
        evalDist_pure, MeasureTheory.lintegral_dirac, List.length_nil,
        Nat.cast_zero]
  | succ n ih =>
      intro r pool hpool
      cases r with
      | zero =>
          rw [draws, ecount_pure, ProbComp.drawUntil_zero, map_pure,
            evalDist_pure, MeasureTheory.lintegral_dirac, List.length_nil,
            Nat.cast_zero]
      | succ r =>
          obtain ⟨x, xs, rfl⟩ : ∃ x xs, pool = x :: xs := by
            cases pool with
            | nil => exact (Nat.succ_ne_zero n hpool.symm).elim
            | cons x xs => exact ⟨x, xs, rfl⟩
          rw [draws_cons_eq, ecount_bind, ecount_liftProb, interp_liftProb,
            zero_add]
          have hstep : ∀ i : Fin (xs.length + 1),
              ecount τ (queryTable
                  (Function.update c₀ j ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))) >>=
                fun resp =>
                  draws V c₀ j
                    (if V (Function.update c₀ j
                        ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))) resp
                      then r else r + 1)
                    ((x :: xs).eraseIdx i) >>= fun rest =>
                  pure (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt), resp) :: rest))
              = 1 + ∫⁻ m, (m : ℝ≥0∞) ∂𝒟[List.length <$>
                  ProbComp.drawUntil
                    (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y)))
                    (if V (Function.update c₀ j
                        ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))
                        (τ (Function.update c₀ j
                          ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))))
                      then r else r + 1)
                    ((x :: xs).eraseIdx i)] := by
            intro i
            exact (ecount_query_draws_cons τ V c₀ j r x xs i).trans
              (congrArg (fun z => 1 + z)
                (ecount_draws_cons_pure τ V c₀ j n r x xs hpool ih i))
          rw [ProbComp.drawUntil_cons]
          exact lintegral_uniform_length_cons _ _ _ hstep

private theorem draws_support (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (c₀ : ι → S) (j : ι) (r : ℕ) (pool : List S) (hpool : pool.Nodup)
    {pairs : List (S × Resp)} (h : pairs ∈ support (interp τ (draws V c₀ j r pool))) :
    (pairs.map Prod.fst).Nodup ∧
    (∀ p ∈ pairs, p.2 = τ (Function.update c₀ j p.1) ∧ p.1 ∈ pool) ∧
    (pairs.filter fun p => V (Function.update c₀ j p.1) p.2).length =
      min r (pool.countP fun y =>
        V (Function.update c₀ j y) (τ (Function.update c₀ j y))) := by
  rw [interp_draws τ V c₀ j pool.length r pool rfl, support_map] at h
  obtain ⟨d, hd, rfl⟩ := h
  have hcount := ProbComp.countP_of_mem_support_drawUntil
    (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y)))
    pool.length r pool rfl d hd
  refine ⟨?_, ?_, ?_⟩
  · simpa [Function.comp_def] using ProbComp.nodup_of_mem_support_drawUntil
      (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y)))
      pool.length r pool rfl hpool d hd
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    exact ⟨rfl, ProbComp.mem_of_mem_support_drawUntil
      (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y)))
      pool.length r pool rfl d hd y hy⟩
  · have hfilter : ((d.map fun y => (y, τ (Function.update c₀ j y))).filter
        fun p => V (Function.update c₀ j p.1) p.2).length =
        d.countP (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y))) := by
      rw [List.countP_eq_length_filter, List.filter_map]
      simp [Function.comp_def]
    rw [hfilter, hcount]

private theorem countP_altPool_eq_hitSet (τ : (ι → S) → Resp)
    (V : (ι → S) → Resp → Bool) (c₀ : ι → S) (j : ι) :
    (altPool c₀ j).countP (fun y =>
        V (Function.update c₀ j y) (τ (Function.update c₀ j y))) =
      (hitSet (fun c => V c (τ c)) c₀ j).card := by
  exact countP_altPool (fun c => V c (τ c)) c₀ j


private theorem ecount_coordSeq (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (k : ℕ) (c₀ : ι → S) :
    ∀ (L : List ι) (acc : ι → List (S × Resp)),
      ecount τ (coordSeq V k c₀ L acc) =
        (L.map fun j => ecount τ (draws V c₀ j (k - 1) (altPool c₀ j))).sum := by
  intro L
  induction L with
  | nil => intro acc; simp [coordSeq, ecount_pure]
  | cons j js ih =>
      intro acc
      rw [coordSeq, ecount_bind]
      simp only [ih, List.map_cons, List.sum_cons]
      rw [lintegral_id_map_const]

private theorem support_coordSeq (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (k : ℕ) (c₀ : ι → S) :
    ∀ (L : List ι) (acc : ι → List (S × Resp))
      {d : ι → List (S × Resp)},
      d ∈ support (interp τ (coordSeq V k c₀ L acc)) →
      (∀ j ∈ L, d j ∈ support (interp τ (draws V c₀ j (k - 1) (altPool c₀ j)))) ∧
      (∀ j ∉ L, d j = acc j) := by
  intro L
  induction L with
  | nil =>
      intro acc d hd
      simp only [coordSeq, interp_pure, support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact ⟨fun j hj => absurd hj (by simp), fun j _ => rfl⟩
  | cons j js ih =>
      intro acc d hd
      rw [coordSeq, interp_bind, mem_support_bind_iff] at hd
      obtain ⟨pairs, hpairs, hd⟩ := hd
      obtain ⟨hjs, hnot⟩ := ih (Function.update acc j pairs) hd
      constructor
      · intro j' hj'
        by_cases hj'j : j' = j
        · rw [hj'j]
          by_cases hjj : j ∈ js
          · exact hjs j hjj
          · have : d j = pairs := by
              have h := hnot j hjj
              rwa [Function.update_self] at h
            rw [this]
            exact hpairs
        · exact hjs j' ((List.mem_cons.mp hj').resolve_left hj'j)
      · intro j' hj'
        have hj'j : j' ≠ j := fun h => hj' (h.symm ▸ by simp)
        have hj'js : j' ∉ js := fun h => hj' (List.mem_cons_of_mem j h)
        have h := hnot j' hj'js
        rwa [Function.update_of_ne hj'j] at h

private theorem transcriptsAns_good (τ : (ι → S) → Resp)
    (V : (ι → S) → Resp → Bool) (k : ℕ) (c₀ : ι → S)
    (hacc : V c₀ (τ c₀) = true) {d : ι → List (S × Resp)}
    (hd : d ∈ support (interp τ
      (coordSeq V k c₀ Finset.univ.toList (fun _ => []))))
    (hsucc : ∀ j, ((d j).filter fun p =>
      V (Function.update c₀ j p.1) p.2).length = k - 1) :
    CoordinateWise.IsCoordSpecialSoundTranscripts V k
      (transcriptsAns V c₀ (τ c₀) d) := by
  classical
  set R : ι → Finset S := fun j =>
    (((d j).filter fun p => V (Function.update c₀ j p.1) p.2).map Prod.fst).toFinset
    with hR
  have hdj : ∀ j, d j ∈ support (interp τ (draws V c₀ j (k - 1) (altPool c₀ j))) :=
    fun j => (support_coordSeq τ V k c₀ Finset.univ.toList (fun _ => []) hd).1 j
      (Finset.mem_toList.mpr (Finset.mem_univ j))
  have hRcard : ∀ j, (R j).card = k - 1 := by
    intro j
    obtain ⟨hnodup, hresp, -⟩ := draws_support τ V c₀ j (k - 1) (altPool c₀ j) (nodup_altPool c₀ j) (hdj j)
    have hfiltermap : ((d j).filter fun p =>
          V (Function.update c₀ j p.1) p.2).map Prod.fst =
        ((d j).map Prod.fst).filter (fun y =>
          V (Function.update c₀ j y) (τ (Function.update c₀ j y))) := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun p hp => ?_
      simp only [Function.comp_apply]
      rw [(hresp p hp).1]
    have hnodup' : (((d j).filter fun p =>
        V (Function.update c₀ j p.1) p.2).map Prod.fst).Nodup := by
      rw [hfiltermap]
      exact hnodup.filter _
    rw [hR]
    simp only []
    rw [List.toFinset_card_of_nodup hnodup', List.length_map, hsucc j]
  have hRnot : ∀ j, c₀ j ∉ R j := by
    intro j hj
    obtain ⟨-, hresp, -⟩ := draws_support τ V c₀ j (k - 1) (altPool c₀ j) (nodup_altPool c₀ j) (hdj j)
    simp only [hR, List.mem_toFinset, List.mem_map, List.mem_filter] at hj
    obtain ⟨p, ⟨hp, -⟩, hp1⟩ := hj
    have hmem := (hresp p hp).2
    rw [mem_altPool] at hmem
    exact hmem hp1
  have himage : (transcriptsAns V c₀ (τ c₀) d).image Prod.fst =
      CoordinateWise.coordFamily c₀ R := by
    ext c
    simp only [transcriptsAns, Finset.mem_image, Finset.mem_insert,
      Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, List.mem_map,
      List.mem_filter, true_and, CoordinateWise.mem_coordFamily]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases hp with rfl | ⟨j, p, ⟨hp, haccp⟩, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨j, p.1, ?_, rfl⟩
        simp only [hR, List.mem_toFinset, List.mem_map, List.mem_filter]
        exact ⟨p, ⟨hp, haccp⟩, rfl⟩
    · rintro (h | ⟨j, u, hu, h⟩)
      · exact ⟨(c₀, τ c₀), Or.inl rfl, h.symm⟩
      · simp only [hR, List.mem_toFinset, List.mem_map, List.mem_filter] at hu
        obtain ⟨p, ⟨hp, haccp⟩, rfl⟩ := hu
        exact ⟨(Function.update c₀ j p.1, p.2),
          Or.inr ⟨j, p, ⟨hp, haccp⟩, rfl⟩, h.symm⟩
  constructor
  · intro p hp
    simp only [transcriptsAns, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, List.mem_toFinset, List.mem_map, List.mem_filter,
      true_and] at hp
    rcases hp with rfl | ⟨j, q, ⟨-, haccq⟩, rfl⟩
    · exact hacc
    · exact haccq
  · rw [himage]
    exact CoordinateWise.isCoordSpecialSound_coordFamily hRnot hRcard


private theorem goodSet_iff (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (k : ℕ) (c₀ : ι → S) (hacc : V c₀ (τ c₀) = true) :
    c₀ ∈ goodSet k (fun c => V c (τ c)) ↔
      ∀ j, k - 1 ≤ (hitSet (fun c => V c (τ c)) c₀ j).card := by
  simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j
    have hcol := h.2 j
    have hcard := card_hitSet_succ (ρ := fun c => V c (τ c)) hacc j
    omega
  · intro h
    refine ⟨hacc, fun j => ?_⟩
    have hcard := card_hitSet_succ (ρ := fun c => V c (τ c)) hacc j
    have hj := h j
    omega

private theorem program_interp_eq
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel)
    (k : ℕ) (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit)
    (x : Stmt) (pc : Commit) (τ : (ι → S) → Resp) :
    interp τ (program σ k ext x pc) =
      ($ᵗ (ι → S)) >>= fun c₀ =>
        if σ.verify x pc c₀ (τ c₀) then
          interp τ (coordSeq (σ.verify x pc) k c₀ Finset.univ.toList (fun _ => [])) >>=
            fun d =>
              if ∀ j, ((d j).filter fun p =>
                  σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1 then
                some <$> ext x pc (transcriptsAns (σ.verify x pc) c₀ (τ c₀) d)
              else pure none
        else pure none := by
  rw [program, interp_bind, interp_liftProb]
  refine bind_congr fun c₀ => ?_
  rw [interp_bind, interp_queryTable]
  simp only [pure_bind]
  by_cases hacc : σ.verify x pc c₀ (τ c₀) = true
  · rw [if_pos hacc, if_pos hacc, interp_bind]
    refine bind_congr fun d => ?_
    by_cases hsucc : ∀ j, ((d j).filter fun p =>
        σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1
    · rw [if_pos hsucc, if_pos hsucc, interp_map, interp_liftProb]
    · rw [if_neg hsucc, if_neg hsucc, interp_pure]
  · have hacc' : ¬ (σ.verify x pc c₀ (τ c₀) = true) := hacc
    rw [if_neg hacc', if_neg hacc', interp_pure]

private theorem prEvent_program_fixed
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel)
    (k : ℕ) (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit)
    (x : Stmt) (hss : σ.CoordSpeciallySoundAt k ext x) (pc : Commit)
    (τ : (ι → S) → Resp) :
    Pr{let r ← interp τ (program σ k ext x pc)}[Extracted rel x r] =
      ((goodSet k (fun c => σ.verify x pc c (τ c))).card : ℝ≥0∞) /
        Fintype.card (ι → S) := by
  classical
  let _ : MeasurableSpace (ι → S) := ⊤
  let _ : DiscreteMeasurableSpace (ι → S) := ⟨fun _ => trivial⟩
  have hrest : ∀ c₀ : ι → S,
      Pr{let r ← (if σ.verify x pc c₀ (τ c₀) then
          interp τ (coordSeq (σ.verify x pc) k c₀ Finset.univ.toList (fun _ => [])) >>=
            fun d =>
              if ∀ j, ((d j).filter fun p =>
                  σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1 then
                some <$> ext x pc (transcriptsAns (σ.verify x pc) c₀ (τ c₀) d)
              else pure none
        else pure none)}[Extracted rel x r] =
        if c₀ ∈ goodSet k (fun c => σ.verify x pc c (τ c)) then 1 else 0 := by
    intro c₀
    by_cases hacc : σ.verify x pc c₀ (τ c₀) = true
    · rw [if_pos hacc]
      by_cases hgood : c₀ ∈ goodSet k (fun c => σ.verify x pc c (τ c))
      · rw [if_pos hgood]
        refine prEvent_eq_one_of_forall_mem_support _ _ fun r hr => ?_
        rw [mem_support_bind_iff] at hr
        obtain ⟨d, hd, hr⟩ := hr
        have hsucc : ∀ j, ((d j).filter fun p =>
            σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1 := by
          intro j
          have hdj := (support_coordSeq τ (σ.verify x pc) k c₀
            Finset.univ.toList (fun _ => []) hd).1 j
            (Finset.mem_toList.mpr (Finset.mem_univ j))
          obtain ⟨-, -, hfilter⟩ := draws_support τ (σ.verify x pc) c₀ j
            (k - 1) (altPool c₀ j) (nodup_altPool c₀ j) hdj
          rw [hfilter, countP_altPool_eq_hitSet]
          have hge := (goodSet_iff τ (σ.verify x pc) k c₀ hacc).mp hgood j
          omega
        rw [if_pos hsucc, support_map] at hr
        obtain ⟨w, hw, rfl⟩ := hr
        exact ⟨w, rfl, hss pc _ (transcriptsAns_good τ (σ.verify x pc) k c₀
          hacc hd hsucc) w hw⟩
      · rw [if_neg hgood]
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr => ?_
        rw [mem_support_bind_iff] at hr
        obtain ⟨d, hd, hr⟩ := hr
        have hnotsucc : ¬ ∀ j, ((d j).filter fun p =>
            σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1 := by
          intro hsucc
          apply hgood
          rw [goodSet_iff τ (σ.verify x pc) k c₀ hacc]
          intro j
          have hdj := (support_coordSeq τ (σ.verify x pc) k c₀
            Finset.univ.toList (fun _ => []) hd).1 j
            (Finset.mem_toList.mpr (Finset.mem_univ j))
          obtain ⟨-, -, hfilter⟩ := draws_support τ (σ.verify x pc) c₀ j
            (k - 1) (altPool c₀ j) (nodup_altPool c₀ j) hdj
          rw [hsucc j, countP_altPool_eq_hitSet] at hfilter
          omega
        rw [if_neg hnotsucc, support_pure, Set.mem_singleton_iff] at hr
        subst hr
        simp [Extracted]
    · have hgood : c₀ ∉ goodSet k (fun c => σ.verify x pc c (τ c)) := by
        simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => hacc h.1
      rw [if_neg hacc, if_neg hgood]
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr => ?_
      rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp [Extracted]
  rw [program_interp_eq, prEvent_bind_eq_lintegral_of_discrete]
  simp only [hrest]
  have hunif := SampleableType.prEvent_uniformSample
    (p := fun c₀ : ι → S => c₀ ∈ goodSet k (fun c => σ.verify x pc c (τ c)))
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hunif
  have hbind := prEvent_bind_eq_lintegral_of_discrete ($ᵗ (ι → S))
    (fun c₀ => pure c₀)
    (fun c₀ => c₀ ∈ goodSet k (fun c => σ.verify x pc c (τ c)))
  simp only [bind_pure] at hbind
  rw [← hunif, hbind]
  refine lintegral_congr fun c₀ => ?_
  by_cases hgood : c₀ ∈ goodSet k (fun c => σ.verify x pc c (τ c)) <;>
    simp [hgood]

private theorem ecount_program_fixed
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel)
    (k : ℕ) (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit)
    (x : Stmt) (pc : Commit) (τ : (ι → S) → Resp) :
    ecount τ (program σ k ext x pc) =
      ∫⁻ n, n ∂𝒟[((fun c₀ => ite (σ.verify x pc c₀ (τ c₀) = true)
          (1 + (∑ j, ecount τ (draws (σ.verify x pc) c₀ j (k - 1) (altPool c₀ j)))) 1)
        <$> ($ᵗ (ι → S)))] := by
  rw [program, ecount_bind, ecount_liftProb, interp_liftProb, zero_add]
  refine congrArg (fun f => ∫⁻ r, r ∂𝒟[f <$> ($ᵗ (ι → S))]) (funext fun c₀ => ?_)
  rw [ecount_bind, ecount_queryTable, interp_queryTable]
  simp only [map_pure, Function.comp_apply]
  rw [show (∫⁻ r, r ∂𝒟[(pure (ecount τ
        (if σ.verify x pc c₀ (τ c₀) then
          coordSeq (σ.verify x pc) k c₀ Finset.univ.toList (fun _ => []) >>= fun d =>
            if ∀ j, ((d j).filter fun p =>
                σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1 then
              some <$> liftProb (ext x pc (transcriptsAns (σ.verify x pc) c₀ (τ c₀) d))
            else pure none
        else pure none)) : ProbComp ℝ≥0∞)]) =
      ecount τ (if σ.verify x pc c₀ (τ c₀) then
          coordSeq (σ.verify x pc) k c₀ Finset.univ.toList (fun _ => []) >>= fun d =>
            if ∀ j, ((d j).filter fun p =>
                σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1 then
              some <$> liftProb (ext x pc (transcriptsAns (σ.verify x pc) c₀ (τ c₀) d))
            else pure none
        else pure none) from by simp]
  by_cases hacc : σ.verify x pc c₀ (τ c₀) = true
  · rw [if_pos hacc, if_pos hacc, ecount_bind, ecount_coordSeq]
    have hsum : (Finset.univ.toList.map fun j =>
        ecount τ (draws (σ.verify x pc) c₀ j (k - 1) (altPool c₀ j))).sum =
        ∑ j, ecount τ (draws (σ.verify x pc) c₀ j (k - 1) (altPool c₀ j)) := by
      simp
    rw [hsum]
    have hzero : ∫⁻ r, r ∂𝒟[(fun d => ecount τ
        (if ∀ j, ((d j).filter fun p =>
            σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1 then
          some <$> liftProb (ext x pc (transcriptsAns (σ.verify x pc) c₀ (τ c₀) d))
        else pure none)) <$>
        interp τ (coordSeq (σ.verify x pc) k c₀ Finset.univ.toList (fun _ => []))] = 0 := by
      have : (fun d => ecount τ
          (if ∀ j, ((d j).filter fun p =>
              σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1 then
            some <$> liftProb (ext x pc (transcriptsAns (σ.verify x pc) c₀ (τ c₀) d))
          else pure none)) = fun _ => 0 := by
        funext d
        by_cases hsucc : ∀ j, ((d j).filter fun p =>
            σ.verify x pc (Function.update c₀ j p.1) p.2).length = k - 1
        · rw [if_pos hsucc, ecount_map, ecount_liftProb]
        · rw [if_neg hsucc, ecount_pure]
      rw [this, lintegral_id_map_const]
    rw [hzero, add_zero]
  · rw [if_neg hacc, if_neg hacc, ecount_pure, add_zero]

private theorem ecount_draws_negHypergeom (τ : (ι → S) → Resp)
    (V : (ι → S) → Resp → Bool) (k : ℕ) (c₀ : ι → S) (j : ι) :
    ecount τ (draws V c₀ j (k - 1) (altPool c₀ j)) =
      NegHypergeom.expectedDraws (Fintype.card S - 1)
        (hitSet (fun c => V c (τ c)) c₀ j).card (k - 1) := by
  rw [ecount_draws τ V c₀ j (altPool c₀ j).length (k - 1) (altPool c₀ j) rfl,
    ProbComp.lintegral_evalDist_length_drawUntil _ _ _ _ rfl, length_altPool,
    countP_altPool_eq_hitSet]


private theorem cost_coordExtractOp_eq
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel)
    (k : ℕ) (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit)
    (x : Stmt) (pc : Commit) (P : ProbComp ((ι → S) → Resp)) :
    ∫⁻ n, (n : ℝ≥0∞) ∂𝒟[Prod.snd <$> σ.coordExtractOp k ext x pc P] =
      ∫⁻ n, n ∂𝒟[(fun τ => ecount τ (program σ k ext x pc)) <$> P] := by
  classical
  let _ : MeasurableSpace ((ι → S) → Resp) := ⊤
  let _ : DiscreteMeasurableSpace ((ι → S) → Resp) := ⟨fun _ => trivial⟩
  have hmap : ∫⁻ n, n ∂𝒟[(fun τ => ecount τ (program σ k ext x pc)) <$> P] =
      ∫⁻ τ, ecount τ (program σ k ext x pc) ∂𝒟[P] := by
    rw [map_eq_bind_clean_prob,
      lintegral_evalDist_bind_of_discrete _ _ (g := fun n : ℝ≥0∞ => n) measurable_id]
    refine lintegral_congr fun τ => ?_
    simp only [Function.comp_apply, evalDist_pure,
      MeasureTheory.lintegral_dirac]
  rw [hmap]
  let _ : MeasurableSpace (Option (((ι → S) → Resp) × Finset (ι → S)) × ℕ) := ⊤
  let _ : DiscreteMeasurableSpace (Option (((ι → S) → Resp) × Finset (ι → S)) × ℕ) :=
    ⟨fun _ => trivial⟩
  let _ : MeasurableSpace Wit := ⊤
  let _ : MeasurableSpace (Option Wit × ℕ) := ⊤
  have hbranch : ∀ r : Option (((ι → S) → Resp) × Finset (ι → S)) × ℕ,
      𝒟[Prod.snd <$> (match r.1 with
          | none => (pure (none, r.2) : ProbComp (Option Wit × ℕ))
          | some (τ, X) => (fun w => (some w, r.2)) <$> ext x pc (transcripts τ X))]
        = 𝒟[(pure r.2 : ProbComp ℕ)] := by
    intro r
    match hr : r.1 with
    | none => rw [map_pure]
    | some p =>
        rw [show (Prod.snd <$> ((fun w => (some w, r.2)) <$> ext x pc (transcripts p.1 p.2)))
            = ((fun _ => r.2) <$> ext x pc (transcripts p.1 p.2) : ProbComp ℕ) from
              map_map_clean_prob .. ,
          _root_.evalDist_map_const, evalDist_apply_univ_eq_one, one_smul, evalDist_pure]
  have hlaw : 𝒟[Prod.snd <$> σ.coordExtractOp k ext x pc P]
      = 𝒟[Prod.snd <$> coordForkOpT (σ.verify x pc) k P] := by
    rw [coordExtractOp, map_bind, map_eq_bind_clean_prob (f := Prod.snd)
        (mx := coordForkOpT (σ.verify x pc) k P),
      evalDist_bind_of_discrete, evalDist_bind_of_discrete]
    exact congrArg (Measure.bind _) (funext fun r =>
      (hbranch r).trans (congrArg (fun mx => 𝒟[mx]) (map_pure ..).symm))
  rw [hlaw, coordForkOpT, map_bind,
    lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  refine lintegral_congr fun τ => ?_
  have hinner : (∫⁻ n, (n : ℝ≥0∞) ∂𝒟[Prod.snd <$>
        (coordForkOp k (fun c => σ.verify x pc c (τ c)) >>= fun r =>
          pure (r.1.map fun X => (τ, X), r.2))]) =
      ∫⁻ n, (n : ℝ≥0∞) ∂𝒟[Prod.snd <$>
        coordForkOp k (fun c => σ.verify x pc c (τ c))] := by
    rw [map_bind, map_eq_bind_clean_prob]
    refine congrArg (fun mx => ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂𝒟[mx])
      (bind_congr fun r => ?_)
    simp only [Function.comp_apply, map_pure]
  let _ : MeasurableSpace (ι → S) := ⊤
  let _ : DiscreteMeasurableSpace (ι → S) := ⟨fun _ => trivial⟩
  rw [hinner, coordForkOp, map_bind,
    lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
    ecount_program_fixed]
  rw [map_eq_bind_clean_prob,
    lintegral_evalDist_bind_of_discrete _ _ (g := fun n : ℝ≥0∞ => n) measurable_id]
  refine lintegral_congr fun c₀ => ?_
  simp only [Function.comp_apply, map_pure, evalDist_pure, lintegral_dirac]
  rw [lintegral_cost_coordForkOpAt]
  by_cases hacc : σ.verify x pc c₀ (τ c₀) = true
  · rw [if_pos hacc, if_pos hacc]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (ecount_draws_negHypergeom τ (σ.verify x pc) k c₀ j).symm
  · rw [if_neg hacc, if_neg hacc]

private theorem success_program_averaged
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel)
    (k : ℕ) (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit)
    (x : Stmt) (hss : σ.CoordSpeciallySoundAt k ext x) (pc : Commit)
    (P : ProbComp ((ι → S) → Resp)) :
    Pr{let r ← P >>= fun τ => interp τ (program σ k ext x pc)}[Extracted rel x r] =
      forkSuccOf k (acceptTable (σ.verify x pc) P) := by
  classical
  let _ : MeasurableSpace ((ι → S) → Resp) := ⊤
  let _ : DiscreteMeasurableSpace ((ι → S) → Resp) := ⟨fun _ => trivial⟩
  have hpr : Pr{let r ← P >>= fun τ => interp τ (program σ k ext x pc)}[Extracted rel x r] =
      ∫⁻ τ, Pr{let r ← interp τ (program σ k ext x pc)}[Extracted rel x r] ∂𝒟[P] :=
    prEvent_bind_eq_lintegral_of_discrete P
      (fun τ => interp τ (program σ k ext x pc)) (Extracted rel x)
  rw [hpr, forkSuccOf, acceptTable,
    lintegral_evalDist_map_of_discrete P
      (f := fun τ c => σ.verify x pc c (τ c))
      (g := fun ρ => ((goodSet k ρ).card : ℝ≥0∞) / Fintype.card (ι → S))]
  exact lintegral_congr fun τ => prEvent_program_fixed σ k ext x hss pc τ

private theorem ecount_draws_all_accept (τ : (ι → S) → Resp)
    (V : (ι → S) → Resp → Bool) (c₀ : ι → S) (j : ι)
    (hacc : ∀ y, V (Function.update c₀ j y) (τ (Function.update c₀ j y)) = true) :
    ∀ (n r : ℕ) (pool : List S), pool.length = n → r ≤ pool.length →
      ecount τ (draws V c₀ j r pool) = r := by
  intro n
  induction n with
  | zero =>
      intro r pool hpool hr
      obtain rfl : pool = [] := List.length_eq_zero_iff.mp hpool
      simp only [List.length_nil] at hr
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
      simp [draws, ecount_pure]
  | succ n ih =>
      intro r pool hpool hr
      cases r with
      | zero => simp [draws, ecount_pure]
      | succ r =>
          obtain ⟨x, xs, rfl⟩ : ∃ x xs, pool = x :: xs := by
            cases pool with
            | nil => exact (Nat.succ_ne_zero n hpool.symm).elim
            | cons x xs => exact ⟨x, xs, rfl⟩
          rw [draws_cons_eq, ecount_bind, ecount_liftProb, interp_liftProb,
            zero_add]
          have hstep : ∀ i : Fin (xs.length + 1),
              ecount τ (queryTable
                  (Function.update c₀ j ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))) >>=
                fun resp =>
                  draws V c₀ j
                    (if V (Function.update c₀ j
                        ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))) resp
                      then r else r + 1)
                    ((x :: xs).eraseIdx i) >>= fun rest =>
                  pure (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt), resp) :: rest))
              = (r : ℝ≥0∞) + 1 := by
            intro i
            have hi : (i : ℕ) < (x :: xs).length := by simpa using i.isLt
            have hlen : ((x :: xs).eraseIdx i).length = n := by
              rw [List.length_eraseIdx_of_lt hi]
              simp only [List.length_cons] at hpool ⊢
              omega
            have hr' : r ≤ ((x :: xs).eraseIdx i).length := by
              rw [hlen]
              simp only [List.length_cons] at hpool hr
              omega
            rw [ecount_bind, ecount_queryTable, interp_queryTable]
            simp only [map_pure, Function.comp_apply]
            rw [show (∫⁻ r, r ∂𝒟[(pure (ecount τ (draws V c₀ j
                    (if V (Function.update c₀ j
                        ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))
                        (τ (Function.update c₀ j
                          ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))))
                      then r else r + 1)
                    ((x :: xs).eraseIdx i) >>= fun rest =>
                  pure (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt),
                    τ (Function.update c₀ j
                      ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))) :: rest))) :
                  ProbComp ℝ≥0∞)]) =
                ecount τ (draws V c₀ j
                    (if V (Function.update c₀ j
                        ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))
                        (τ (Function.update c₀ j
                          ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt))))
                      then r else r + 1)
                    ((x :: xs).eraseIdx i) >>= fun rest =>
                  pure (((x :: xs)[(i : ℕ)]'(by simpa using i.isLt),
                    τ (Function.update c₀ j
                      ((x :: xs)[(i : ℕ)]'(by simpa using i.isLt)))) :: rest))
                from by rw [evalDist_pure, MeasureTheory.lintegral_dirac]]
            rw [if_pos (hacc _), ecount_bind, ih r _ hlen hr']
            simp [ecount_pure, lintegral_id_map_const, add_comm]
          simp only [hstep, lintegral_id_map_const]
          push_cast
          ring

private theorem ecount_program_const_accept
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel)
    (k : ℕ) (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit)
    (x : Stmt) (pc : Commit) (resp : Resp)
    (hacc : ∀ c, σ.verify x pc c resp = true) (hk : k ≤ Fintype.card S) :
    ecount (fun _ => resp) (program σ k ext x pc) =
      1 + (Fintype.card ι : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) := by
  rw [ecount_program_fixed]
  have hconst : (fun c₀ : ι → S =>
        if σ.verify x pc c₀ ((fun _ => resp) c₀) then
          1 + (∑ j, ecount (fun _ => resp)
            (draws (σ.verify x pc) c₀ j (k - 1) (altPool c₀ j)))
        else 1) =
      fun _ => (1 + (Fintype.card ι : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞)) := by
    funext c₀
    rw [if_pos (hacc c₀)]
    congr 1
    have hdraw : ∀ j, ecount (fun _ => resp)
        (draws (σ.verify x pc) c₀ j (k - 1) (altPool c₀ j)) = (k - 1 : ℕ) := by
      intro j
      refine ecount_draws_all_accept (fun _ => resp) (σ.verify x pc) c₀ j
        (fun y => hacc _) (altPool c₀ j).length (k - 1) (altPool c₀ j) rfl ?_
      rw [length_altPool]
      omega
    simp [hdraw, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, lintegral_id_map_const]

private theorem ecount_program_const_reject
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel)
    (k : ℕ) (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit)
    (x : Stmt) (pc : Commit) (resp : Resp)
    (hrej : ∀ c, σ.verify x pc c resp = false) :
    ecount (fun _ => resp) (program σ k ext x pc) = 1 := by
  rw [ecount_program_fixed]
  have hconst : (fun c₀ : ι → S =>
        if σ.verify x pc c₀ ((fun _ => resp) c₀) then
          1 + (∑ j, ecount (fun _ => resp)
            (draws (σ.verify x pc) c₀ j (k - 1) (altPool c₀ j)))
        else 1) = fun _ => (1 : ℝ≥0∞) := by
    funext c₀
    rw [if_neg (by simp [hrej c₀])]
  rw [hconst, lintegral_id_map_const]


/-- **CoordinateFork extractor cost is an oracle-query count.** Upstream
`SigmaProtocol.coordExtractOp` (Figure 11 of Fenzi–Moghaddas–Nguyen at
`μ = 1`) reports its table-lookup count as data, and its module doc states
verbatim that this count "is not an oracle-query count measured by
`VCVio/OracleComp/QueryTracking/`. Bridging the two is future work."
This theorem builds that bridge: there is an explicit oracle program over
public uniform randomness plus the response-table oracle
`(ι → S) →ₒ Resp` — sample the centre challenge, look it up, resample each
coordinate without replacement looking every drawn challenge up, hand the
accepting transcripts actually queried to the extractor — such that, for
every distribution `P` of response tables, with the table handler answering
lookups from the sampled table:

* its extraction-success probability, averaged over the table, is exactly
  `forkSuccOf k (acceptTable (σ.verify x pc) P)`, the upstream fork success
  probability, hence at least `ε - ℓ(k-1)/|S|` with no loss;
* its expected charged oracle-query count in the official QueryTracking
  sense (`expectedSimulatedQueryCount`, charging exactly the table
  lookups), averaged over the table, is *equal* to the expected reported
  lookup count of `coordExtractOp`, hence at most `1 + ℓ(k-1)`;
* the bound is sharp as an oracle-query count: a constant-accepting table
  with `2 ≤ k ≤ |S|` costs exactly `1 + ℓ(k-1)` expected queries, and a
  constant-rejecting table costs exactly `1`. -/
theorem result [Nonempty S]
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel)
    (k : ℕ) (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit)
    (x : Stmt) (hss : σ.CoordSpeciallySoundAt k ext x) (pc : Commit) :
    ∃ oa : OracleComp (unifSpec + ((ι → S) →ₒ Resp)) (Option Wit),
      ∀ P : ProbComp ((ι → S) → Resp),
        (Pr{let r ← P >>= fun τ => Prod.fst <$> (simulateQ handler oa).run τ}[Extracted rel x r] =
          forkSuccOf k (acceptTable (σ.verify x pc) P)) ∧
        (acceptRatio (acceptTable (σ.verify x pc) P)
            - (Fintype.card ι : ℝ≥0∞) * (k - 1 : ℕ) / Fintype.card S ≤
          Pr{let r ← P >>= fun τ => Prod.fst <$> (simulateQ handler oa).run τ}[Extracted rel x r]) ∧
        (∫⁻ n, n ∂𝒟[(fun τ => expectedSimulatedQueryCount handler charged oa τ) <$> P] =
          ∫⁻ n, (n : ℝ≥0∞) ∂𝒟[Prod.snd <$> σ.coordExtractOp k ext x pc P]) ∧
        (∫⁻ n, n ∂𝒟[(fun τ => expectedSimulatedQueryCount handler charged oa τ) <$> P] ≤
          1 + (Fintype.card ι : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞)) ∧
        (∀ resp : Resp, (∀ c, σ.verify x pc c resp = true) →
          2 ≤ k → k ≤ Fintype.card S →
          ∫⁻ n, n ∂𝒟[(fun τ => expectedSimulatedQueryCount handler charged oa τ) <$>
              (pure (fun _ => resp) : ProbComp ((ι → S) → Resp))] =
            1 + (Fintype.card ι : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞)) ∧
        (∀ resp : Resp, (∀ c, σ.verify x pc c resp = false) →
          ∫⁻ n, n ∂𝒟[(fun τ => expectedSimulatedQueryCount handler charged oa τ) <$>
              (pure (fun _ => resp) : ProbComp ((ι → S) → Resp))] = 1) := by
  refine ⟨program σ k ext x pc, fun P => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact success_program_averaged σ k ext x hss pc P
  · have hsucc : Pr{let r ← P >>= fun τ => Prod.fst <$> (simulateQ handler (program σ k ext x pc)).run τ}[Extracted rel x r] =
        forkSuccOf k (acceptTable (σ.verify x pc) P) :=
      success_program_averaged σ k ext x hss pc P
    rw [hsucc]
    have h := sub_div_le_prEvent_goodTranscripts_coordForkOpT (σ.verify x pc) k P
    rwa [prEvent_goodTranscripts_coordForkOpT, prEvent_isSome_coordForkOpT] at h
  · exact (cost_coordExtractOp_eq σ k ext x pc P).symm
  · have hcost : ∫⁻ n, n ∂𝒟[(fun τ =>
        expectedSimulatedQueryCount handler charged (program σ k ext x pc) τ) <$> P] =
        ∫⁻ n, (n : ℝ≥0∞) ∂𝒟[Prod.snd <$> σ.coordExtractOp k ext x pc P] :=
      (cost_coordExtractOp_eq σ k ext x pc P).symm
    rw [hcost]
    exact lintegral_cost_coordExtractOp_le σ k ext x pc P
  · intro resp hacc _ hk
    simp only [map_pure, evalDist_pure, lintegral_dirac]
    exact ecount_program_const_accept σ k ext x pc resp hacc hk
  · intro resp hrej
    simp only [map_pure, evalDist_pure, lintegral_dirac]
    exact ecount_program_const_reject σ k ext x pc resp hrej














#print axioms map_eq_bind_clean
#print axioms map_eq_bind_clean_prob
#print axioms map_map_clean
#print axioms map_map_clean_prob
#print axioms map_id_clean_prob
#print axioms interp_pure
#print axioms fst_map_clean
#print axioms interp_unfold
#print axioms run_eq_map_interp
#print axioms interp_bind
#print axioms interp_map
#print axioms ecount_pure
#print axioms ecount_bind
#print axioms lintegral_id_map_const
#print axioms ecount_map
#print axioms interp_queryTable
#print axioms ecount_queryTable
#print axioms interp_queryInl
#print axioms ecount_queryInl
#print axioms liftProb_pure
#print axioms liftProb_bind
#print axioms liftProb_query
#print axioms uniformFin_eq_query
#print axioms interp_liftProb_query
#print axioms ecount_liftProb_query
#print axioms interp_liftProb
#print axioms ecount_liftProb
#print axioms draws_cons_eq
#print axioms interp_draws
#print axioms ProbComp.lintegral_evalDist_length_cons_map
#print axioms lintegral_id_evalDist_map_bind
#print axioms probe_hlen
#print axioms probe_ecount_pure_cons
#print axioms ecount_draws_cons_pure
#print axioms ecount_draws
#print axioms draws_support
#print axioms countP_altPool_eq_hitSet
#print axioms ecount_coordSeq
#print axioms support_coordSeq
#print axioms transcriptsAns_good
#print axioms goodSet_iff
#print axioms program_interp_eq
#print axioms prEvent_program_fixed
#print axioms ecount_program_fixed
#print axioms ecount_draws_negHypergeom
#print axioms cost_coordExtractOp_eq
#print axioms success_program_averaged
#print axioms ecount_draws_all_accept
#print axioms ecount_program_const_accept
#print axioms ecount_program_const_reject
#print axioms result

end Contribution
