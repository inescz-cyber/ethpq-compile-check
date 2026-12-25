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

private theorem interp_pure (τ : (ι → S) → Resp) {α : Type} (a : α) :
    interp τ (pure a : OracleComp (TableSpec ι S Resp) α) = pure a := by
  simp [interp]

private theorem run_eq_map_interp (τ : (ι → S) → Resp) {α : Type}
    (oa : OracleComp (TableSpec ι S Resp) α) :
    (simulateQ handler oa).run τ = (fun a => (a, τ)) <$> interp τ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [interp]
  | query_bind t k ih =>
      cases t with
      | inl n =>
          have hrun : (simulateQ handler
                (liftM ((TableSpec ι S Resp).query (Sum.inl n)) >>= k)).run τ
              = $[0..n] >>= fun i => (simulateQ handler (k i)).run τ := by
            rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
            simp [handler, bind_map_left]
          rw [hrun]
          simp only [ih]
          rw [interp, hrun]
          simp [map_bind, bind_map_left, Functor.map_map, ih]
      | inr c =>
          have hrun : (simulateQ handler
                (liftM ((TableSpec ι S Resp).query (Sum.inr c)) >>= k)).run τ
              = (simulateQ handler (k (τ c))).run τ := by
            rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
            simp [handler]
          rw [hrun, ih]
          rw [interp, hrun, ih]
          simp [Functor.map_map]

private theorem interp_bind (τ : (ι → S) → Resp) {α β : Type}
    (oa : OracleComp (TableSpec ι S Resp) α)
    (ob : α → OracleComp (TableSpec ι S Resp) β) :
    interp τ (oa >>= ob) = interp τ oa >>= fun a => interp τ (ob a) := by
  rw [interp, simulateQ_bind, StateT.run_bind, run_eq_map_interp]
  simp [map_bind, bind_map_left, interp, run_eq_map_interp, Functor.map_map]

private theorem interp_map (τ : (ι → S) → Resp) {α β : Type} (f : α → β)
    (oa : OracleComp (TableSpec ι S Resp) α) :
    interp τ (f <$> oa) = f <$> interp τ oa := by
  rw [map_eq_bind_pure_comp, interp_bind]
  simp [interp_pure, map_eq_bind_pure_comp]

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
  simp only [Functor.map_map, Function.comp_def, ecount]

private theorem lintegral_id_map_const {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) :
    ∫⁻ r, r ∂𝒟[(fun _ => c) <$> mx] = c := by
  rw [evalDist_map_const, evalDist_apply_univ_eq_one, one_smul]
  simp

private theorem ecount_map (τ : (ι → S) → Resp) {α β : Type} (f : α → β)
    (oa : OracleComp (TableSpec ι S Resp) α) :
    ecount τ (f <$> oa) = ecount τ oa := by
  rw [map_eq_bind_pure_comp, ecount_bind]
  simp [ecount_pure, lintegral_id_map_const]

private theorem interp_queryTable (τ : (ι → S) → Resp) (c : ι → S) :
    interp τ (queryTable c) = pure (τ c) := by
  simp [interp, queryTable, handler]

private theorem ecount_queryTable (τ : (ι → S) → Resp) (c : ι → S) :
    ecount τ (queryTable c) = 1 := by
  rw [ecount, queryTable, expectedSimulatedQueryCount_query]
  simp [charged]

private theorem interp_queryInl (τ : (ι → S) → Resp) (n : ℕ) :
    interp τ (liftM ((TableSpec ι S Resp).query (Sum.inl n))) = $[0..n] := by
  simp [interp, handler]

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

private theorem interp_liftProb (τ : (ι → S) → Resp) {α : Type}
    (mx : ProbComp α) : interp τ (liftProb mx) = mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [liftProb_pure, interp_pure]
  | query_bind n k ih =>
      have hq : liftProb (liftM (unifSpec.query n) >>= k)
          = liftM ((TableSpec ι S Resp).query (Sum.inl n)) >>=
            fun i => liftProb (k i) := by
        rw [liftProb_bind]
        congr 1
        simp [liftProb]
      rw [hq, interp_bind, interp_queryInl]
      exact bind_congr fun i => ih i

private theorem ecount_liftProb (τ : (ι → S) → Resp) {α : Type}
    (mx : ProbComp α) : ecount τ (liftProb mx) = 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [liftProb_pure, ecount_pure]
  | query_bind n k ih =>
      have hq : liftProb (liftM (unifSpec.query n) >>= k)
          = liftM ((TableSpec ι S Resp).query (Sum.inl n)) >>=
            fun i => liftProb (k i) := by
        rw [liftProb_bind]
        congr 1
        simp [liftProb]
      rw [hq, ecount_bind, ecount_queryInl, interp_queryInl]
      simp [ih, lintegral_id_map_const]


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
          rw [interp_bind, ih _ _ hlen, interp_pure]
          simp [map_eq_bind_pure_comp, Functor.map_map]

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
      cases r <;> simp [draws, ecount_pure]
  | succ n ih =>
      intro r pool hpool
      cases r with
      | zero => simp [draws, ecount_pure]
      | succ r =>
          obtain ⟨x, xs, rfl⟩ : ∃ x xs, pool = x :: xs := by
            cases pool with
            | nil => simp at hpool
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
            have hi : (i : ℕ) < (x :: xs).length := by simpa using i.isLt
            have hlen : ((x :: xs).eraseIdx i).length = n := by
              rw [List.length_eraseIdx_of_lt hi]
              simp only [List.length_cons] at hpool ⊢
              omega
            rw [ecount_bind, ecount_queryTable, interp_queryTable]
            simp only [map_pure, Function.comp_apply]
            rw [show (∫⁻ r, r ∂𝒟[(pure
                  (ecount τ (draws V c₀ j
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
                from by simp]
            rw [ecount_bind, ih _ _ hlen]
            simp [ecount_pure, lintegral_id_map_const]
          simp only [hstep]
          rw [ProbComp.drawUntil_cons, map_bind, lintegral_id_evalDist_map_bind]
          refine congrArg (fun f => ∫⁻ r, r ∂𝒟[f <$> $[0..xs.length]]) (funext fun i => ?_)
          rw [ProbComp.lintegral_evalDist_length_cons_map, add_comm]

private theorem draws_support (τ : (ι → S) → Resp) (V : (ι → S) → Resp → Bool)
    (c₀ : ι → S) (j : ι) (r : ℕ) (pool : List S)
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
  · simpa using ProbComp.nodup_of_mem_support_drawUntil
      (fun y => V (Function.update c₀ j y) (τ (Function.update c₀ j y)))
      pool.length r pool rfl d hd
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
  simp [altPool, hitSet, List.countP_eq_length_filter]


theorem result : True := trivial

end Contribution
