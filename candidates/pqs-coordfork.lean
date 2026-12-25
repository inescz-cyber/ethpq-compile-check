import VCVio.CryptoFoundations.CoordinateFork.Extraction
import VCVio.OracleComp.QueryTracking.ExpectedQueryCount
import Mathlib.Tactic

namespace Contribution

open OracleComp OracleSpec SigmaProtocol MeasureTheory
open scoped ENNReal

#check @Fintype.mPi
#check @OracleComp.simulateQ
#check @QueryImpl
#check @OracleComp.simulateQ_pure
#check @OracleComp.simulateQ_bind
#check @OracleComp.simulateQ_spec_query
#check @OracleComp.inductionOn
#check @prEvent_bind_eq_lintegral_of_discrete
#check @lintegral_evalDist_bind_of_discrete
#check @lintegral_id_evalDist_map_bind
#check @lintegral_id_evalDist_map_zero
#check @evalDist_bind_of_discrete
#check @SampleableType.prEvent_uniformSample
#check @OracleComp.acceptRatio
#check @OracleComp.forkSuccOf
#check @OracleComp.GoodTranscripts
#check @OracleComp.goodSet
#check @OracleComp.hitSet
#check @OracleComp.card_hitSet_succ
#check @SigmaProtocol.CoordSpeciallySoundAt
#check @OracleComp.altPool
#check @OracleComp.length_altPool
#check @ProbComp.countP_of_mem_support_drawUntil
#check @ProbComp.lintegral_evalDist_length_drawUntil
#check @OracleComp.expectedSimulatedQueryCount_bind
#check @StateT.run_bind
#check @Sum.isRight

variable {Stmt Wit Commit PrvState Resp ι S : Type} {rel : Stmt → Wit → Bool}
variable [DecidableEq ι] [Fintype ι] [DecidableEq S] [Fintype S] [DecidableEq Resp]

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

private def ecount (τ : (ι → S) → Resp) {α : Type}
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

/-- All coordinates, sequentially. -/
private def coordSeq (V : (ι → S) → Resp → Bool) (k : ℕ) (c₀ : ι → S) :
    List ι → OracleComp (TableSpec ι S Resp) (List (ι × List (S × Resp)))
  | [] => pure []
  | j :: js => do
      let pairs ← draws V c₀ j (k - 1) (altPool c₀ j)
      let rest ← coordSeq V k c₀ js
      pure ((j, pairs) :: rest)

/-- Accepting transcripts read off the answers actually queried. -/
private def transcriptsAns (V : (ι → S) → Resp → Bool) (c₀ : ι → S)
    (resp₀ : Resp) (seq : List (ι × List (S × Resp))) :
    Finset ((ι → S) × Resp) :=
  insert (c₀, resp₀) (seq.toFinset.biUnion fun jp =>
    ((jp.2.filter fun p => V (Function.update c₀ jp.1 p.1) p.2).map
      fun p => (Function.update c₀ jp.1 p.1, p.2)).toFinset)

/-- The Figure 11 extractor as an oracle program over public randomness plus
the response-table oracle. -/
private def program
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel)
    (k : ℕ) (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit)
    (x : Stmt) (pc : Commit) :
    OracleComp (TableSpec ι S Resp) (Option Wit) := do
  let c₀ ← liftProb ($ᵗ (ι → S))
  let resp₀ ← queryTable c₀
  if σ.verify x pc c₀ resp₀ then do
    let seq ← coordSeq (σ.verify x pc) k c₀ Finset.univ.toList
    if ∀ jp ∈ seq,
        (jp.2.filter fun p =>
          σ.verify x pc (Function.update c₀ jp.1 p.1) p.2).length = k - 1 then
      some <$> liftProb (ext x pc (transcriptsAns (σ.verify x pc) c₀ resp₀ seq))
    else pure none
  else pure none

theorem result : True := trivial

end Contribution
