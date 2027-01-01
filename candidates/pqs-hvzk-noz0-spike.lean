import VCVio.CryptoFoundations.IdenSchemeWithAbort
import VCVio.OracleComp.Constructions.SampleableType.Measure

-- SPIKE ONLY (1 Jan 2027 malam, lane Zetsu): statement elaboration +
-- canonical-size measurement for the HVZK-grinding-without-z0 reserve.
-- Proof is `sorry` on purpose: this file is NOT a submission bundle and
-- must never be submitted as-is. Definitions accB/grind/advOf/runOf follow
-- the merged #6055 bundle shape (prior art #5867/#6055).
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

/-- Exact HVZK grinding price WITHOUT a universally rejecting response.
With default response `d` arbitrary, the price is
`(∑ i < n, b^i) * (a / |Chal| + acc) + b^n * pdef`, where `a`/`b` are the
accepting / non-accepting simulator masses, `acc` is the joint
accidental-verify mass (accepting transcript, wrong challenge, default
response verifies) and `pdef` is the default-response verify mass on the
fallback commitment. Under the old rejecting hypothesis the formula
collapses to the #6055 price; when `a = 1` and `acc > 0` the old
`1 / |Chal|` cap is exceeded, so `acc`/`pdef` are necessary parameters. -/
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
  sorry

end Contribution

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
#print axioms Contribution.result
