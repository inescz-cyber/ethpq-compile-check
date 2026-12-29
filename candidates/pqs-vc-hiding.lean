import VCVio.CryptoFoundations.VectorCommitment.Hiding

namespace Contribution

open OracleComp OracleSpec VectorCommitment MeasureTheory
open scoped ENNReal

/-- Sharpness witness only (lane A). -/
theorem resultA : ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∃ vc : VectorCommitment Unit (Fin (ℓ + 1)) Bool Unit (Fin (ℓ + 1) × Bool)
        (Option Bool) ℓ,
    ∃ simulator : HidingSimulator Unit (Fin (ℓ + 1)) Bool Unit (Option Bool) ℓ,
    ∃ adversary : TwoMessageHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit
        (Option Bool) ℓ,
      adversary.MakesAtMostQueries 1 ∧
      simulator.MakesAtMostQueries 1 ∧
      (∀ t q, vc.SimulationHidingWith simulator t q
        (if q < ℓ then (1 : ℝ≥0∞) / (2 * (ℓ + 1)) else 0)) ∧
      (∀ q, q < ℓ →
        ∃ adv : SimulationHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit
            (Option Bool) ℓ,
          adv.MakesAtMostQueries 0 ∧ adv.OpensExactly q ∧
          vc.simulationHidingAdvantage simulator adv =
            (1 : ℝ≥0∞) / (2 * (ℓ + 1))) ∧
      vc.twoMessageHidingAdvantage adversary = (ℓ : ℝ≥0∞) / (ℓ + 1) ∧
      vc.twoMessageHidingAdvantage adversary =
        2 * ∑ q ∈ Finset.range (ℓ + 1),
          (if q < ℓ then (1 : ℝ≥0∞) / (2 * (ℓ + 1)) else 0) := by
  sorry

/-- Sharpness witness plus lane C upper clause `q < ℓ`. -/
theorem resultB : ∀ ℓ : ℕ, 1 ≤ ℓ →
    (∀ (X Y Msg Cm Td Pf : Type) [DecidableEq X] [SampleableType Y]
        [DecidableEq Msg] (vc : VectorCommitment X Y Msg Cm Td Pf ℓ)
        {s t : ℕ} {ζ : ℕ → ℕ → ℝ≥0∞}, vc.SimulationHiding s ζ →
        ∀ adversary : TwoMessageHidingAdversary X Y Msg Cm Pf ℓ,
          adversary.MakesAtMostQueries t →
          vc.twoMessageHidingAdvantage adversary ≤
            2 * ∑ q ∈ Finset.range ℓ, ζ q t) ∧
    ∃ vc : VectorCommitment Unit (Fin (ℓ + 1)) Bool Unit (Fin (ℓ + 1) × Bool)
        (Option Bool) ℓ,
    ∃ simulator : HidingSimulator Unit (Fin (ℓ + 1)) Bool Unit (Option Bool) ℓ,
    ∃ adversary : TwoMessageHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit
        (Option Bool) ℓ,
      adversary.MakesAtMostQueries 1 ∧
      simulator.MakesAtMostQueries 1 ∧
      (∀ t q, vc.SimulationHidingWith simulator t q
        (if q < ℓ then (1 : ℝ≥0∞) / (2 * (ℓ + 1)) else 0)) ∧
      (∀ q, q < ℓ →
        ∃ adv : SimulationHidingAdversary Unit (Fin (ℓ + 1)) Bool Unit
            (Option Bool) ℓ,
          adv.MakesAtMostQueries 0 ∧ adv.OpensExactly q ∧
          vc.simulationHidingAdvantage simulator adv =
            (1 : ℝ≥0∞) / (2 * (ℓ + 1))) ∧
      vc.twoMessageHidingAdvantage adversary = (ℓ : ℝ≥0∞) / (ℓ + 1) ∧
      vc.twoMessageHidingAdvantage adversary =
        2 * ∑ q ∈ Finset.range (ℓ + 1),
          (if q < ℓ then (1 : ℝ≥0∞) / (2 * (ℓ + 1)) else 0) := by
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
#canon_size Contribution.resultA
#canon_size Contribution.resultB
#check @OracleComp.query
#check @ProbCompRuntime.rom_evalDist
#check @IsQueryBoundP
#check @OracleSpec.romImpl
#check @simulateQ
#check @evalDist
