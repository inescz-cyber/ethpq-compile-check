import VCVio.CryptoFoundations.MerkleTree.Instability

namespace Contribution

open ENNReal OracleSpec OracleComp BinaryTree InductiveMerkleTree MerkleTreeExtractability

theorem result :
    (∀ (Query Address Y : Type) [DecidableEq Query] [DecidableEq Address]
        [DecidableEq Y] [Fintype Y] [Nonempty Y]
        [UniformAnswerMeasure (Query →ₒ Y)]
        (model : NodeQueryModel Query Address Y) {s : Skeleton}
        (addressKey : SkeletonInternalIndex s → Address)
        (leaf root : Y) (idx : SkeletonLeafIndex s)
        (proof : List.Vector Y idx.depth) (t : ℕ),
      QueryCache.flip
          {cache | (∀ q₁ q₂ : Query, ∀ y : Y,
              cache q₁ = some y → cache q₂ = some y →
              model.view.address q₁ = model.view.address q₂ →
              model.view.input q₁ = model.view.input q₂) ∧
            ∃ log, LogRepresentsCache log cache ∧
              OpeningDisagrees model addressKey log leaf root idx proof}
          (acceptingCaches model addressKey leaf root idx proof) t ≤
        (idx.depth : ℝ≥0∞) / Fintype.card Y ∧
      (Function.Injective addressKey →
        QueryCache.flip
            {cache | (∀ q₁ q₂ : Query, ∀ y : Y,
                cache q₁ = some y → cache q₂ = some y →
                model.view.address q₁ = model.view.address q₂ →
                model.view.input q₁ = model.view.input q₂) ∧
              ∃ log, LogRepresentsCache log cache ∧
                OpeningDisagrees model addressKey log leaf root idx proof}
            (acceptingCaches model addressKey leaf root idx proof) t =
          if 1 ≤ idx.depth ∧ idx.depth ≤ t then
            1 / (Fintype.card Y : ℝ≥0∞) else 0)) ∧
    ∃ (model : NodeQueryModel ((Bool × Bool) × Bool) Unit Bool)
      (addressKey : SkeletonInternalIndex (.internal .leaf .leaf) → Unit)
      (leaf root : Bool)
      (proof : List.Vector Bool
        (SkeletonLeafIndex.ofLeft (right := .leaf) .ofLeaf).depth)
      (cache : (((Bool × Bool) × Bool) →ₒ Bool).QueryCache)
      (log : (((Bool × Bool) × Bool) →ₒ Bool).QueryLog),
      (∀ q₁ q₂ : (Bool × Bool) × Bool, ∀ y : Bool,
          cache q₁ = some y → cache q₂ = some y →
          model.view.address q₁ = model.view.address q₂ →
          model.view.input q₁ = model.view.input q₂) ∧
      CacheHasCollision cache ∧
      LogRepresentsCache log cache ∧
      OpeningDisagrees model addressKey log leaf root
        (.ofLeft .ofLeaf) proof ∧
      cache ∉ nonExtractingCaches model addressKey leaf root
        (.ofLeft .ofLeaf) proof := by
  sorry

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
