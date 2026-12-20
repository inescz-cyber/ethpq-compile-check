import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.BitIndices
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring
open Finset Polynomial

theorem testOrig :
    (∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
      (D : Finset F) (k r : Nat), 1 ≤ k → 1 ≤ r →
      ∀ u : Fin (r + 1) → F → F,
        ((¬ ∃ S ⊆ D, S.card = k + 1 ∧ (∑ x ∈ S, (u 0) x * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0 ∧ ∀ i : Fin r, (∑ x ∈ S, (u i.succ) x * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0) ∧
          Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
            = D.card.choose (k + 1) * (Fintype.card F) ^ (r - 1))
        ↔ ((∀ S ∈ D.powersetCard (k + 1),
              ∃ i : Fin r, (∑ x ∈ S, (u i.succ) x * (∏ y ∈ S.erase x, (x - y))⁻¹) ≠ 0) ∧
          ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1),
            S ≠ T → ∀ c : Fin r → F,
              ¬ (((∑ x ∈ S, (u 0) x * (∏ y ∈ S.erase x, (x - y))⁻¹) + ∑ i, c i * (∑ x ∈ S, (u i.succ) x * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0) ∧ ((∑ x ∈ T, (u 0) x * (∏ y ∈ T.erase x, (x - y))⁻¹) + ∑ i, c i * (∑ x ∈ T, (u i.succ) x * (∏ y ∈ T.erase x, (x - y))⁻¹) = 0)))) ∧
    (∀ n k r : Nat, 1 ≤ k → 1 ≤ r → k + 1 ≤ n →
      ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (_ : Fintype F)
        (D : Finset F),
        D.card = n ∧
        ∃ u : Fin (r + 1) → F → F,
          (¬ ∃ S ⊆ D, S.card = k + 1 ∧ (∑ x ∈ S, (u 0) x * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0 ∧ ∀ i : Fin r, (∑ x ∈ S, (u i.succ) x * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0) ∧
          Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
            = n.choose (k + 1) * (Fintype.card F) ^ (r - 1) ∧
          ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1),
            S ≠ T → ∀ c : Fin r → F,
              ¬ (((∑ x ∈ S, (u 0) x * (∏ y ∈ S.erase x, (x - y))⁻¹) + ∑ i, c i * (∑ x ∈ S, (u i.succ) x * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0) ∧ ((∑ x ∈ T, (u 0) x * (∏ y ∈ T.erase x, (x - y))⁻¹) + ∑ i, c i * (∑ x ∈ T, (u i.succ) x * (∏ y ∈ T.erase x, (x - y))⁻¹) = 0))) := by sorry

theorem testZero :
    (∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
      (D : Finset F) (k r : Nat), 1 ≤ k → 1 ≤ r →
      ∀ u : Fin (r + 1) → F → F,
        ((¬ ∃ S ⊆ D, S.card = k + 1 ∧ 0 = 0 ∧ ∀ i : Fin r, 0 = 0) ∧
          Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
            = D.card.choose (k + 1) * (Fintype.card F) ^ (r - 1))
        ↔ ((∀ S ∈ D.powersetCard (k + 1),
              ∃ i : Fin r, 0 ≠ 0) ∧
          ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1),
            S ≠ T → ∀ c : Fin r → F,
              ¬ ((0 + ∑ i, c i * 0 = 0) ∧ (0 + ∑ i, c i * 0 = 0)))) ∧
    (∀ n k r : Nat, 1 ≤ k → 1 ≤ r → k + 1 ≤ n →
      ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (_ : Fintype F)
        (D : Finset F),
        D.card = n ∧
        ∃ u : Fin (r + 1) → F → F,
          (¬ ∃ S ⊆ D, S.card = k + 1 ∧ 0 = 0 ∧ ∀ i : Fin r, 0 = 0) ∧
          Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
            = n.choose (k + 1) * (Fintype.card F) ^ (r - 1) ∧
          ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1),
            S ≠ T → ∀ c : Fin r → F,
              ¬ ((0 + ∑ i, c i * 0 = 0) ∧ (0 + ∑ i, c i * 0 = 0))) := by sorry

theorem testComb :
    (∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
      (D : Finset F) (k r : Nat), 1 ≤ k → 1 ≤ r →
      ∀ u : Fin (r + 1) → F → F,
        ((¬ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ c : Fin r → F, (∑ x ∈ S, (u 0 x + ∑ i, c i * u i.succ x) * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0) ∧
          Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
            = D.card.choose (k + 1) * (Fintype.card F) ^ (r - 1))
        ↔ ((∀ S ∈ D.powersetCard (k + 1),
              ∃ i : Fin r, (∑ x ∈ S, (u i.succ) x * (∏ y ∈ S.erase x, (x - y))⁻¹) ≠ 0) ∧
          ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1),
            S ≠ T → ∀ c : Fin r → F,
              ¬ ((∑ x ∈ S, (u 0 x + ∑ i, c i * u i.succ x) * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0 ∧ (∑ x ∈ T, (u 0 x + ∑ i, c i * u i.succ x) * (∏ y ∈ T.erase x, (x - y))⁻¹) = 0))) ∧
    (∀ n k r : Nat, 1 ≤ k → 1 ≤ r → k + 1 ≤ n →
      ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (_ : Fintype F)
        (D : Finset F),
        D.card = n ∧
        ∃ u : Fin (r + 1) → F → F,
          (¬ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ c : Fin r → F, (∑ x ∈ S, (u 0 x + ∑ i, c i * u i.succ x) * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0) ∧
          Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
            = n.choose (k + 1) * (Fintype.card F) ^ (r - 1) ∧
          ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1),
            S ≠ T → ∀ c : Fin r → F,
              ¬ ((∑ x ∈ S, (u 0 x + ∑ i, c i * u i.succ x) * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0 ∧ (∑ x ∈ T, (u 0 x + ∑ i, c i * u i.succ x) * (∏ y ∈ T.erase x, (x - y))⁻¹) = 0)) := by sorry

theorem testDrop :
    (∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
      (D : Finset F) (k r : Nat), 1 ≤ k → 1 ≤ r →
      ∀ u : Fin (r + 1) → F → F,
        ((¬ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ c : Fin r → F, (∑ x ∈ S, (u 0 x + ∑ i, c i * u i.succ x) * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0) ∧
          Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
            = D.card.choose (k + 1) * (Fintype.card F) ^ (r - 1))
        ↔ ((∀ S ∈ D.powersetCard (k + 1),
              ∃ i : Fin r, (∑ x ∈ S, (u i.succ) x * (∏ y ∈ S.erase x, (x - y))⁻¹) ≠ 0) ∧
          ∀ S ∈ D.powersetCard (k + 1), ∀ T ∈ D.powersetCard (k + 1),
            S ≠ T → ∀ c : Fin r → F,
              ¬ ((∑ x ∈ S, (u 0 x + ∑ i, c i * u i.succ x) * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0 ∧ (∑ x ∈ T, (u 0 x + ∑ i, c i * u i.succ x) * (∏ y ∈ T.erase x, (x - y))⁻¹) = 0))) ∧
    (∀ n k r : Nat, 1 ≤ k → 1 ≤ r → k + 1 ≤ n →
      ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (_ : Fintype F)
        (D : Finset F),
        D.card = n ∧
        ∃ u : Fin (r + 1) → F → F,
          (¬ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ c : Fin r → F, (∑ x ∈ S, (u 0 x + ∑ i, c i * u i.succ x) * (∏ y ∈ S.erase x, (x - y))⁻¹) = 0) ∧
          Nat.card {c : Fin r → F // (∃ p : F[X], p.natDegree < k ∧ ∃ S ⊆ D, S.card = k + 1 ∧ ∀ x ∈ S, p.eval x = u 0 x + ∑ i, c i * u i.succ x)}
            = n.choose (k + 1) * (Fintype.card F) ^ (r - 1)) := by sorry

theorem testCoeffPlain : ∀ (F : Type) [Field F] [DecidableEq F] (S : Finset F) (k : Nat) (w : F → F),
    (Lagrange.interpolate S id w).coeff k = 0 := by sorry
theorem testInterpOnly : ∀ (F : Type) [Field F] [DecidableEq F] (S : Finset F) (w : F → F),
    Lagrange.interpolate S id w = 0 := by sorry
theorem testCoeffOnly : ∀ (F : Type) [Field F] (p : F[X]) (k : Nat),
    p.coeff k = 0 := by sorry

open Lean in
partial def canonSize : Expr -> Nat
  | .app f a => 7 + canonSize f + canonSize a
  | .lam _ t b _ => 10 + canonSize t + canonSize b
  | .forallE _ t b _ => 10 + canonSize t + canonSize b
  | .letE _ t v b _ => 8 + canonSize t + canonSize v + canonSize b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort l => 8
  | .lit (.natVal n) => (toString n).length
  | .lit (.strVal s) => s.length + 2
  | .proj n i e => 8 + n.toString.length + (toString i).length + canonSize e
  | .mdata _ e => canonSize e
  | _ => 4
open Lean Elab Command in
elab "#canon_size" n:ident : command => do
  let env <- getEnv
  match env.find? n.getId with
  | some info => logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
  | none => logError m!"not found {n.getId}"
#canon_size testOrig
#canon_size testZero
#canon_size testComb
#canon_size testDrop
#canon_size testCoeffPlain
#canon_size testInterpOnly
#canon_size testCoeffOnly
