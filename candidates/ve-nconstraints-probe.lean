import Spec.Verifier.Bus
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open LeanVM.Protocol.Verifier
open LeanVM.Parameters

namespace Aux

/-- `zipWith` against a list truncated to `n` sees only the first `n`
entries of the other list. -/
theorem zipWith_take_right {α β γ : Type} (f : α → β → γ) (n : Nat)
    (a : List α) (b : List β) :
    List.zipWith f (a.take n) b = List.zipWith f (a.take n) (b.take n) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    cases a with
    | nil => rfl
    | cons x a =>
      cases b with
      | nil => rfl
      | cons y b =>
        simp only [List.take_succ_cons, List.zipWith_cons_cons]
        rw [ih]

/-- `dot` against a list truncated to `n` sees only the first `n` entries
of the other list: excess entries are ignored, as `zipWith` ignores them. -/
theorem dot_take_right (n : Nat) (a b : List E) :
    dot (a.take n) b = dot (a.take n) (b.take n) := by
  unfold dot
  rw [zipWith_take_right]

/-- The constraint count is exactly the zero-row probe length; no
invariant ties it to the length at any other row. -/
theorem probe_def (t : Table) :
    t.nConstraints = (t.constraints (List.replicate t.width 0)).length :=
  rfl

/-- If the zero-row probe is empty, the table's constraint summand in
`tableTerms` is `0` at every row, every cursor and every powers list:
constraints that only appear on nonzero rows are invisible. -/
theorem invisible_of_probe_empty (t : Table) (row powers : List E)
    (cursor : Nat)
    (h : t.constraints (List.replicate t.width 0) = []) :
    dot ((powers.drop cursor).take t.nConstraints) (t.constraints row)
      = 0 := by
  have hn : t.nConstraints = 0 := by
    unfold Table.nConstraints
    rw [h]
    rfl
  rw [hn]
  simp [dot]

/-- In general only the first `nConstraints` (probe-many) constraints of
any row can enter the summand: constraints past the probe count are
invisible at every row, cursor and powers list. -/
theorem summand_take_probe (t : Table) (row powers : List E)
    (cursor : Nat) :
    dot ((powers.drop cursor).take t.nConstraints) (t.constraints row)
      = dot ((powers.drop cursor).take t.nConstraints)
          ((t.constraints row).take t.nConstraints) :=
  dot_take_right t.nConstraints (powers.drop cursor) (t.constraints row)

/-- Sharpness, under-probe direction: a table exists whose probe count
is `0` while a nonzero row carries a constraint, and that constraint
contributes `0` to the summand for every powers list and cursor. -/
theorem exists_under_probe :
    ∃ (t : Table) (row : List E), t.nConstraints = 0
      ∧ t.constraints row ≠ []
      ∧ ∀ (powers : List E) (cursor : Nat),
          dot ((powers.drop cursor).take t.nConstraints)
            (t.constraints row) = 0 := by
  refine ⟨⟨0, [], {}, fun r => if r = [] then [] else [1]⟩, [0], ?_, ?_, ?_⟩
  · rfl
  · simp
  · intro powers cursor
    unfold Table.nConstraints Table.width
    simp [dot]

/-- Sharpness, over-probe direction: a table exists whose probe count
is `2` while a nonzero row carries no constraint at all, so the cursor
in `tableTerms` still advances by `2` and two constraint powers are
reserved for constraints that row does not have. -/
theorem exists_over_probe :
    ∃ (t : Table) (row : List E), t.nConstraints = 2
      ∧ t.constraints row = [] := by
  refine ⟨⟨0, [], {}, fun r => if r = [] then [1, 1] else []⟩, [0], ?_, ?_⟩
  · rfl
  · simp

/-- Deployed anchor, without projecting over `tables`: the one deployed
table with constraints, JUMP, has exactly two at every row, so its
probe count agrees with every row. The other five deployed tables use
the constant empty constraint function, covered by
`invisible_of_probe_empty` with an empty row constraint list. -/
theorem jump_length (row : List E) : (jumpConstraints row).length = 2 := by
  simp [jumpConstraints]

end Aux

namespace Contribution

theorem result :
    (∀ t : LeanVM.Protocol.Verifier.Table,
      t.nConstraints
        = (t.constraints (List.replicate t.width 0)).length)
    ∧ (∀ (t : LeanVM.Protocol.Verifier.Table)
          (row powers : List LeanVM.Parameters.E) (cursor : Nat),
        t.constraints (List.replicate t.width 0) = [] →
        LeanVM.Protocol.Verifier.dot
            ((powers.drop cursor).take t.nConstraints)
            (t.constraints row) = 0)
    ∧ (∀ (t : LeanVM.Protocol.Verifier.Table)
          (row powers : List LeanVM.Parameters.E) (cursor : Nat),
        LeanVM.Protocol.Verifier.dot
            ((powers.drop cursor).take t.nConstraints)
            (t.constraints row)
          = LeanVM.Protocol.Verifier.dot
              ((powers.drop cursor).take t.nConstraints)
              ((t.constraints row).take t.nConstraints))
    ∧ (∃ (t : LeanVM.Protocol.Verifier.Table)
          (row : List LeanVM.Parameters.E), t.nConstraints = 0
        ∧ t.constraints row ≠ []
        ∧ ∀ (powers : List LeanVM.Parameters.E) (cursor : Nat),
            LeanVM.Protocol.Verifier.dot
                ((powers.drop cursor).take t.nConstraints)
                (t.constraints row) = 0)
    ∧ (∃ (t : LeanVM.Protocol.Verifier.Table)
          (row : List LeanVM.Parameters.E), t.nConstraints = 2
        ∧ t.constraints row = [])
    ∧ (∀ row : List LeanVM.Parameters.E,
        (LeanVM.Protocol.Verifier.jumpConstraints row).length = 2) := by
  exact ⟨Aux.probe_def, Aux.invisible_of_probe_empty,
    Aux.summand_take_probe, Aux.exists_under_probe,
    Aux.exists_over_probe, Aux.jump_length⟩

end Contribution

#print axioms Contribution.result

open Lean in
partial def canonSize : Expr → Nat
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
  let env ← getEnv
  match env.find? n.getId with
  | some info => logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
  | none => logError m!"not found {n.getId}"
#canon_size Contribution.result
