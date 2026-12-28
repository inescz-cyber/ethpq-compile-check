import VCVio.OracleComp.QueryTracking.QueryBound.Partition

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# The maximum adaptive gap of class-partition query budgeting is `2n - 1`

Pinned VCVio `QueryBound.Partition` tracks, for a predicate `p` on query
indices, the worst-case number of queries whose index lies in `p`
(`IsQueryBoundP`), alongside the total query bound (`IsTotalQueryBound`).
For complementary classes `p` and `q`, class budgets add to a total budget.
PR #5388 exhibited a three-index program with least total bound `3` whose
complementary class budgets sum to at least `5`, and stated that the gap
example is a three-index program exhibiting the exact loss of
class-partition budgeting under adaptivity, with no general maximum
characterization.

This file gives that characterization.  If a program has least total bound
`n ≥ 1` and least complementary class budgets `l` and `r` (each stated by
the iff that the bound holds exactly from that value on), then
`l + r ≤ 2n - 1`: the first query lies in exactly one class, so along every
continuation the other class spends at most the remaining `n - 1` queries.
The bound is sharp at every `n ≥ 1`: querying index `2` first and then,
according to the answer, spending `n - 1` further queries at index `0` or at
index `1` has least total bound `n`, least budget `n - 1` for the class
`{0}`, least budget `n` for its complement, and class sum exactly `2n - 1`.
So the worst-case loss of class-partition budgeting at total bound `n` is
exactly `n - 1`.
-/

namespace Contribution

open OracleComp OracleSpec

/-- A total query bound bounds every single class by the same number. -/
private theorem classBound_of_total {ι α : Type} {spec : OracleSpec ι}
    (program : OracleComp spec α) (p : ι → Prop) [DecidablePred p] (n : ℕ)
    (htotal : IsTotalQueryBound program n) : IsQueryBoundP program p n := by
  induction program using OracleComp.inductionOn generalizing n with
  | pure value => trivial
  | query_bind t next ih =>
    rw [isTotalQueryBound_query_bind_iff] at htotal
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inr htotal.1, fun u => ?_⟩
    by_cases hp : p t
    · rw [ite_eq_left hp]
      exact ih u (n - 1) (htotal.2 u)
    · rw [ite_eq_right hp]
      exact (ih u (n - 1) (htotal.2 u)).mono (Nat.sub_le n 1)

/-- Every program is pure or starts with a single query. -/
private theorem pure_or_query {ι α : Type} {spec : OracleSpec ι}
    (program : OracleComp spec α) :
    (∃ a, program = pure a) ∨
      ∃ (t : ι) (next : spec.Range t → OracleComp spec α),
        program = liftM (spec.query t) >>= next := by
  induction program using OracleComp.inductionOn with
  | pure a => exact Or.inl ⟨a, rfl⟩
  | query_bind t next ih => exact Or.inr ⟨t, next, rfl⟩

/-- `k` consecutive queries at the fixed index `t` of the three-index spec. -/
private def seq (t : Fin 3) : ℕ → OracleComp (Fin 3 →ₒ Bool) Unit
  | 0 => pure ()
  | k + 1 => liftM ((Fin 3 →ₒ Bool).query t) >>= fun _ => seq t k

private theorem seq_total (t : Fin 3) :
    ∀ (k m : ℕ), IsTotalQueryBound (seq t k) m ↔ k ≤ m := by
  intro k
  induction k with
  | zero =>
    intro m
    simp only [seq]
    exact ⟨fun _ => Nat.zero_le m, fun _ => trivial⟩
  | succ k ih =>
    intro m
    rw [seq, isTotalQueryBound_query_bind_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have := (ih (m - 1)).mp (h2 true)
      omega
    · intro h
      exact ⟨by omega, fun _ => (ih (m - 1)).mpr (by omega)⟩

private theorem seq_boundP (t : Fin 3) (p : Fin 3 → Prop) [DecidablePred p] :
    ∀ (k m : ℕ), IsQueryBoundP (seq t k) p m ↔ (if p t then k else 0) ≤ m := by
  intro k
  induction k with
  | zero =>
    intro m
    simp only [seq]
    exact ⟨fun _ => by split <;> exact Nat.zero_le m, fun _ => trivial⟩
  | succ k ih =>
    intro m
    rw [seq, isQueryBoundP_query_bind_iff]
    by_cases hp : p t
    · rw [ite_eq_left hp, ite_eq_left hp]
      constructor
      · rintro ⟨h1, h2⟩
        have hpos : 0 < m := h1.resolve_left (not_not_intro hp)
        have := (ih (m - 1)).mp (h2 true)
        rw [ite_eq_left hp] at this
        omega
      · intro h
        refine ⟨Or.inr (by omega), fun _ => ?_⟩
        exact (ih (m - 1)).mpr (by rw [ite_eq_left hp]; omega)
    · rw [ite_eq_right hp, ite_eq_right hp]
      constructor
      · intro _
        exact Nat.zero_le m
      · intro _
        refine ⟨Or.inl hp, fun _ => ?_⟩
        exact (ih m).mpr (by rw [ite_eq_right hp]; exact Nat.zero_le m)

/-- The sharpness witness: one query at index `2`, then `n - 1` queries at
index `0` or at index `1` according to the answer. -/
private def gapProg (n : ℕ) : OracleComp (Fin 3 →ₒ Bool) Unit :=
  liftM ((Fin 3 →ₒ Bool).query 2) >>= fun b =>
    if b then seq 0 (n - 1) else seq 1 (n - 1)

/-- **Maximum adaptive gap of class-partition query budgeting.**
(1) For every program over every oracle spec and complementary decidable
classes `p`, `q`, if the least total query bound is `n ≥ 1` and the least
class budgets are `l` and `r` (each least value stated by the iff that the
bound holds exactly from that value on), then `l + r ≤ 2n - 1`.
(2) Sharp at every `n ≥ 1`: some program over the three-index Boolean spec
has least total bound `n`, least budget `n - 1` for the class `{0}`, least
budget `n` for its complement, and class sum exactly `2n - 1`.  Hence the
worst-case loss of class-partition budgeting at total bound `n` is exactly
`n - 1`, generalizing the three-index `3`-versus-`5` gap example of
PR #5388. -/
theorem result :
    (∀ {ι α : Type} {spec : OracleSpec ι} (program : OracleComp spec α)
        (p q : ι → Prop) [DecidablePred p] [DecidablePred q],
      (∀ a, q a ↔ ¬ p a) → ∀ n l r : ℕ, 1 ≤ n →
        (∀ m : ℕ, IsTotalQueryBound program m ↔ n ≤ m) →
        (∀ m : ℕ, IsQueryBoundP program p m ↔ l ≤ m) →
        (∀ m : ℕ, IsQueryBoundP program q m ↔ r ≤ m) →
        l + r ≤ 2 * n - 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ program : OracleComp (Fin 3 →ₒ Bool) Unit,
        (∀ m : ℕ, IsTotalQueryBound program m ↔ n ≤ m) ∧
        (∀ m : ℕ, IsQueryBoundP program (fun t => t = 0) m ↔ n - 1 ≤ m) ∧
        (∀ m : ℕ, IsQueryBoundP program (fun t => t ≠ 0) m ↔ n ≤ m) ∧
        (n - 1) + n = 2 * n - 1) := by
  refine ⟨?_, ?_⟩
  · intro ι α spec program p q _ _ hpart n l r hn htot hp hq
    have htotal_n : IsTotalQueryBound program n := (htot n).mpr le_rfl
    have hl : l ≤ n := (hp n).mp (classBound_of_total program p n htotal_n)
    have hr : r ≤ n := (hq n).mp (classBound_of_total program q n htotal_n)
    rcases pure_or_query program with ⟨a, rfl⟩ | ⟨t, next, rfl⟩
    · have h0 : IsTotalQueryBound (pure a : OracleComp spec α) 0 := trivial
      have := (htot 0).mp h0
      omega
    · rw [isTotalQueryBound_query_bind_iff] at htotal_n
      by_cases hpt : p t
      · have hqt : ¬ q t := fun h => ((hpart t).mp h) hpt
        have hbound : IsQueryBoundP (liftM (spec.query t) >>= next) q (n - 1) := by
          rw [isQueryBoundP_query_bind_iff]
          refine ⟨Or.inl hqt, fun u => ?_⟩
          rw [ite_eq_right hqt]
          exact classBound_of_total (next u) q (n - 1) (htotal_n.2 u)
        have hr' : r ≤ n - 1 := (hq (n - 1)).mp hbound
        omega
      · have hbound : IsQueryBoundP (liftM (spec.query t) >>= next) p (n - 1) := by
          rw [isQueryBoundP_query_bind_iff]
          refine ⟨Or.inl hpt, fun u => ?_⟩
          rw [ite_eq_right hpt]
          exact classBound_of_total (next u) p (n - 1) (htotal_n.2 u)
        have hl' : l ≤ n - 1 := (hp (n - 1)).mp hbound
        omega
  · intro n hn
    refine ⟨gapProg n, fun m => ?_, fun m => ?_, fun m => ?_, by omega⟩
    · rw [gapProg, isTotalQueryBound_query_bind_iff]
      have hbranch : ∀ b : Bool,
          IsTotalQueryBound (if b then seq 0 (n - 1) else seq 1 (n - 1)) (m - 1) ↔
            n - 1 ≤ m - 1 := by
        intro b
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact seq_total _ _ _
      constructor
      · rintro ⟨h1, h2⟩
        have := (hbranch true).mp (h2 true)
        omega
      · intro h
        exact ⟨by omega, fun b => (hbranch b).mpr (by omega)⟩
    · rw [gapProg, isQueryBoundP_query_bind_iff]
      have h2 : ¬ ((2 : Fin 3) = 0) := by decide
      rw [ite_eq_right h2]
      have htrue : IsQueryBoundP (seq 0 (n - 1)) (fun t => t = 0) m ↔
          n - 1 ≤ m := by
        rw [seq_boundP, ite_eq_left rfl]
      constructor
      · rintro ⟨-, h2'⟩
        have := h2' true
        simp only [↓reduceIte] at this
        exact htrue.mp this
      · intro h
        refine ⟨Or.inl h2, fun b => ?_⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [seq_boundP]
          have h1 : ¬ ((1 : Fin 3) = 0) := by decide
          rw [ite_eq_right h1]
          exact Nat.zero_le m
        · simp only [↓reduceIte]
          exact htrue.mpr h
    · rw [gapProg, isQueryBoundP_query_bind_iff]
      have h2 : (2 : Fin 3) ≠ 0 := by decide
      rw [ite_eq_left h2]
      have hbranch : ∀ b : Bool,
          IsQueryBoundP (if b then seq 0 (n - 1) else seq 1 (n - 1))
              (fun t => t ≠ 0) (m - 1) ↔ n - 1 ≤ m - 1 ∨ b = true := by
        intro b
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, or_false]
          rw [seq_boundP]
          have h1 : (1 : Fin 3) ≠ 0 := by decide
          rw [ite_eq_left h1]
        · simp only [↓reduceIte, or_true, iff_true]
          rw [seq_boundP]
          have h0 : ¬ ((0 : Fin 3) ≠ 0) := by decide
          rw [ite_eq_right h0]
          exact Nat.zero_le _
      constructor
      · rintro ⟨h1, h2'⟩
        have hpos : 0 < m := h1.resolve_left (not_not_intro h2)
        have := ((hbranch false).mp (h2' false)).resolve_right (by decide)
        omega
      · intro h
        refine ⟨Or.inr (by omega), fun b => ?_⟩
        exact (hbranch b).mpr (Or.inl (by omega))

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
