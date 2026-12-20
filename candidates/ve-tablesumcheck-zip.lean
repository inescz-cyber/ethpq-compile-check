import Spec.Verifier.Bus
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open LeanVM.Protocol.Verifier
open LeanVM.Parameters
open LeanVM.Semantics
open LeanVM.Protocol.Compile

namespace Aux

theorem take_zip_aux {α β : Type} (n : Nat) (a : List α) (b : List β) :
    (List.zip a b).take n = List.zip (a.take n) (b.take n) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    cases a with
    | nil => rfl
    | cons x a =>
      cases b with
      | nil => rfl
      | cons y b => simp [ih]

/-- Zipping against a list of length `n` sees only the first `n` entries of
every zipped list. -/
theorem zip3_take {α β γ δ : Type} (a : List α) (b : List β) (c : List γ)
    (d : List δ) :
    List.zip a (List.zip b (List.zip c d))
      = List.zip a (List.zip (b.take a.length)
          (List.zip (c.take a.length) (d.take a.length))) := by
  have hlen : (List.zip a (List.zip b (List.zip c d))).length ≤ a.length := by
    simp [List.length_zip]
  rw [← List.take_of_length_le hlen]
  simp [take_zip_aux]

/-- Zipping against `b` in the middle sees only the first `b.length` entries
of the inner lists. -/
theorem zip3_take_mid {α β γ δ : Type} (a : List α) (b : List β) (c : List γ)
    (d : List δ) :
    List.zip a (List.zip b (List.zip c d))
      = List.zip a (List.zip b
          (List.zip (c.take b.length) (d.take b.length))) := by
  congr 1
  have hlen : (List.zip b (List.zip c d)).length ≤ b.length := by
    simp [List.length_zip]
  rw [← List.take_of_length_le hlen]
  simp [take_zip_aux]

/-- The first `k` table weights depend only on the first `k` heights. -/
theorem tableWeights_take (heights : List Nat) (equalityPoint point : List E)
    (k : Nat) :
    (tableWeights heights equalityPoint point).take k
      = tableWeights (heights.take k) equalityPoint point := by
  have key : ∀ (l : List (E × Nat)) (w : List E),
      (l.foldl (fun weights (challenge, coord) =>
        let equality := 1 + equalityPoint.getD coord 0 + challenge
        List.zipWith (fun weight height =>
          weight * if coord < height then equality else challenge)
          weights heights) w).take k
      = l.foldl (fun weights (challenge, coord) =>
        let equality := 1 + equalityPoint.getD coord 0 + challenge
        List.zipWith (fun weight height =>
          weight * if coord < height then equality else challenge)
          weights (heights.take k)) (w.take k) := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons p l ih =>
      intro w
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      obtain ⟨challenge, coord⟩ := p
      simp [List.take_zipWith]
  unfold tableWeights
  rw [key]
  simp [List.map_take]

theorem le_foldl_max (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_refl a
  | cons x xs ih => exact le_trans (le_max_left a x) (ih (a := max a x))

/-- Appending the overall maximum after the first six heights keeps the
fold-max (the round count) unchanged. -/
theorem foldl_max_take_six_append (heights : List Nat) :
    (heights.take 6 ++ [heights.foldl max 0]).foldl max 0
      = heights.foldl max 0 := by
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  apply max_eq_right
  conv_rhs => rw [← List.take_append_drop 6 heights, List.foldl_append]
  exact le_foldl_max _ _

/-- `tableSumcheck` is determined by the round count `heights.foldl max 0`
and the zipped rows at every point. -/
theorem tableSumcheck_eq_of (heights heights' : List Nat)
    (busForms busForms' : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E)
    (hrounds : heights.foldl max 0 = heights'.foldl max 0)
    (hrows : ∀ point : List E,
      List.zip tables (List.zip heights
          (List.zip busForms (tableWeights heights equalityPoint point)))
        = List.zip tables (List.zip heights'
            (List.zip busForms' (tableWeights heights' equalityPoint point)))) :
    tableSumcheck heights busForms constraintPowers formPowers equalityPoint
        target
      = tableSumcheck heights' busForms' constraintPowers formPowers
          equalityPoint target := by
  unfold tableSumcheck
  dsimp only
  rw [hrounds]
  congr 1
  funext ⟨challenges, claim⟩
  dsimp only
  rw [hrows]

theorem tables_length : tables.length = 6 := rfl

/-- Bus forms past the sixth table are invisible. -/
theorem busForms_take_six (heights : List Nat) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) :
    tableSumcheck heights busForms constraintPowers formPowers equalityPoint
        target
      = tableSumcheck heights (busForms.take 6) constraintPowers formPowers
          equalityPoint target := by
  apply tableSumcheck_eq_of _ _ _ _ _ _ _ _ rfl
  intro point
  conv_lhs => rw [zip3_take]
  conv_rhs => rw [zip3_take]
  simp [tables_length, List.take_take]

/-- Bus forms past the number of heights are invisible: tables past the
heights list are silently dropped from the rows. -/
theorem busForms_take_heights (heights : List Nat)
    (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) :
    tableSumcheck heights busForms constraintPowers formPowers equalityPoint
        target
      = tableSumcheck heights (busForms.take heights.length)
          constraintPowers formPowers equalityPoint target := by
  apply tableSumcheck_eq_of _ _ _ _ _ _ _ _ rfl
  intro point
  conv_lhs => rw [zip3_take_mid]
  conv_rhs => rw [zip3_take_mid]
  simp [List.take_take]

/-- Heights past the sixth table are visible only through their maximum
(the round count), provided at least six heights are present. -/
theorem heights_tail_max (heights : List Nat) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E)
    (h6 : 6 ≤ heights.length) :
    tableSumcheck heights busForms constraintPowers formPowers equalityPoint
        target
      = tableSumcheck (heights.take 6 ++ [heights.foldl max 0])
          (busForms.take 6) constraintPowers formPowers equalityPoint
          target := by
  apply tableSumcheck_eq_of _ _ _ _ _ _ _ _
    (foldl_max_take_six_append heights).symm
  intro point
  have hlen : (heights.take 6).length = 6 := by
    simp [List.length_take, h6]
  have htake : (heights.take 6 ++ [heights.foldl max 0]).take 6
      = heights.take 6 := by
    simp [List.take_append, hlen]
  conv_lhs => rw [zip3_take]
  conv_rhs => rw [zip3_take]
  simp [tables_length, List.take_take, htake, tableWeights_take]

theorem empty_zero (constraintPowers formPowers equalityPoint : List E) :
    tableSumcheck [] [] constraintPowers formPowers equalityPoint 0
      = VerifierProgram.ret [] := by
  unfold tableSumcheck sumcheck tableWeights tableTerms
    VerifierProgram.require
  rfl

theorem empty_ne_zero (constraintPowers formPowers equalityPoint : List E)
    (target : E) (htarget : target ≠ 0) :
    tableSumcheck [] [] constraintPowers formPowers equalityPoint target
      = VerifierProgram.fail := by
  have h0 : (0 : E) ≠ target := Ne.symm htarget
  unfold tableSumcheck sumcheck tableWeights tableTerms
    VerifierProgram.require
  show (if (0 : E) = target then VerifierProgram.ret []
    else VerifierProgram.fail) = VerifierProgram.fail
  simp [h0]

end Aux

namespace Contribution

theorem result :
    (∀ (constraintPowers formPowers equalityPoint :
        List LeanVM.Parameters.E),
      LeanVM.Protocol.Verifier.tableSumcheck [] [] constraintPowers
          formPowers equalityPoint 0
        = LeanVM.Protocol.Compile.VerifierProgram.ret [])
    ∧ (∀ (constraintPowers formPowers equalityPoint :
          List LeanVM.Parameters.E) (target : LeanVM.Parameters.E),
        target ≠ 0 →
        LeanVM.Protocol.Verifier.tableSumcheck [] [] constraintPowers
            formPowers equalityPoint target
          = LeanVM.Protocol.Compile.VerifierProgram.fail)
    ∧ (∀ (heights : List Nat)
          (busForms : List (List LeanVM.Protocol.Verifier.Form))
          (constraintPowers formPowers equalityPoint :
            List LeanVM.Parameters.E) (target : LeanVM.Parameters.E),
        LeanVM.Protocol.Verifier.tableSumcheck heights busForms
            constraintPowers formPowers equalityPoint target
          = LeanVM.Protocol.Verifier.tableSumcheck heights
              (busForms.take 6) constraintPowers formPowers equalityPoint
              target)
    ∧ (∀ (heights : List Nat)
          (busForms : List (List LeanVM.Protocol.Verifier.Form))
          (constraintPowers formPowers equalityPoint :
            List LeanVM.Parameters.E) (target : LeanVM.Parameters.E),
        LeanVM.Protocol.Verifier.tableSumcheck heights busForms
            constraintPowers formPowers equalityPoint target
          = LeanVM.Protocol.Verifier.tableSumcheck heights
              (busForms.take heights.length) constraintPowers formPowers
              equalityPoint target)
    ∧ (∀ (heights : List Nat)
          (busForms : List (List LeanVM.Protocol.Verifier.Form))
          (constraintPowers formPowers equalityPoint :
            List LeanVM.Parameters.E) (target : LeanVM.Parameters.E),
        6 ≤ heights.length →
        LeanVM.Protocol.Verifier.tableSumcheck heights busForms
            constraintPowers formPowers equalityPoint target
          = LeanVM.Protocol.Verifier.tableSumcheck
              (heights.take 6 ++ [heights.foldl max 0]) (busForms.take 6)
              constraintPowers formPowers equalityPoint target)
    ∧ LeanVM.Protocol.Verifier.tables.length = 6 := by
  refine ⟨fun cp fp ep => Aux.empty_zero cp fp ep,
    fun cp fp ep target h => Aux.empty_ne_zero cp fp ep target h,
    fun heights busForms cp fp ep target =>
      Aux.busForms_take_six heights busForms cp fp ep target,
    fun heights busForms cp fp ep target =>
      Aux.busForms_take_heights heights busForms cp fp ep target,
    fun heights busForms cp fp ep target h6 =>
      Aux.heights_tail_max heights busForms cp fp ep target h6,
    Aux.tables_length⟩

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
