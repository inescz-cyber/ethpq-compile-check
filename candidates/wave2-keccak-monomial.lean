import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open Finset

namespace Contribution

abbrev Row := Fin 5 → ZMod 2
abbrev RowFun := Row → ZMod 2

/-- Linear form on one Keccak chi row. -/
def L (a x : Row) := ∑ i, a i * x i

/-- Affine form on one Keccak chi row, parametrized by coefficients
and constant term. There are exactly 64 such parameters. -/
def A (p : Row × ZMod 2) (x : Row) := L p.1 x + p.2

/-- One AND gate: an affine form plus a product of two affine forms
(affine/XOR operations are free). -/
def G (f : RowFun) := ∃ a b u, ∀ x, f x = A u x + A a x * A b x

/-- Two AND gates: some one-gate `g`, then an affine form plus a
product of an affine-plus-`g` form with an affine form. -/
def W (f : RowFun) := ∃ g, G g ∧ ∃ a b u, ∀ x, f x = A u x + (A a x + g x) * A b x

/-- Chi output bit at position `i` of one row. -/
def h (x : Row) (i : Fin 5) := x i + (1 + x (i + 1)) * x (i + 2)

/-- Chi output bit at position `i` gated by the affine form `p`. -/
def F (i : Fin 5) (p : Row × ZMod 2) (x : Row) := h x i * A p x

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem A_const (c : ZMod 2) (x : Row) : A (0, c) x = c := by
  simp [A, L]

theorem A_single (j : Fin 5) (c : ZMod 2) (x : Row) :
    A (Pi.single j 1, c) x = x j + c := by
  have hL : L (Pi.single j 1) x = x j := by
    rw [L, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_apply, hk]
    · simp
  simp [A, hL]

theorem A_add_pair (p q : Row × ZMod 2) (x : Row) :
    A (p + q) x = A p x + A q x := by
  simp only [A, L, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  ring

/-- An affine form whose support avoids `i`, `i + 3`, `i + 4` is
determined by its coefficients at `i + 1`, `i + 2` and its constant. -/
theorem A_eq_of_inside (i : Fin 5) (p : Row × ZMod 2)
    (h0 : p.1 i = 0) (h3 : p.1 (i + 3) = 0) (h4 : p.1 (i + 4) = 0)
    (x : Row) :
    A p x = p.2 + p.1 (i + 1) * x (i + 1) + p.1 (i + 2) * x (i + 2) := by
  fin_cases i <;> revert p x h0 h3 h4 <;> decide

theorem exists_ne_zero (i : Fin 5) (p : Row × ZMod 2) (hp : p ≠ 0) :
    ∃ x, F i p x = 1 := by
  fin_cases i <;> revert p hp <;> decide

/-- ANF coefficient extraction: sum over inputs supported inside `S`.
For `|S| = 3` this reads off the cubic monomial coefficient. -/
def coeff (S : Finset (Fin 5)) (f : RowFun) : ZMod 2 :=
  ∑ x ∈ univ.filter (fun x => ∀ i, i ∉ S → x i = 0), f x

theorem coeff_add (S : Finset (Fin 5)) (f g : RowFun) :
    coeff S (fun x => f x + g x) = coeff S f + coeff S g := by
  simp [coeff, Finset.sum_add_distrib]

theorem coeff_mul_const (S : Finset (Fin 5)) (d : ZMod 2) (f : RowFun) :
    coeff S (fun x => d * f x) = d * coeff S f := by
  simp [coeff, Finset.mul_sum]

theorem coeff_sum (S : Finset (Fin 5)) (G' : Fin 5 → RowFun) :
    coeff S (fun x => ∑ i, G' i x) = ∑ i, coeff S (G' i) := by
  simp only [coeff]
  exact Finset.sum_comm

theorem coeff_const (S : Finset (Fin 5)) (hS : S.Nonempty) (d : ZMod 2) :
    coeff S (fun _ => d) = 0 := by
  have h1 : coeff S (fun _ => (1 : ZMod 2)) = 0 := by
    revert S hS
    decide
  have he : (fun _ : Row => d) = (fun _ => d * (1 : ZMod 2)) := by
    funext x
    simp
  rw [he, coeff_mul_const, h1, mul_zero]

theorem coeff_var (S : Finset (Fin 5)) (hS : 2 ≤ S.card) (i : Fin 5) :
    coeff S (fun x => x i) = 0 := by
  revert S i hS
  decide

theorem coeff_var_mul (S : Finset (Fin 5)) (hS : 3 ≤ S.card) (i j : Fin 5) :
    coeff S (fun x => x i * x j) = 0 := by
  revert S i j hS
  decide

theorem coeff_lin (S : Finset (Fin 5)) (hS : 2 ≤ S.card) (a : Row) :
    coeff S (fun x => L a x) = 0 := by
  have h1 : (fun x => L a x) = (fun x => ∑ i, a i * x i) := rfl
  rw [h1, coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_mul_const, coeff_var S hS i, mul_zero]

theorem coeff_lin_mul (S : Finset (Fin 5)) (hS : 3 ≤ S.card) (a b : Row) :
    coeff S (fun x => (L a x) * (L b x)) = 0 := by
  have h1 : (fun x => (L a x) * (L b x))
      = (fun x => ∑ i, ∑ j, (a i * b j) * (x i * x j)) := by
    funext x
    simp only [L, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1, coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_mul_const, coeff_var_mul S hS i j, mul_zero]

theorem nonempty_of_card (S : Finset (Fin 5)) (hS : 2 ≤ S.card) :
    S.Nonempty := by
  by_contra hne
  simp [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne] at hS
  simp at hS

theorem coeff_aff (S : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (p : Row × ZMod 2) : coeff S (fun x => A p x) = 0 := by
  have h1 : (fun x => A p x) = (fun x => L p.1 x + p.2) := rfl
  rw [h1, coeff_add, coeff_lin S hS p.1,
    coeff_const S (nonempty_of_card S hS) p.2, add_zero]

theorem coeff_aff_mul (S : Finset (Fin 5)) (hS : 3 ≤ S.card)
    (p q : Row × ZMod 2) :
    coeff S (fun x => A p x * A q x) = 0 := by
  have h1 : (fun x => A p x * A q x)
      = (fun x => (L p.1 x) * (L q.1 x)
          + (p.2 * (L q.1 x) + (q.2 * (L p.1 x) + p.2 * q.2))) := by
    funext x
    simp only [A]
    ring
  rw [h1, coeff_add, coeff_lin_mul S hS p.1 q.1, coeff_add,
    coeff_mul_const, coeff_lin S (by omega) q.1, coeff_add,
    coeff_mul_const, coeff_lin S (by omega) p.1,
    coeff_const S (nonempty_of_card S (by omega)) (p.2 * q.2)]
  simp

/-- A one-gate function has vanishing cubic ANF coefficients. -/
theorem coeff_G (S : Finset (Fin 5)) (hS : 3 ≤ S.card)
    (f : RowFun) (hf : G f) : coeff S f = 0 := by
  obtain ⟨a, b, u, h1⟩ := hf
  have hf' : f = (fun x => A u x + A a x * A b x) := by
    funext x
    rw [h1 x]
  rw [hf', coeff_add, coeff_aff S (by omega) u,
    coeff_aff_mul S hS a b, add_zero]

theorem coeff_h (i j : Fin 5) (h1 : j ≠ i + 1) (h2 : j ≠ i + 2) :
    coeff {i + 1, i + 2, j} (fun x => h x i) = 0 := by
  fin_cases i <;> fin_cases j <;> revert h1 h2 <;> decide

theorem coeff_h_mul_self (i j : Fin 5) (h1 : j ≠ i + 1) (h2 : j ≠ i + 2) :
    coeff {i + 1, i + 2, j} (fun x => h x i * x j) = 1 := by
  fin_cases i <;> fin_cases j <;> revert h1 h2 <;> decide

theorem coeff_h_mul_other (i j k : Fin 5) (h1 : j ≠ i + 1) (h2 : j ≠ i + 2)
    (hk : k ≠ j) :
    coeff {i + 1, i + 2, j} (fun x => h x i * x k) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> revert h1 h2 hk <;> decide

theorem card_three (i j : Fin 5) (h1 : j ≠ i + 1) (h2 : j ≠ i + 2) :
    3 ≤ ({i + 1, i + 2, j} : Finset (Fin 5)).card := by
  fin_cases i <;> fin_cases j <;> revert h1 h2 <;> decide

/-- The cubic coefficient of `x_{i+1} x_{i+2} x_j` in the gated
output is exactly the gating coefficient at `j`, for `j` outside
`{i + 1, i + 2}`. -/
theorem coeff_F (i : Fin 5) (p : Row × ZMod 2) (j : Fin 5)
    (h1 : j ≠ i + 1) (h2 : j ≠ i + 2) :
    coeff {i + 1, i + 2, j} (F i p) = p.1 j := by
  have hdecomp : F i p
      = fun x => (∑ k, p.1 k * (h x i * x k)) + p.2 * h x i := by
    funext x
    simp only [F, A, L]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  rw [hdecomp, coeff_add, coeff_sum]
  have hsum : (∑ k, coeff {i + 1, i + 2, j}
      (fun x => p.1 k * (h x i * x k))) = p.1 j := by
    rw [Finset.sum_eq_single j]
    · rw [coeff_mul_const, coeff_h_mul_self i j h1 h2, mul_one]
    · intro k _ hk
      rw [coeff_mul_const, coeff_h_mul_other i j k h1 h2 hk, mul_zero]
    · simp
  rw [hsum, coeff_mul_const, coeff_h i j h1 h2, mul_zero, add_zero]

theorem notG_of_coeff_one (i : Fin 5) (p : Row × ZMod 2) (j : Fin 5)
    (h1 : j ≠ i + 1) (h2 : j ≠ i + 2) (hj : p.1 j = 1) :
    ¬ G (F i p) := by
  intro hg
  have hc := coeff_G {i + 1, i + 2, j} (card_three i j h1 h2) _ hg
  rw [coeff_F i p j h1 h2, hj] at hc
  exact one_ne_zero hc

/-- If the gating form has any support outside `{i + 1, i + 2}`, the
gated output needs more than one AND gate. -/
theorem notG_of_outside (i : Fin 5) (p : Row × ZMod 2)
    (hout : p.1 i ≠ 0 ∨ p.1 (i + 3) ≠ 0 ∨ p.1 (i + 4) ≠ 0) :
    ¬ G (F i p) := by
  rcases hout with hne | hne | hne
  · rcases zmod2_cases (p.1 i) with h0 | h1
    · exact absurd h0 hne
    · exact notG_of_coeff_one i p i
        (by fin_cases i <;> decide) (by fin_cases i <;> decide) h1
  · rcases zmod2_cases (p.1 (i + 3)) with h0 | h1
    · exact absurd h0 hne
    · exact notG_of_coeff_one i p (i + 3)
        (by fin_cases i <;> decide) (by fin_cases i <;> decide) h1
  · rcases zmod2_cases (p.1 (i + 4)) with h0 | h1
    · exact absurd h0 hne
    · exact notG_of_coeff_one i p (i + 4)
        (by fin_cases i <;> decide) (by fin_cases i <;> decide) h1

/-- If the gating form is supported inside `{i + 1, i + 2}`, the
gated output costs at most one AND gate: eight explicit forms,
one per choice of the two coefficients and the constant. -/
theorem G_of_inside (i : Fin 5) (p : Row × ZMod 2)
    (h0 : p.1 i = 0) (h3 : p.1 (i + 3) = 0) (h4 : p.1 (i + 4) = 0) :
    G (F i p) := by
  rcases zmod2_cases (p.1 (i + 1)) with hα | hα <;>
    rcases zmod2_cases (p.1 (i + 2)) with hβ | hβ <;>
    rcases zmod2_cases p.2 with hc | hc
  · refine ⟨(0, 0), (0, 0), (0, 0), fun x => ?_⟩
    rw [F, h, A_eq_of_inside i p h0 h3 h4 x, hα, hβ, hc]
    simp only [A_const]
    rcases zmod2_cases (x i) with hx | hx <;>
      rcases zmod2_cases (x (i + 1)) with hy | hy <;>
      rcases zmod2_cases (x (i + 2)) with hz | hz <;>
      rw [hx, hy, hz] <;> decide
  · refine ⟨(Pi.single (i + 1) 1, 1), (Pi.single (i + 2) 1, 0),
      (Pi.single i 1, 0), fun x => ?_⟩
    rw [F, h, A_eq_of_inside i p h0 h3 h4 x, hα, hβ, hc]
    simp only [A_single]
    rcases zmod2_cases (x i) with hx | hx <;>
      rcases zmod2_cases (x (i + 1)) with hy | hy <;>
      rcases zmod2_cases (x (i + 2)) with hz | hz <;>
      rw [hx, hy, hz] <;> decide
  · refine ⟨(Pi.single (i + 2) 1, 0),
      (Pi.single i 1, 0) + (Pi.single (i + 1) 1, 0),
      (Pi.single (i + 2) 1, 0), fun x => ?_⟩
    rw [F, h, A_eq_of_inside i p h0 h3 h4 x, hα, hβ, hc]
    simp only [A_add_pair, A_single]
    rcases zmod2_cases (x i) with hx | hx <;>
      rcases zmod2_cases (x (i + 1)) with hy | hy <;>
      rcases zmod2_cases (x (i + 2)) with hz | hz <;>
      rw [hx, hy, hz] <;> decide
  · refine ⟨(Pi.single i 1, 0), (Pi.single (i + 2) 1, 1), (0, 0),
      fun x => ?_⟩
    rw [F, h, A_eq_of_inside i p h0 h3 h4 x, hα, hβ, hc]
    simp only [A_single, A_const]
    rcases zmod2_cases (x i) with hx | hx <;>
      rcases zmod2_cases (x (i + 1)) with hy | hy <;>
      rcases zmod2_cases (x (i + 2)) with hz | hz <;>
      rw [hx, hy, hz] <;> decide
  · refine ⟨(Pi.single i 1, 0), (Pi.single (i + 1) 1, 0), (0, 0),
      fun x => ?_⟩
    rw [F, h, A_eq_of_inside i p h0 h3 h4 x, hα, hβ, hc]
    simp only [A_single, A_const]
    rcases zmod2_cases (x i) with hx | hx <;>
      rcases zmod2_cases (x (i + 1)) with hy | hy <;>
      rcases zmod2_cases (x (i + 2)) with hz | hz <;>
      rw [hx, hy, hz] <;> decide
  · refine ⟨(Pi.single i 1, 0) + (Pi.single (i + 2) 1, 0),
      (Pi.single (i + 1) 1, 1), (0, 0), fun x => ?_⟩
    rw [F, h, A_eq_of_inside i p h0 h3 h4 x, hα, hβ, hc]
    simp only [A_add_pair, A_single, A_const]
    rcases zmod2_cases (x i) with hx | hx <;>
      rcases zmod2_cases (x (i + 1)) with hy | hy <;>
      rcases zmod2_cases (x (i + 2)) with hz | hz <;>
      rw [hx, hy, hz] <;> decide
  · refine ⟨(Pi.single i 1, 0) + (Pi.single (i + 2) 1, 0),
      (Pi.single (i + 1) 1, 0) + (Pi.single (i + 2) 1, 0),
      (0, 0), fun x => ?_⟩
    rw [F, h, A_eq_of_inside i p h0 h3 h4 x, hα, hβ, hc]
    simp only [A_add_pair, A_single, A_const]
    rcases zmod2_cases (x i) with hx | hx <;>
      rcases zmod2_cases (x (i + 1)) with hy | hy <;>
      rcases zmod2_cases (x (i + 2)) with hz | hz <;>
      rw [hx, hy, hz] <;> decide
  · refine ⟨(Pi.single i 1, 0),
      (Pi.single (i + 1) 1, 0) + (Pi.single (i + 2) 1, 1), (0, 0),
      fun x => ?_⟩
    rw [F, h, A_eq_of_inside i p h0 h3 h4 x, hα, hβ, hc]
    simp only [A_add_pair, A_single, A_const]
    rcases zmod2_cases (x i) with hx | hx <;>
      rcases zmod2_cases (x (i + 1)) with hy | hy <;>
      rcases zmod2_cases (x (i + 2)) with hz | hz <;>
      rw [hx, hy, hz] <;> decide

/-- Every affine-gated chi output costs at most two AND gates: the
chi correction term is the first gate, the gating product the second. -/
theorem W_all (i : Fin 5) (p : Row × ZMod 2) : W (F i p) := by
  refine ⟨fun x => (1 + x (i + 1)) * x (i + 2), ?_, ?_⟩
  · refine ⟨(Pi.single (i + 1) 1, 1), (Pi.single (i + 2) 1, 0), (0, 0),
      fun x => ?_⟩
    simp only [A_single, A_const]
    ring
  · refine ⟨(Pi.single i 1, 0), p, (0, 0), fun x => ?_⟩
    simp only [F, h, A_single, A_const]
    ring

theorem eq_zero_of_val_eq_zero (a : ZMod 2) (h : a.val = 0) : a = 0 := by
  rcases zmod2_cases a with h0 | h1
  · exact h0
  · rw [h1] at h
    exact absurd h (by decide)

/-- Exact AND frontier for every affine-gated Keccak chi output:
for every position `i` and every one of the 64 affine gating forms
`p`, the gated output is zero iff `p = 0`; it costs at most one AND
gate iff the gating support is contained in `{i + 1, i + 2}` (the
eight forms `0`, `1`, `x_{i+1}`, `x_{i+2}`, `1 + x_{i+1}`,
`1 + x_{i+2}`, `x_{i+1} + x_{i+2}`, `1 + x_{i+1} + x_{i+2}`, of
which the seven nonzero ones cost exactly one gate); and it always
costs at most two gates, with exactly two iff the support is not
contained in `{i + 1, i + 2}` (the remaining 56 forms). Anchored
to the pinned EthLib Keccak chi by its first-row lane equation. -/
theorem result :
    let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × ZMod 2) (x : V) => (∑ j, p.1 j * x j) + p.2
    let One := fun (f : V → ZMod 2) =>
      ∃ a b u, ∀ x, f x = Aff u x + Aff a x * Aff b x
    let Two := fun (f : V → ZMod 2) =>
      ∃ g, One g ∧ ∃ a b u, ∀ x, f x = Aff u x + (Aff a x + g x) * Aff b x
    let hh := fun (x : V) (i : Fin 5) => x i + (1 + x (i + 1)) * x (i + 2)
    (∀ i p, ((∀ x, hh x i * Aff p x = 0) ↔ p = 0)
      ∧ (One (fun x => hh x i * Aff p x)
        ↔ (p.1 i).val + (p.1 (i + 3)).val + (p.1 (i + 4)).val = 0)
      ∧ Two (fun x => hh x i * Aff p x))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2)) := by
  show (∀ i p, ((∀ x, F i p x = 0) ↔ p = 0)
      ∧ (G (F i p) ↔ (p.1 i).val + (p.1 (i + 3)).val + (p.1 (i + 4)).val = 0)
      ∧ W (F i p))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2))
  refine ⟨fun i p => ?_, fun A => by cases A; rfl⟩
  have hzero : (∀ x, F i p x = 0) ↔ p = 0 := by
    constructor
    · intro hz
      by_contra hp
      obtain ⟨x, hx⟩ := exists_ne_zero i p hp
      rw [hz x] at hx
      exact zero_ne_one hx
    · intro hp x
      rw [hp]
      simp [F, A, L]
  have hG : G (F i p)
      ↔ (p.1 i).val + (p.1 (i + 3)).val + (p.1 (i + 4)).val = 0 := by
    have htriple : G (F i p)
        ↔ p.1 i = 0 ∧ p.1 (i + 3) = 0 ∧ p.1 (i + 4) = 0 := by
      constructor
      · intro hg
        by_contra hcon
        have hout : p.1 i ≠ 0 ∨ p.1 (i + 3) ≠ 0 ∨ p.1 (i + 4) ≠ 0 := by
          by_contra hc
          push_neg at hc
          exact hcon ⟨hc.1, hc.2.1, hc.2.2⟩
        exact notG_of_outside i p hout hg
      · rintro ⟨h0, h3, h4⟩
        exact G_of_inside i p h0 h3 h4
    rw [htriple]
    constructor
    · rintro ⟨h0, h3, h4⟩
      rw [h0, h3, h4]
      simp
    · intro hv
      have e0 : (p.1 i).val = 0 := by omega
      have e3 : (p.1 (i + 3)).val = 0 := by omega
      have e4 : (p.1 (i + 4)).val = 0 := by omega
      exact ⟨eq_zero_of_val_eq_zero _ e0, eq_zero_of_val_eq_zero _ e3,
        eq_zero_of_val_eq_zero _ e4⟩
  exact ⟨hzero, hG, W_all i p⟩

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
