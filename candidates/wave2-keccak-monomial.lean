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
abbrev Pair := Row × Row
abbrev Fun := Pair → ZMod 2
abbrev Par := Row × Row × ZMod 2

/-- Affine form on a pair of Keccak chi rows, parametrized by the
two coefficient rows and the constant term. -/
def Af (p : Par) (z : Pair) :=
  (∑ j, p.1 j * z.1 j + p.2.1 j * z.2 j) + p.2.2

/-- Affine form on the second row alone, seen as an affine form on
the pair. There are exactly 64 such parameters. -/
def Ay (p : Row × ZMod 2) (y : Row) := Af (0, p.1, p.2) (0, y)

/-- Chi output bit at position `i` of one row. -/
def h (x : Row) (i : Fin 5) := x i + (1 + x (i + 1)) * x (i + 2)

/-- One AND gate: an affine form plus a product of two affine forms
(affine/XOR operations are free). -/
def G1 (f : Fun) := ∃ a b u, ∀ z, f z = Af u z + Af a z * Af b z

/-- Two AND gates, general form: some one-gate `g`, then an affine
combination of the input, `g`, and a second gate whose two inputs
are affine forms in the input and `g`. -/
def G2 (f : Fun) := ∃ g, G1 g ∧ ∃ a b u s t r, ∀ z,
  f z = Af u z + r * g z + (Af a z + s * g z) * (Af b z + t * g z)

/-- Three AND gates in layered form: two one-gate functions `g1`,
`g2`, then a product of an affine-plus-`g1` form with an
affine-plus-`g2` form, plus an affine form. -/
def G3 (f : Fun) := ∃ g1 g2, G1 g1 ∧ G1 g2 ∧ ∃ a b u, ∀ z,
  f z = Af u z + (Af a z + g1 z) * (Af b z + g2 z)

/-- Chi output of the first row gated by an affine form of the
second, independent row: a cross-row product. -/
def F1 (i : Fin 5) (p : Row × ZMod 2) (z : Pair) := h z.1 i * Ay p z.2

/-- Product of a chi output of the first row with a chi output of
the second, independent row. -/
def F2 (i j : Fin 5) (z : Pair) := h z.1 i * h z.2 j

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem sq_self (a : ZMod 2) : a * a = a := by
  revert a
  decide

theorem Af_const (c : ZMod 2) (z : Pair) : Af (0, 0, c) z = c := by
  simp [Af]

theorem Af_single_x (j : Fin 5) (z : Pair) :
    Af (Pi.single j 1, 0, 0) z = z.1 j := by
  have hsum : (∑ k, Pi.single j 1 k * z.1 k + (0 : Row) k * z.2 k)
      = z.1 j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_apply, hk]
    · simp
  show (∑ k, Pi.single j 1 k * z.1 k + (0 : Row) k * z.2 k) + 0 = z.1 j
  rw [hsum, add_zero]

theorem Af_single_y (j : Fin 5) (z : Pair) :
    Af (0, Pi.single j 1, 0) z = z.2 j := by
  have hsum : (∑ k, (0 : Row) k * z.1 k + Pi.single j 1 k * z.2 k)
      = z.2 j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_apply, hk]
    · simp
  show (∑ k, (0 : Row) k * z.1 k + Pi.single j 1 k * z.2 k) + 0 = z.2 j
  rw [hsum, add_zero]

theorem Af_add (p q : Par) (z : Pair) :
    Af (p + q) z = Af p z + Af q z := by
  simp only [Af, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  ring

theorem Af_y_only (q : Row) (c : ZMod 2) (z : Pair) :
    Af (0, q, c) z = (∑ j, q j * z.2 j) + c := by
  simp [Af]

theorem Ay_eq (p : Row × ZMod 2) (y : Row) :
    Ay p y = (∑ j, p.1 j * y j) + p.2 :=
  Af_y_only p.1 p.2 (0, y)

theorem Ay_zero_row (p : Row × ZMod 2) : Ay p 0 = p.2 := by
  simp [Ay_eq]

theorem Ay_single (p : Row × ZMod 2) (k : Fin 5) :
    Ay p (Pi.single k 1) = p.1 k + p.2 := by
  rw [Ay_eq, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

theorem Af_y_param (p : Row × ZMod 2) (z : Pair) :
    Af (0, p.1, p.2) z = Ay p z.2 := by
  rw [Af_y_only, Ay_eq]

theorem h_single_self (i : Fin 5) : h (Pi.single i 1) i = 1 := by
  fin_cases i <;> decide

theorem h_eq (x : Row) (i : Fin 5) :
    h x i = (x i + x (i + 2)) + x (i + 1) * x (i + 2) := by
  simp only [h]
  ring

/-- ANF coefficient extraction on one row: sum over inputs
supported inside `S`. -/
def c1 (S : Finset (Fin 5)) (φ : Row → ZMod 2) : ZMod 2 :=
  ∑ x ∈ univ.filter (fun x => ∀ i, i ∉ S → x i = 0), φ x

/-- ANF coefficient extraction on a pair of rows: sum over first
rows supported inside `S` and second rows supported inside `T`.
For `|S| + |T| = 3` resp. `4` this reads off the cubic resp.
quartic monomial coefficient. -/
def coeff (S T : Finset (Fin 5)) (f : Fun) : ZMod 2 :=
  ∑ x ∈ univ.filter (fun x => ∀ i, i ∉ S → x i = 0),
    ∑ y ∈ univ.filter (fun y => ∀ i, i ∉ T → y i = 0), f (x, y)

theorem coeff_add (S T : Finset (Fin 5)) (f g : Fun) :
    coeff S T (fun z => f z + g z) = coeff S T f + coeff S T g := by
  simp [coeff, Finset.sum_add_distrib]

theorem coeff_mul_const (S T : Finset (Fin 5)) (d : ZMod 2) (f : Fun) :
    coeff S T (fun z => d * f z) = d * coeff S T f := by
  simp [coeff, Finset.mul_sum]

theorem coeff_sum (S T : Finset (Fin 5)) (G' : Fin 5 → Fun) :
    coeff S T (fun z => ∑ i, G' i z) = ∑ i, coeff S T (G' i) := by
  simp only [coeff]
  calc (∑ x ∈ univ.filter (fun x => ∀ i, i ∉ S → x i = 0),
        ∑ y ∈ univ.filter (fun y => ∀ i, i ∉ T → y i = 0),
        ∑ i, G' i (x, y))
      = ∑ x ∈ univ.filter (fun x => ∀ i, i ∉ S → x i = 0),
        ∑ i, ∑ y ∈ univ.filter (fun y => ∀ i, i ∉ T → y i = 0),
        G' i (x, y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ x ∈ univ.filter (fun x => ∀ i, i ∉ S → x i = 0),
        ∑ y ∈ univ.filter (fun y => ∀ i, i ∉ T → y i = 0),
        G' i (x, y) := Finset.sum_comm

/-- Coefficients of separated products factor over the two rows. -/
theorem coeff_mul_sep (S T : Finset (Fin 5))
    (φ ψ : Row → ZMod 2) :
    coeff S T (fun z => φ z.1 * ψ z.2) = c1 S φ * c1 T ψ := by
  simp only [coeff, c1, Finset.sum_mul_sum]

theorem c1_mul_const (S : Finset (Fin 5)) (d : ZMod 2)
    (φ : Row → ZMod 2) :
    c1 S (fun x => d * φ x) = d * c1 S φ := by
  simp [c1, Finset.mul_sum]

theorem c1_const (S : Finset (Fin 5)) (hS : S.Nonempty) (d : ZMod 2) :
    c1 S (fun _ => d) = 0 := by
  have h1 : c1 S (fun _ => (1 : ZMod 2)) = 0 := by
    revert S hS
    decide
  have he : (fun _ : Row => d) = (fun _ => d * (1 : ZMod 2)) := by
    funext x
    simp
  rw [he, c1_mul_const, h1, mul_zero]

theorem c1_var (S : Finset (Fin 5)) (hS : 2 ≤ S.card) (i : Fin 5) :
    c1 S (fun x => x i) = 0 := by
  revert S i hS
  decide

theorem coeff_const_pair (S T : Finset (Fin 5)) (hS : S.Nonempty)
    (d : ZMod 2) : coeff S T (fun _ => d) = 0 := by
  have heq : (fun _ : Pair => d)
      = (fun z => (fun _ => d) z.1 * (fun _ => (1 : ZMod 2)) z.2) :=
    funext fun z => by simp
  rw [heq, coeff_mul_sep, c1_const S hS d, zero_mul]

theorem coeff_xvar (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (i : Fin 5) : coeff S T (fun z => z.1 i) = 0 := by
  have heq : (fun z : Pair => z.1 i)
      = (fun z => (fun x => x i) z.1 * (fun _ => (1 : ZMod 2)) z.2) :=
    funext fun z => by simp
  rw [heq, coeff_mul_sep, c1_var S hS i, zero_mul]

theorem coeff_yvar (S T : Finset (Fin 5)) (hS : S.Nonempty)
    (i : Fin 5) : coeff S T (fun z => z.2 i) = 0 := by
  have heq : (fun z : Pair => z.2 i)
      = (fun z => (fun _ => (1 : ZMod 2)) z.1 * (fun y => y i) z.2) :=
    funext fun z => by simp
  rw [heq, coeff_mul_sep, c1_const S hS 1, zero_mul]

theorem coeff_xx (S T : Finset (Fin 5)) (hT : T.Nonempty)
    (i j : Fin 5) : coeff S T (fun z => z.1 i * z.1 j) = 0 := by
  have heq : (fun z : Pair => z.1 i * z.1 j)
      = (fun z => (fun x => x i * x j) z.1
          * (fun _ => (1 : ZMod 2)) z.2) :=
    funext fun z => by simp
  rw [heq, coeff_mul_sep, c1_const T hT 1, mul_zero]

theorem coeff_xy (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (i j : Fin 5) : coeff S T (fun z => z.1 i * z.2 j) = 0 := by
  have heq : (fun z : Pair => z.1 i * z.2 j)
      = (fun z => (fun x => x i) z.1 * (fun y => y j) z.2) := rfl
  rw [heq, coeff_mul_sep, c1_var S hS i, zero_mul]

theorem coeff_yy (S T : Finset (Fin 5)) (hS : S.Nonempty)
    (i j : Fin 5) : coeff S T (fun z => z.2 i * z.2 j) = 0 := by
  have heq : (fun z : Pair => z.2 i * z.2 j)
      = (fun z => (fun _ => (1 : ZMod 2)) z.1
          * (fun y => y i * y j) z.2) :=
    funext fun z => by simp
  rw [heq, coeff_mul_sep, c1_const S hS 1, zero_mul]

theorem coeff_xxx (S T : Finset (Fin 5)) (hT : T.Nonempty)
    (i j k : Fin 5) :
    coeff S T (fun z => z.1 i * z.1 j * z.1 k) = 0 := by
  have heq : (fun z : Pair => z.1 i * z.1 j * z.1 k)
      = (fun z => (fun x => x i * x j * x k) z.1
          * (fun _ => (1 : ZMod 2)) z.2) :=
    funext fun z => by simp
  rw [heq, coeff_mul_sep, c1_const T hT 1, mul_zero]

theorem coeff_yyy (S T : Finset (Fin 5)) (hS : S.Nonempty)
    (i j k : Fin 5) :
    coeff S T (fun z => z.2 i * z.2 j * z.2 k) = 0 := by
  have heq : (fun z : Pair => z.2 i * z.2 j * z.2 k)
      = (fun z => (fun _ => (1 : ZMod 2)) z.1
          * (fun y => y i * y j * y k) z.2) :=
    funext fun z => by simp
  rw [heq, coeff_mul_sep, c1_const S hS 1, zero_mul]

theorem coeff_xxy (S T : Finset (Fin 5)) (hT : 2 ≤ T.card)
    (i j k : Fin 5) :
    coeff S T (fun z => z.1 i * z.1 j * z.2 k) = 0 := by
  have heq : (fun z : Pair => z.1 i * z.1 j * z.2 k)
      = (fun z => (fun x => x i * x j) z.1 * (fun y => y k) z.2) := rfl
  rw [heq, coeff_mul_sep, c1_var T hT k, mul_zero]

theorem coeff_xyy (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (i j k : Fin 5) :
    coeff S T (fun z => z.1 i * (z.2 j * z.2 k)) = 0 := by
  have heq : (fun z : Pair => z.1 i * (z.2 j * z.2 k))
      = (fun z => (fun x => x i) z.1 * (fun y => y j * y k) z.2) := rfl
  rw [heq, coeff_mul_sep, c1_var S hS i, zero_mul]

/-- If the coefficient of `f` and of every variable times `f`
vanishes at `(S, T)`, so does the coefficient of any affine form
times `f`: expand the affine form into monomials. -/
theorem coeff_mul_Af_of_van (S T : Finset (Fin 5)) (p : Par) (f : Fun)
    (h0 : coeff S T f = 0)
    (hx : ∀ i, coeff S T (fun z => z.1 i * f z) = 0)
    (hy : ∀ i, coeff S T (fun z => z.2 i * f z) = 0) :
    coeff S T (fun z => Af p z * f z) = 0 := by
  have heq : (fun z => Af p z * f z)
      = (fun z => (∑ j, p.1 j * (z.1 j * f z)
          + p.2.1 j * (z.2 j * f z)) + p.2.2 * f z) := by
    funext z
    show ((∑ j, p.1 j * z.1 j + p.2.1 j * z.2 j) + p.2.2) * f z = _
    rw [add_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  rw [heq, coeff_add, coeff_sum, coeff_mul_const, h0, mul_zero, add_zero]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_add, coeff_mul_const, coeff_mul_const, hx j, hy j]
  simp

theorem coeff_Af (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 1 ≤ T.card) (p : Par) :
    coeff S T (fun z => Af p z) = 0 := by
  have heq : (fun z => Af p z)
      = (fun z => Af p z * (fun _ => (1 : ZMod 2)) z) :=
    funext fun z => by simp
  rw [heq]
  apply coeff_mul_Af_of_van
  · exact coeff_const_pair S T (Finset.card_pos.mp (by omega)) 1
  · intro i
    simpa using coeff_xvar S T hS i
  · intro i
    simpa using coeff_yvar S T (Finset.card_pos.mp (by omega)) i

theorem coeff_xvar_mul_Af (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 1 ≤ T.card) (i : Fin 5) (p : Par) :
    coeff S T (fun z => z.1 i * Af p z) = 0 := by
  have heq : (fun z : Pair => z.1 i * Af p z)
      = (fun z => Af p z * (fun w => w.1 i) z) :=
    funext fun z => by ring
  rw [heq]
  apply coeff_mul_Af_of_van
  · exact coeff_xvar S T hS i
  · intro j
    exact coeff_xx S T (Finset.card_pos.mp hT) j i
  · intro j
    show coeff S T (fun z => z.2 j * z.1 i) = 0
    have heq2 : (fun z : Pair => z.2 j * z.1 i)
        = (fun z => z.1 i * z.2 j) :=
      funext fun z => mul_comm _ _
    rw [heq2]
    exact coeff_xy S T hS i j

theorem coeff_yvar_mul_Af (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 1 ≤ T.card) (i : Fin 5) (p : Par) :
    coeff S T (fun z => z.2 i * Af p z) = 0 := by
  have heq : (fun z : Pair => z.2 i * Af p z)
      = (fun z => Af p z * (fun w => w.2 i) z) :=
    funext fun z => by ring
  rw [heq]
  apply coeff_mul_Af_of_van
  · exact coeff_yvar S T (Finset.card_pos.mp (by omega)) i
  · intro j
    exact coeff_xy S T hS j i
  · intro j
    exact coeff_yy S T (Finset.card_pos.mp (by omega)) j i

theorem coeff_Af_mul_Af (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 1 ≤ T.card) (p q : Par) :
    coeff S T (fun z => Af p z * Af q z) = 0 :=
  coeff_mul_Af_of_van S T p (fun z => Af q z)
    (coeff_Af S T hS hT q)
    (fun i => coeff_xvar_mul_Af S T hS hT i q)
    (fun i => coeff_yvar_mul_Af S T hS hT i q)

theorem coeff_xx_mul_Af (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 2 ≤ T.card) (p : Par) (i j : Fin 5) :
    coeff S T (fun z => Af p z * (z.1 i * z.1 j)) = 0 := by
  apply coeff_mul_Af_of_van
  · exact coeff_xx S T (Finset.card_pos.mp (by omega)) i j
  · intro k
    show coeff S T (fun z => z.1 k * (z.1 i * z.1 j)) = 0
    have heq : (fun z : Pair => z.1 k * (z.1 i * z.1 j))
        = (fun z => z.1 k * z.1 i * z.1 j) :=
      funext fun z => by ring
    rw [heq]
    exact coeff_xxx S T (Finset.card_pos.mp (by omega)) k i j
  · intro k
    show coeff S T (fun z => z.2 k * (z.1 i * z.1 j)) = 0
    have heq : (fun z : Pair => z.2 k * (z.1 i * z.1 j))
        = (fun z => z.1 i * z.1 j * z.2 k) :=
      funext fun z => by ring
    rw [heq]
    exact coeff_xxy S T hT i j k

theorem coeff_xy_mul_Af (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 2 ≤ T.card) (p : Par) (i j : Fin 5) :
    coeff S T (fun z => Af p z * (z.1 i * z.2 j)) = 0 := by
  apply coeff_mul_Af_of_van
  · exact coeff_xy S T hS i j
  · intro k
    show coeff S T (fun z => z.1 k * (z.1 i * z.2 j)) = 0
    have heq : (fun z : Pair => z.1 k * (z.1 i * z.2 j))
        = (fun z => z.1 k * z.1 i * z.2 j) :=
      funext fun z => by ring
    rw [heq]
    exact coeff_xxy S T hT k i j
  · intro k
    show coeff S T (fun z => z.2 k * (z.1 i * z.2 j)) = 0
    have heq : (fun z : Pair => z.2 k * (z.1 i * z.2 j))
        = (fun z => z.1 i * (z.2 k * z.2 j)) :=
      funext fun z => by ring
    rw [heq]
    exact coeff_xyy S T hS i k j

theorem coeff_yy_mul_Af (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 2 ≤ T.card) (p : Par) (i j : Fin 5) :
    coeff S T (fun z => Af p z * (z.2 i * z.2 j)) = 0 := by
  apply coeff_mul_Af_of_van
  · exact coeff_yy S T (Finset.card_pos.mp (by omega)) i j
  · intro k
    exact coeff_xyy S T hS k i j
  · intro k
    show coeff S T (fun z => z.2 k * (z.2 i * z.2 j)) = 0
    have heq : (fun z : Pair => z.2 k * (z.2 i * z.2 j))
        = (fun z => z.2 k * z.2 i * z.2 j) :=
      funext fun z => by ring
    rw [heq]
    exact coeff_yyy S T (Finset.card_pos.mp (by omega)) k i j

theorem coeff_xvar_mul_Af_mul_Af (S T : Finset (Fin 5))
    (hS : 2 ≤ S.card) (hT : 2 ≤ T.card) (i : Fin 5) (p q : Par) :
    coeff S T (fun z => z.1 i * (Af p z * Af q z)) = 0 := by
  have heq : (fun z : Pair => z.1 i * (Af p z * Af q z))
      = (fun z => Af p z * (z.1 i * Af q z)) :=
    funext fun z => by ring
  rw [heq]
  apply coeff_mul_Af_of_van
  · exact coeff_xvar_mul_Af S T hS (by omega) i q
  · intro j
    show coeff S T (fun z => z.1 j * (z.1 i * Af q z)) = 0
    have heq2 : (fun z : Pair => z.1 j * (z.1 i * Af q z))
        = (fun z => Af q z * (z.1 j * z.1 i)) :=
      funext fun z => by ring
    rw [heq2]
    exact coeff_xx_mul_Af S T hS hT q j i
  · intro j
    show coeff S T (fun z => z.2 j * (z.1 i * Af q z)) = 0
    have heq2 : (fun z : Pair => z.2 j * (z.1 i * Af q z))
        = (fun z => Af q z * (z.1 i * z.2 j)) :=
      funext fun z => by ring
    rw [heq2]
    exact coeff_xy_mul_Af S T hS hT q i j

theorem coeff_yvar_mul_Af_mul_Af (S T : Finset (Fin 5))
    (hS : 2 ≤ S.card) (hT : 2 ≤ T.card) (i : Fin 5) (p q : Par) :
    coeff S T (fun z => z.2 i * (Af p z * Af q z)) = 0 := by
  have heq : (fun z : Pair => z.2 i * (Af p z * Af q z))
      = (fun z => Af p z * (z.2 i * Af q z)) :=
    funext fun z => by ring
  rw [heq]
  apply coeff_mul_Af_of_van
  · exact coeff_yvar_mul_Af S T hS (by omega) i q
  · intro j
    show coeff S T (fun z => z.1 j * (z.2 i * Af q z)) = 0
    have heq2 : (fun z : Pair => z.1 j * (z.2 i * Af q z))
        = (fun z => Af q z * (z.1 j * z.2 i)) :=
      funext fun z => by ring
    rw [heq2]
    exact coeff_xy_mul_Af S T hS hT q j i
  · intro j
    show coeff S T (fun z => z.2 j * (z.2 i * Af q z)) = 0
    have heq2 : (fun z : Pair => z.2 j * (z.2 i * Af q z))
        = (fun z => Af q z * (z.2 j * z.2 i)) :=
      funext fun z => by ring
    rw [heq2]
    exact coeff_yy_mul_Af S T hS hT q j i

/-- A one-gate function has vanishing coefficient at every
`(S, T)` with `|S| ≥ 2` and `T` nonempty; in particular all its
cubic coefficients of the shape `x_a x_b y_c` vanish. -/
theorem coeff_G1 (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 1 ≤ T.card) (f : Fun) (hf : G1 f) : coeff S T f = 0 := by
  obtain ⟨a, b, u, h1⟩ := hf
  have hf' : f = (fun z => Af u z + Af a z * Af b z) := funext h1
  rw [hf', coeff_add, coeff_Af S T hS hT u,
    coeff_Af_mul_Af S T hS hT a b, add_zero]

theorem coeff_xvar_mul_G1 (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 2 ≤ T.card) (i : Fin 5) (g : Fun) (hg : G1 g) :
    coeff S T (fun z => z.1 i * g z) = 0 := by
  obtain ⟨a, b, u, h1⟩ := hg
  have heq : (fun z => z.1 i * g z)
      = (fun z => z.1 i * Af u z + z.1 i * (Af a z * Af b z)) :=
    funext fun z => by rw [h1 z]; ring
  rw [heq, coeff_add, coeff_xvar_mul_Af S T hS (by omega) i u,
    coeff_xvar_mul_Af_mul_Af S T hS hT i a b, add_zero]

theorem coeff_yvar_mul_G1 (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 2 ≤ T.card) (i : Fin 5) (g : Fun) (hg : G1 g) :
    coeff S T (fun z => z.2 i * g z) = 0 := by
  obtain ⟨a, b, u, h1⟩ := hg
  have heq : (fun z => z.2 i * g z)
      = (fun z => z.2 i * Af u z + z.2 i * (Af a z * Af b z)) :=
    funext fun z => by rw [h1 z]; ring
  rw [heq, coeff_add, coeff_yvar_mul_Af S T hS (by omega) i u,
    coeff_yvar_mul_Af_mul_Af S T hS hT i a b, add_zero]

theorem coeff_Af_mul_G1 (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 2 ≤ T.card) (p : Par) (g : Fun) (hg : G1 g) :
    coeff S T (fun z => Af p z * g z) = 0 :=
  coeff_mul_Af_of_van S T p g
    (coeff_G1 S T hS (by omega) g hg)
    (fun i => coeff_xvar_mul_G1 S T hS hT i g hg)
    (fun i => coeff_yvar_mul_G1 S T hS hT i g hg)

/-- A general two-gate function has vanishing coefficient at every
`(S, T)` with `|S| ≥ 2` and `|T| ≥ 2`; in particular all its
quartic coefficients of the shape `x_a x_b y_c y_d` vanish. The
second gate expands, using `g * g = g`, into terms of degree at
most three. -/
theorem coeff_G2 (S T : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (hT : 2 ≤ T.card) (f : Fun) (hf : G2 f) : coeff S T f = 0 := by
  obtain ⟨g, hg, a, b, u, s, t, r, h1⟩ := hf
  have hgb : coeff S T (fun z => g z * Af b z) = 0 := by
    have heq2 : (fun z : Pair => g z * Af b z)
        = (fun z => Af b z * g z) :=
      funext fun z => mul_comm _ _
    rw [heq2]
    exact coeff_Af_mul_G1 S T hS hT b g hg
  have heq : f = (fun z => Af u z + r * g z
      + (Af a z * Af b z + t * (Af a z * g z)
        + (s * (g z * Af b z) + (s * t) * g z))) := by
    funext z
    rw [h1 z]
    have hgg := sq_self (g z)
    linear_combination (s * t) * hgg
  rw [heq, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add,
    coeff_Af S T hS (by omega) u,
    coeff_mul_const, coeff_G1 S T hS (by omega) g hg,
    coeff_Af_mul_Af S T hS (by omega) a b,
    coeff_mul_const, coeff_Af_mul_G1 S T hS hT a g hg,
    coeff_mul_const, hgb,
    coeff_mul_const, coeff_G1 S T hS (by omega) g hg]
  simp

theorem c1_h (i : Fin 5) :
    c1 {i + 1, i + 2} (fun x => h x i) = 1 := by
  fin_cases i <;> decide

theorem c1_add (S : Finset (Fin 5)) (φ ψ : Row → ZMod 2) :
    c1 S (fun x => φ x + ψ x) = c1 S φ + c1 S ψ := by
  simp [c1, Finset.sum_add_distrib]

theorem c1_sum (S : Finset (Fin 5)) (G' : Fin 5 → Row → ZMod 2) :
    c1 S (fun x => ∑ i, G' i x) = ∑ i, c1 S (G' i) := by
  simp only [c1]
  exact Finset.sum_comm

theorem c1_var_single (k j : Fin 5) :
    c1 {k} (fun y => y j) = if j = k then 1 else 0 := by
  fin_cases k <;> fin_cases j <;> decide

theorem c1_Ay (p : Row × ZMod 2) (k : Fin 5) :
    c1 {k} (Ay p) = p.1 k := by
  have heq : Ay p = (fun y => (∑ j, p.1 j * y j) + p.2) :=
    funext fun y => Ay_eq p y
  rw [heq, c1_add, c1_sum,
    c1_const {k} (by simp) p.2, add_zero]
  rw [Finset.sum_eq_single k]
  · show c1 {k} (fun y => p.1 k * y k) = p.1 k
    rw [c1_mul_const, c1_var_single k k]
    simp
  · intro j _ hj
    show c1 {k} (fun y => p.1 j * y j) = 0
    rw [c1_mul_const, c1_var_single k j, if_neg hj, mul_zero]
  · simp

theorem card_pair (i : Fin 5) :
    ({i + 1, i + 2} : Finset (Fin 5)).card = 2 := by
  fin_cases i <;> decide

/-- The cubic coefficient of `x_{i+1} x_{i+2} y_k` in the
cross-row gated output is exactly the gating coefficient at `k`. -/
theorem coeff_F1 (i : Fin 5) (p : Row × ZMod 2) (k : Fin 5) :
    coeff {i + 1, i + 2} {k} (F1 i p) = p.1 k := by
  have hsep := coeff_mul_sep {i + 1, i + 2} {k} (fun x => h x i) (Ay p)
  rw [c1_h i, c1_Ay p k, one_mul] at hsep
  exact hsep

/-- The quartic coefficient of `x_{i+1} x_{i+2} y_{j+1} y_{j+2}`
in the chi-times-chi cross-row product is `1`. -/
theorem coeff_F2 (i j : Fin 5) :
    coeff {i + 1, i + 2} {j + 1, j + 2} (F2 i j) = 1 := by
  have hsep := coeff_mul_sep {i + 1, i + 2} {j + 1, j + 2}
    (fun x => h x i) (fun y => h y j)
  rw [c1_h i, c1_h j, mul_one] at hsep
  exact hsep

theorem exists_mask_one (p : Row × ZMod 2) (hp : p.1 ≠ 0) :
    ∃ k, p.1 k = 1 := by
  have hex : ∃ k, p.1 k ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hp (funext hc)
  obtain ⟨k, hk⟩ := hex
  rcases zmod2_cases (p.1 k) with h0 | h1
  · exact absurd h0 hk
  · exact ⟨k, h1⟩

/-- If the gating form on the other row is nonconstant, the
cross-row gated output needs more than one AND gate. -/
theorem notG1_F1 (i : Fin 5) (p : Row × ZMod 2) (hp : p.1 ≠ 0) :
    ¬ G1 (F1 i p) := by
  obtain ⟨k, hk⟩ := exists_mask_one p hp
  intro hg
  have hc := coeff_G1 {i + 1, i + 2} {k} (card_pair i).ge
    (by simp) _ hg
  rw [coeff_F1 i p k, hk] at hc
  exact one_ne_zero hc

/-- If the gating form on the other row is constant, the
cross-row gated output costs at most one AND gate. -/
theorem G1_F1_of (i : Fin 5) (p : Row × ZMod 2) (hp : p.1 = 0) :
    G1 (F1 i p) := by
  rcases zmod2_cases p.2 with hc | hc
  · refine ⟨(0, 0, 0), (0, 0, 0), (0, 0, 0), fun z => ?_⟩
    show h z.1 i * Ay p z.2 = _
    have hAy : Ay p z.2 = 0 := by
      rw [Ay_eq, hp, hc]
      simp
    rw [hAy]
    simp [Af_const]
  · refine ⟨(Pi.single (i + 1) 1, 0, 0), (Pi.single (i + 2) 1, 0, 0),
      (Pi.single i 1, 0, 0) + (Pi.single (i + 2) 1, 0, 0),
      fun z => ?_⟩
    show h z.1 i * Ay p z.2 = _
    have hAy : Ay p z.2 = 1 := by
      rw [Ay_eq, hp, hc]
      simp
    rw [hAy]
    simp only [Af_add, Af_single_x]
    rw [h_eq]
    ring

/-- Every cross-row gated chi output costs at most two AND gates:
the chi correction term is the first gate, the cross-row gating
product the second. -/
theorem G2_F1 (i : Fin 5) (p : Row × ZMod 2) : G2 (F1 i p) := by
  refine ⟨fun z => z.1 (i + 1) * z.1 (i + 2), ?_,
    (Pi.single i 1, 0, 0) + (Pi.single (i + 2) 1, 0, 0),
    (0, p.1, p.2), (0, 0, 0), 1, 0, 0, fun z => ?_⟩
  · exact ⟨(Pi.single (i + 1) 1, 0, 0), (Pi.single (i + 2) 1, 0, 0),
      (0, 0, 0), fun z => by simp [Af_single_x, Af_const]⟩
  · show h z.1 i * Ay p z.2 = _
    simp only [Af_add, Af_single_x, Af_const, Af_y_param]
    rw [h_eq]
    ring

theorem F1_zero_iff (i : Fin 5) (p : Row × ZMod 2) :
    (∀ x y, h x i * Ay p y = 0) ↔ p = 0 := by
  constructor
  · intro hz
    by_contra hp
    obtain ⟨x, y, hxy⟩ : ∃ x y, h x i * Ay p y = 1 := by
      by_cases hmask : p.1 = 0
      · have hc : p.2 = 1 := by
          rcases zmod2_cases p.2 with h0 | h1
          · exfalso
            exact hp (Prod.ext hmask h0)
          · exact h1
        refine ⟨Pi.single i 1, 0, ?_⟩
        rw [h_single_self, Ay_zero_row, hc]
        decide
      · obtain ⟨k, hk⟩ := exists_mask_one p hmask
        by_cases hc : p.2 = 0
        · refine ⟨Pi.single i 1, Pi.single k 1, ?_⟩
          rw [h_single_self, Ay_single, hk, hc]
          decide
        · have hc1 : p.2 = 1 := by
            rcases zmod2_cases p.2 with h0 | h1
            · exact absurd h0 hc
            · exact h1
          refine ⟨Pi.single i 1, 0, ?_⟩
          rw [h_single_self, Ay_zero_row, hc1]
          decide
    rw [hz x y] at hxy
    exact zero_ne_one hxy
  · intro hp x y
    rw [hp]
    simp [Ay_eq]

/-- The chi-times-chi cross-row product costs at most three AND
gates: the two chi correction terms, then the cross-row product. -/
theorem G3_F2 (i j : Fin 5) : G3 (F2 i j) := by
  refine ⟨fun z => z.1 (i + 1) * z.1 (i + 2),
    fun z => z.2 (j + 1) * z.2 (j + 2), ?_, ?_,
    (Pi.single i 1, 0, 0) + (Pi.single (i + 2) 1, 0, 0),
    (0, Pi.single j 1, 0) + (0, Pi.single (j + 2) 1, 0),
    (0, 0, 0), fun z => ?_⟩
  · exact ⟨(Pi.single (i + 1) 1, 0, 0), (Pi.single (i + 2) 1, 0, 0),
      (0, 0, 0), fun z => by simp [Af_single_x, Af_const]⟩
  · exact ⟨(0, Pi.single (j + 1) 1, 0), (0, Pi.single (j + 2) 1, 0),
      (0, 0, 0), fun z => by simp [Af_single_y, Af_const]⟩
  · show h z.1 i * h z.2 j = _
    simp only [Af_add, Af_single_x, Af_single_y, Af_const]
    rw [h_eq, h_eq]
    ring

/-- The chi-times-chi cross-row product needs more than two AND
gates, for the general two-gate form: its quartic coefficient
`x_{i+1} x_{i+2} y_{j+1} y_{j+2}` is `1`. -/
theorem notG2_F2 (i j : Fin 5) : ¬ G2 (F2 i j) := by
  intro hg
  have hc := coeff_G2 {i + 1, i + 2} {j + 1, j + 2}
    (card_pair i).ge (card_pair j).ge _ hg
  rw [coeff_F2 i j] at hc
  exact one_ne_zero hc


end Contribution

namespace Probe

theorem S1 : (let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × V × ZMod 2) (z : V × V) =>
      (∑ j, p.1 j * z.1 j + p.2.1 j * z.2 j) + p.2.2
    ∀ (p : V × V × ZMod 2) (z : V × V), Aff p z = Contribution.Af p z) :=
  fun p z => rfl

theorem S2 : (let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × V × ZMod 2) (z : V × V) =>
      (∑ j, p.1 j * z.1 j + p.2.1 j * z.2 j) + p.2.2
    let One := fun (f : V × V → ZMod 2) =>
      ∃ a b u, ∀ z, f z = Aff u z + Aff a z * Aff b z
    ∀ f, One f ↔ Contribution.G1 f) :=
  fun f => Iff.rfl

theorem S3 : (let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × V × ZMod 2) (z : V × V) =>
      (∑ j, p.1 j * z.1 j + p.2.1 j * z.2 j) + p.2.2
    let One := fun (f : V × V → ZMod 2) =>
      ∃ a b u, ∀ z, f z = Aff u z + Aff a z * Aff b z
    let Two := fun (f : V × V → ZMod 2) =>
      ∃ g, One g ∧ ∃ a b u s t r, ∀ z,
        f z = Aff u z + r * g z
          + (Aff a z + s * g z) * (Aff b z + t * g z)
    ∀ f, Two f ↔ Contribution.G2 f) :=
  fun f => Iff.rfl

theorem S4 : (let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × V × ZMod 2) (z : V × V) =>
      (∑ j, p.1 j * z.1 j + p.2.1 j * z.2 j) + p.2.2
    let One := fun (f : V × V → ZMod 2) =>
      ∃ a b u, ∀ z, f z = Aff u z + Aff a z * Aff b z
    let Three := fun (f : V × V → ZMod 2) =>
      ∃ g1 g2, One g1 ∧ One g2 ∧ ∃ a b u, ∀ z,
        f z = Aff u z + (Aff a z + g1 z) * (Aff b z + g2 z)
    ∀ f, Three f ↔ Contribution.G3 f) :=
  fun f => Iff.rfl

theorem S5 : (let V := Fin 5 → ZMod 2
    let hh := fun (x : V) (i : Fin 5) =>
      x i + (1 + x (i + 1)) * x (i + 2)
    ∀ x i, hh x i = Contribution.h x i) :=
  fun x i => rfl

theorem S6 : (let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × V × ZMod 2) (z : V × V) =>
      (∑ j, p.1 j * z.1 j + p.2.1 j * z.2 j) + p.2.2
    let AffY := fun (p : V × ZMod 2) (y : V) => Aff (0, p.1, p.2) (0, y)
    ∀ p y, AffY p y = Contribution.Ay p y) :=
  fun p y => rfl

theorem S7 : (let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × V × ZMod 2) (z : V × V) =>
      (∑ j, p.1 j * z.1 j + p.2.1 j * z.2 j) + p.2.2
    let hh := fun (x : V) (i : Fin 5) =>
      x i + (1 + x (i + 1)) * x (i + 2)
    let AffY := fun (p : V × ZMod 2) (y : V) => Aff (0, p.1, p.2) (0, y)
    ∀ i p, (fun z => hh z.1 i * AffY p z.2) = Contribution.F1 i p) :=
  fun i p => rfl

-- Canon probes: full statement variants (proof by sorry, probe only)
theorem C0 :
    let V := Fin 5 → ZMod 2
    let Aff := fun (p : V × V × ZMod 2) (z : V × V) =>
      (∑ j, p.1 j * z.1 j + p.2.1 j * z.2 j) + p.2.2
    let One := fun (f : V × V → ZMod 2) =>
      ∃ a b u, ∀ z, f z = Aff u z + Aff a z * Aff b z
    let Two := fun (f : V × V → ZMod 2) =>
      ∃ g, One g ∧ ∃ a b u s t r, ∀ z,
        f z = Aff u z + r * g z
          + (Aff a z + s * g z) * (Aff b z + t * g z)
    let Three := fun (f : V × V → ZMod 2) =>
      ∃ g1 g2, One g1 ∧ One g2 ∧ ∃ a b u, ∀ z,
        f z = Aff u z + (Aff a z + g1 z) * (Aff b z + g2 z)
    let hh := fun (x : V) (i : Fin 5) =>
      x i + (1 + x (i + 1)) * x (i + 2)
    let AffY := fun (p : V × ZMod 2) (y : V) => Aff (0, p.1, p.2) (0, y)
    (∀ i p, ((∀ x y, hh x i * AffY p y = 0) ↔ p = 0)
      ∧ (One (fun z => hh z.1 i * AffY p z.2) ↔ p.1 = 0)
      ∧ Two (fun z => hh z.1 i * AffY p z.2))
    ∧ (∀ i j, Three (fun z => hh z.1 i * hh z.2 j)
      ∧ ¬ Two (fun z => hh z.1 i * hh z.2 j))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2)) := by sorry

theorem C1 :
    let Z2 := ZMod 2
    let F5 := Fin 5
    let V := F5 → Z2
    let Aff := fun (p : V × V × Z2) (z : V × V) =>
      (∑ j, p.1 j * z.1 j + p.2.1 j * z.2 j) + p.2.2
    let One := fun (f : V × V → Z2) =>
      ∃ a b u, ∀ z, f z = Aff u z + Aff a z * Aff b z
    let Two := fun (f : V × V → Z2) =>
      ∃ g, One g ∧ ∃ a b u s t r, ∀ z,
        f z = Aff u z + r * g z
          + (Aff a z + s * g z) * (Aff b z + t * g z)
    let Three := fun (f : V × V → Z2) =>
      ∃ g1 g2, One g1 ∧ One g2 ∧ ∃ a b u, ∀ z,
        f z = Aff u z + (Aff a z + g1 z) * (Aff b z + g2 z)
    let hh := fun (x : V) (i : F5) =>
      x i + (1 + x (i + 1)) * x (i + 2)
    let AffY := fun (p : V × Z2) (y : V) => Aff (0, p.1, p.2) (0, y)
    (∀ i p, ((∀ x y, hh x i * AffY p y = 0) ↔ p = 0)
      ∧ (One (fun z => hh z.1 i * AffY p z.2) ↔ p.1 = 0)
      ∧ Two (fun z => hh z.1 i * AffY p z.2))
    ∧ (∀ i j, Three (fun z => hh z.1 i * hh z.2 j)
      ∧ ¬ Two (fun z => hh z.1 i * hh z.2 j))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2)) := by sorry

theorem C2 :
    let Z2 := ZMod 2
    let F5 := Fin 5
    let V := F5 → Z2
    let add := fun (a b : Z2) => a + b
    let mul := fun (a b : Z2) => a * b
    let Aff := fun (p : V × V × Z2) (z : V × V) =>
      add (∑ j, add (mul (p.1 j) (z.1 j)) (mul (p.2.1 j) (z.2 j))) p.2.2
    let One := fun (f : V × V → Z2) =>
      ∃ a b u, ∀ z, f z = add (Aff u z) (mul (Aff a z) (Aff b z))
    let Two := fun (f : V × V → Z2) =>
      ∃ g, One g ∧ ∃ a b u s t r, ∀ z,
        f z = add (add (Aff u z) (mul r (g z)))
          (mul (add (Aff a z) (mul s (g z)))
            (add (Aff b z) (mul t (g z))))
    let Three := fun (f : V × V → Z2) =>
      ∃ g1 g2, One g1 ∧ One g2 ∧ ∃ a b u, ∀ z,
        f z = add (Aff u z)
          (mul (add (Aff a z) (g1 z)) (add (Aff b z) (g2 z)))
    let hh := fun (x : V) (i : F5) =>
      add (x i) (mul (add 1 (x (i + 1))) (x (i + 2)))
    let AffY := fun (p : V × Z2) (y : V) => Aff (0, p.1, p.2) (0, y)
    (∀ i p, ((∀ x y, mul (hh x i) (AffY p y) = 0) ↔ p = 0)
      ∧ (One (fun z => mul (hh z.1 i) (AffY p z.2)) ↔ p.1 = 0)
      ∧ Two (fun z => mul (hh z.1 i) (AffY p z.2)))
    ∧ (∀ i j, Three (fun z => mul (hh z.1 i) (hh z.2 j))
      ∧ ¬ Two (fun z => mul (hh z.1 i) (hh z.2 j)))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2)) := by sorry

theorem C3 :
    let Z2 := ZMod 2
    let F5 := Fin 5
    let V := F5 → Z2
    let add := fun (a b : Z2) => a + b
    let mul := fun (a b : Z2) => a * b
    let Aff := fun (p : V × V × Z2) (z : V × V) =>
      add (∑ j, add (mul (p.1 j) (z.1 j)) (mul (p.2.1 j) (z.2 j))) p.2.2
    let One := fun (f : V × V → Z2) =>
      ∃ a b u, ∀ z, f z = add (Aff u z) (mul (Aff a z) (Aff b z))
    let Two := fun (f : V × V → Z2) =>
      ∃ g, One g ∧ ∃ a b u s t r, ∀ z,
        f z = add (add (Aff u z) (mul r (g z)))
          (mul (add (Aff a z) (mul s (g z)))
            (add (Aff b z) (mul t (g z))))
    let Three := fun (f : V × V → Z2) =>
      ∃ g1 g2, One g1 ∧ One g2 ∧ ∃ a b u, ∀ z,
        f z = add (Aff u z)
          (mul (add (Aff a z) (g1 z)) (add (Aff b z) (g2 z)))
    let hh := fun (x : V) (i : F5) =>
      add (x i) (mul (add 1 (x (i + 1))) (x (i + 2)))
    (∀ i p, let f := fun z => mul (hh z.1 i) (Aff (0, p.1, p.2) z)
      (f = 0 ↔ p = 0) ∧ (One f ↔ p.1 = 0) ∧ Two f)
    ∧ (∀ i j, let f := fun z => mul (hh z.1 i) (hh z.2 j)
      Three f ∧ ¬ Two f)
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.chi A).a0
          = A.a0 ^^^ (~~~A.a1 &&& A.a2)) := by sorry

end Probe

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
  | some info => logInfo m!"CANON {n.getId} {10 + canonSize info.type}"
  | none => logError m!"not found {n.getId}"
#canon_size Probe.C0
#canon_size Probe.C1
#canon_size Probe.C2
#canon_size Probe.C3
