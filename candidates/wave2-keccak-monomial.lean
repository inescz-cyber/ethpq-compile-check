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

/-- Chi output bit at position `i` of one row. -/
def h (x : Row) (i : Fin 5) := x i + (1 + x (i + 1)) * x (i + 2)

/-- Joint readout of a family of outputs with helpers indexed by
`ι`, ordered by `lt`: each helper is a product of two affine forms
in the inputs and the earlier helpers (coefficients of helpers not
earlier than `t` vanish), and each output is an affine form in the
inputs and all helpers (affine/XOR operations are free, each
helper is one AND gate). -/
def Joint {ι κ : Type} [Fintype ι] (lt : ι → ι → Prop)
    (Fam : κ → RowFun) : Prop :=
  ∃ g : ι → RowFun,
    (∀ t, ∃ a b : (Row × ZMod 2) × (ι → ZMod 2),
      (∀ t', ¬ lt t' t → a.2 t' = 0)
        ∧ (∀ t', ¬ lt t' t → b.2 t' = 0)
        ∧ ∀ x, g t x = (A a.1 x + ∑ t', a.2 t' * g t' x)
            * (A b.1 x + ∑ t', b.2 t' * g t' x)) ∧
    ∃ R : κ → (Row × ZMod 2) × (ι → ZMod 2),
      ∀ s x, Fam s x = A (R s).1 x + ∑ t, (R s).2 t * g t x

/-- Lexicographic order on block/position helper indices. -/
def lexlt (s t : Fin 4 × Fin 5) : Prop :=
  s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2 < t.2)

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

theorem mul_two_zmod2 (a : ZMod 2) : a * 2 = 0 := by
  revert a
  decide

theorem mul_three_zmod2 (a : ZMod 2) : a * 3 = a := by
  revert a
  decide

theorem mul_two_nat (a : ZMod 2) : a * (2 : ℕ) = 0 := by
  revert a
  decide

theorem mul_three_nat (a : ZMod 2) : a * (3 : ℕ) = a := by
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

theorem sum_single_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : ι) (g : ι → RowFun) (x : Row) :
    (∑ t', (Pi.single s 1 : ι → ZMod 2) t' * g t' x) = g s x := by
  rw [Finset.sum_eq_single s]
  · simp [Pi.single_apply]
  · intro t' _ ht'
    rw [Pi.single_apply, if_neg ht']
    simp
  · simp

theorem single_eq_zero_of_not_lt {ι : Type} [DecidableEq ι]
    {lt : ι → ι → Prop} {s t : ι} (hst : lt s t) :
    ∀ t', ¬ lt t' t → (Pi.single s 1 : ι → ZMod 2) t' = 0 := by
  intro t' ht'
  rw [Pi.single_apply]
  split_ifs with heq
  · subst heq
    exact absurd hst ht'
  · rfl

/-- ANF coefficient extraction: sum over inputs supported inside
`S`. For `|S| ≥ 2` affine forms have vanishing coefficient, and
for `|S| = 2, 3` this reads off the quadratic/cubic monomial
coefficient. -/
def coeff (S : Finset (Fin 5)) (f : RowFun) : ZMod 2 :=
  ∑ x ∈ univ.filter (fun x => ∀ i, i ∉ S → x i = 0), f x

theorem coeff_add (S : Finset (Fin 5)) (f g : RowFun) :
    coeff S (fun x => f x + g x) = coeff S f + coeff S g := by
  simp [coeff, Finset.sum_add_distrib]

theorem coeff_mul_const (S : Finset (Fin 5)) (d : ZMod 2)
    (f : RowFun) :
    coeff S (fun x => d * f x) = d * coeff S f := by
  simp [coeff, Finset.mul_sum]

theorem coeff_sum {ι : Type} [Fintype ι] (S : Finset (Fin 5))
    (G : ι → RowFun) :
    coeff S (fun x => ∑ i, G i x) = ∑ i, coeff S (G i) := by
  simp only [coeff]
  exact Finset.sum_comm

theorem coeff_const (S : Finset (Fin 5)) (hS : S.Nonempty)
    (d : ZMod 2) : coeff S (fun _ => d) = 0 := by
  have h1 : coeff S (fun _ => (1 : ZMod 2)) = 0 := by
    revert S hS
    decide
  have he : (fun _ : Row => d) = (fun _ => d * (1 : ZMod 2)) := by
    funext x
    simp
  rw [he, coeff_mul_const, h1, mul_zero]

theorem coeff_var (S : Finset (Fin 5)) (hS : 2 ≤ S.card)
    (i : Fin 5) : coeff S (fun x => x i) = 0 := by
  revert S i hS
  decide

theorem coeff_lin (S : Finset (Fin 5)) (hS : 2 ≤ S.card) (a : Row) :
    coeff S (fun x => L a x) = 0 := by
  have h1 : (fun x => L a x) = (fun x => ∑ i, a i * x i) := rfl
  rw [h1, coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_mul_const, coeff_var S hS i, mul_zero]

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

/-- Joint readout restricts to any subfamily. -/
theorem Joint_mono {ι κ κ' : Type} [Fintype ι] (lt : ι → ι → Prop)
    (Fam : κ → RowFun) (φ : κ' → κ) (hJ : Joint lt Fam) :
    Joint lt (fun s => Fam (φ s)) := by
  obtain ⟨g, hg, R, hR⟩ := hJ
  exact ⟨g, hg, fun s => R (φ s), fun s x => hR (φ s) x⟩

/-- Lower bound: if `κ` selected outputs have coefficient vectors
(at sets `S t`, `|S t| ≥ 2`, so affine readout parts vanish) that
no nonzero weight vector `w` annihilates, then no joint readout
with fewer than `|κ|` helpers exists, for arbitrary helpers: the
readout coefficient vectors lie in the span of the helper
coefficient vectors, and a nonzero annihilator of fewer than
`|κ|` helper vectors exists by counting. -/
theorem not_joint_of_basis {ι κ : Type} [Fintype ι] [Fintype κ]
    (lt : ι → ι → Prop) (Fam : κ → RowFun)
    (S : κ → Finset (Fin 5)) (hS : ∀ t, 2 ≤ (S t).card)
    (hcard : Fintype.card ι < Fintype.card κ)
    (hindep : ∀ w : κ → ZMod 2, w ≠ 0 →
      ∃ s, (∑ t, w t * coeff (S t) (Fam s)) ≠ 0) :
    ¬ Joint lt Fam := by
  intro hJ
  obtain ⟨g, -, R, hR⟩ := hJ
  classical
  have hcard2 : Fintype.card (ι → ZMod 2)
      < Fintype.card (κ → ZMod 2) := by
    have e1 : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
      simp [Fintype.card_pi]
    have e2 : Fintype.card (κ → ZMod 2) = 2 ^ Fintype.card κ := by
      simp [Fintype.card_pi]
    rw [e1, e2]
    exact pow_lt_pow_right₀ one_lt_two hcard
  obtain ⟨w, w', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun w t => ∑ s, w s * coeff (S s) (g t)) hcard2
  set d := w + w' with hd
  have hd0 : d ≠ 0 := by
    intro hd0
    apply hne
    funext s
    have h1 : w s + w' s = 0 := by
      have := congrFun hd0 s
      simpa [hd] using this
    rcases zmod2_cases (w s) with h0 | h0 <;>
      rcases zmod2_cases (w' s) with h1' | h1' <;>
      simp [h0, h1'] at h1 ⊢
  have hdg : ∀ t, (∑ s, d s * coeff (S s) (g t)) = 0 := by
    intro t
    have h1 := congrFun heq t
    have h2 : (∑ s, d s * coeff (S s) (g t))
        = (∑ s, w s * coeff (S s) (g t))
          + (∑ s, w' s * coeff (S s) (g t)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      simp [hd, Pi.add_apply, add_mul]
    rw [h2, h1]
    exact add_self _
  obtain ⟨s, hs⟩ := hindep d hd0
  apply hs
  have hcoeff : ∀ t, coeff (S t) (Fam s)
      = ∑ u, (R s).2 u * coeff (S t) (g u) := by
    intro t
    have hfun : Fam s
        = fun x => A (R s).1 x + ∑ u, (R s).2 u * g u x :=
      funext fun x => hR s x
    rw [hfun, coeff_add, coeff_aff (S t) (hS t) (R s).1, zero_add,
      coeff_sum]
    apply Finset.sum_congr rfl
    intro u _
    exact coeff_mul_const (S t) ((R s).2 u) (g u)
  calc (∑ t, d t * coeff (S t) (Fam s))
      = ∑ u, (R s).2 u * (∑ t, d t * coeff (S t) (g u)) := by
        simp only [hcoeff, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ = 0 := by simp [hdg]

/-- The 20 quadratic/cubic monomial index sets: adjacent pairs,
distance-2 pairs, consecutive triples, skip triples. -/
def Sset (b : Fin 4) (j : Fin 5) : Finset (Fin 5) :=
  if b = 0 then {j + 1, j + 2}
  else if b = 1 then {j, j + 2}
  else if b = 2 then {j, j + 1, j + 2}
  else {j + 1, j + 2, j + 4}

def mon (S : Finset (Fin 5)) (x : Row) : ZMod 2 := ∏ j ∈ S, x j

theorem Sset_card (b : Fin 4) (j : Fin 5) : 2 ≤ (Sset b j).card := by
  fin_cases b <;> fin_cases j <;> decide

/-- Rank-1 basis outputs at fixed position `i`: chi_i gated by
`1, x_{i+1}, x_{i+2}, x_i, x_{i+3}, x_{i+4}`. -/
def basis1 (i : Fin 5) (s : Fin 6) : RowFun :=
  if s = 0 then fun x => h x i
  else if s = 1 then fun x => h x i * x (i + 1)
  else if s = 2 then fun x => h x i * x (i + 2)
  else if s = 3 then fun x => h x i * x i
  else if s = 4 then fun x => h x i * x (i + 3)
  else fun x => h x i * x (i + 4)

/-- Rank-1 coefficient sets. -/
def S1 (i : Fin 5) (t : Fin 6) : Finset (Fin 5) :=
  if t = 0 then {i + 1, i + 2}
  else if t = 1 then {i, i + 1}
  else if t = 2 then {i, i + 2}
  else if t = 3 then {i, i + 1, i + 2}
  else if t = 4 then {i + 1, i + 2, i + 3}
  else {i + 1, i + 2, i + 4}

theorem S1_card (i : Fin 5) (t : Fin 6) : 2 ≤ (S1 i t).card := by
  fin_cases i <;> fin_cases t <;> decide

theorem coeff_basis1_0 (i : Fin 5) (t : Fin 6) :
    coeff (S1 i t) (basis1 i 0) = if t = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases t <;> decide

theorem coeff_basis1_1 (i : Fin 5) (t : Fin 6) :
    coeff (S1 i t) (basis1 i 1) = if t = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases t <;> decide

theorem coeff_basis1_2 (i : Fin 5) (t : Fin 6) :
    coeff (S1 i t) (basis1 i 2)
      = if t = 0 ∨ t = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases t <;> decide

theorem coeff_basis1_3 (i : Fin 5) (t : Fin 6) :
    coeff (S1 i t) (basis1 i 3)
      = if t = 2 ∨ t = 3 then 1 else 0 := by
  fin_cases i <;> fin_cases t <;> decide

theorem coeff_basis1_4 (i : Fin 5) (t : Fin 6) :
    coeff (S1 i t) (basis1 i 4) = if t = 4 then 1 else 0 := by
  fin_cases i <;> fin_cases t <;> decide

theorem coeff_basis1_5 (i : Fin 5) (t : Fin 6) :
    coeff (S1 i t) (basis1 i 5) = if t = 5 then 1 else 0 := by
  fin_cases i <;> fin_cases t <;> decide

theorem hindep1 (i : Fin 5) (w : Fin 6 → ZMod 2) (hw : w ≠ 0) :
    ∃ s, (∑ t, w t * coeff (S1 i t) (basis1 i s)) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have e0 : w 0 = 0 := by
    have := hcon 0
    simpa [Fin.sum_univ_six, coeff_basis1_0] using this
  have e1 : w 1 = 0 := by
    have := hcon 1
    simpa [Fin.sum_univ_six, coeff_basis1_1] using this
  have e2 : w 2 = 0 := by
    have := hcon 2
    simp [Fin.sum_univ_six, coeff_basis1_2, e0] at this
    exact this
  have e3 : w 3 = 0 := by
    have := hcon 3
    simp [Fin.sum_univ_six, coeff_basis1_3, e2] at this
    exact this
  have e4 : w 4 = 0 := by
    have := hcon 4
    simpa [Fin.sum_univ_six, coeff_basis1_4] using this
  have e5 : w 5 = 0 := by
    have := hcon 5
    simpa [Fin.sum_univ_six, coeff_basis1_5] using this
  apply hw
  funext t
  fin_cases t <;> simp [e0, e1, e2, e3, e4, e5]

/-- Rank-2 basis outputs: chi_i gated by `1, x_{i+2}, x_i, x_{i+4}`
in blocks `0, 1, 2, 3`. -/
def basis2 (b : Fin 4) (i : Fin 5) : RowFun :=
  if b = 0 then fun x => h x i
  else if b = 1 then fun x => h x i * x (i + 2)
  else if b = 2 then fun x => h x i * x i
  else fun x => h x i * x (i + 4)

theorem coeff_basis2_0 (i : Fin 5) (u : Fin 4 × Fin 5) :
    coeff (Sset u.1 u.2) (basis2 0 i)
      = if u = (0, i) then 1 else 0 := by
  obtain ⟨b', j⟩ := u
  fin_cases b' <;> fin_cases i <;> fin_cases j <;> decide

theorem coeff_basis2_1 (i : Fin 5) (u : Fin 4 × Fin 5) :
    coeff (Sset u.1 u.2) (basis2 1 i)
      = if u = (0, i) ∨ u = (1, i) then 1 else 0 := by
  obtain ⟨b', j⟩ := u
  fin_cases b' <;> fin_cases i <;> fin_cases j <;> decide

theorem coeff_basis2_2 (i : Fin 5) (u : Fin 4 × Fin 5) :
    coeff (Sset u.1 u.2) (basis2 2 i)
      = if u = (1, i) ∨ u = (2, i) then 1 else 0 := by
  obtain ⟨b', j⟩ := u
  fin_cases b' <;> fin_cases i <;> fin_cases j <;> decide

theorem coeff_basis2_3 (i : Fin 5) (u : Fin 4 × Fin 5) :
    coeff (Sset u.1 u.2) (basis2 3 i)
      = if u = (0, i + 3) ∨ u = (1, i + 2) ∨ u = (3, i)
        then 1 else 0 := by
  obtain ⟨b', j⟩ := u
  fin_cases b' <;> fin_cases i <;> fin_cases j <;> decide

theorem hindep2 (w : Fin 4 × Fin 5 → ZMod 2) (hw : w ≠ 0) :
    ∃ s : Fin 4 × Fin 5, (∑ t, w t * coeff (Sset t.1 t.2) (basis2 s.1 s.2)) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have e0 : ∀ i, w (0, i) = 0 := by
    intro i
    have := hcon (0, i)
    fin_cases i <;>
      simpa [Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_five, coeff_basis2_0] using this
  have e1 : ∀ i, w (1, i) = 0 := by
    intro i
    have := hcon (1, i)
    fin_cases i <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_five, coeff_basis2_1, e0] at this <;>
      exact this
  have e2 : ∀ i, w (2, i) = 0 := by
    intro i
    have := hcon (2, i)
    fin_cases i <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_five, coeff_basis2_2, e1] at this <;>
      exact this
  have e3 : ∀ i, w (3, i) = 0 := by
    intro i
    have := hcon (3, i)
    fin_cases i <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_five, coeff_basis2_3, e0, e1] at this <;>
      exact this
  apply hw
  funext ⟨b, j⟩
  fin_cases b <;> simp [e0, e1, e2, e3]

/-- Triple-gated basis outputs: chi_i gated by the triple input
sum at offsets `0, 1, 2, 4` in blocks `0, 1, 2, 3`. -/
def tripBasis (b : Fin 4) (i : Fin 5) : RowFun :=
  if b = 0 then fun x => h x i * (x i + x (i + 1) + x (i + 2))
  else if b = 1 then
    fun x => h x i * (x (i + 1) + x (i + 2) + x (i + 3))
  else if b = 2 then
    fun x => h x i * (x (i + 2) + x (i + 3) + x (i + 4))
  else fun x => h x i * (x (i + 4) + x i + x (i + 1))

theorem coeff_trip_0 (i : Fin 5) (u : Fin 4 × Fin 5) :
    coeff (Sset u.1 u.2) (tripBasis 0 i)
      = if u = (0, i) ∨ u = (0, i + 4) ∨ u = (2, i)
        then 1 else 0 := by
  obtain ⟨b', j⟩ := u
  fin_cases b' <;> fin_cases i <;> fin_cases j <;> decide

theorem coeff_trip_1 (i : Fin 5) (u : Fin 4 × Fin 5) :
    coeff (Sset u.1 u.2) (tripBasis 1 i)
      = if u = (0, i) ∨ u = (0, i + 1) ∨ u = (0, i + 4)
          ∨ u = (1, i) ∨ u = (1, i + 3) ∨ u = (2, i + 1)
        then 1 else 0 := by
  obtain ⟨b', j⟩ := u
  fin_cases b' <;> fin_cases i <;> fin_cases j <;> decide

theorem coeff_trip_2 (i : Fin 5) (u : Fin 4 × Fin 5) :
    coeff (Sset u.1 u.2) (tripBasis 2 i)
      = if u = (0, i) ∨ u = (0, i + 1) ∨ u = (0, i + 3)
          ∨ u = (1, i) ∨ u = (1, i + 2) ∨ u = (1, i + 3)
          ∨ u = (2, i + 1) ∨ u = (3, i)
        then 1 else 0 := by
  obtain ⟨b', j⟩ := u
  fin_cases b' <;> fin_cases i <;> fin_cases j <;> decide

theorem coeff_trip_3 (i : Fin 5) (u : Fin 4 × Fin 5) :
    coeff (Sset u.1 u.2) (tripBasis 3 i)
      = if u = (0, i + 3) ∨ u = (0, i + 4) ∨ u = (1, i)
          ∨ u = (1, i + 2) ∨ u = (2, i) ∨ u = (3, i)
        then 1 else 0 := by
  obtain ⟨b', j⟩ := u
  fin_cases b' <;> fin_cases i <;> fin_cases j <;> decide

theorem hindepT (w : Fin 4 × Fin 5 → ZMod 2) (hw : w ≠ 0) :
    ∃ s : Fin 4 × Fin 5, (∑ t, w t * coeff (Sset t.1 t.2) (tripBasis s.1 s.2)) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have e : ∀ b i, (∑ t, w t * coeff (Sset t.1 t.2)
      (tripBasis b i)) = 0 := fun b i => hcon (b, i)
  have f0 : w (0, 0) + w (0, 4) + w (2, 0) = 0 := by
    have hthis := e 0 0
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_0, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f1 : w (0, 0) + w (0, 1) + w (2, 1) = 0 := by
    have hthis := e 0 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_0, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f2 : w (0, 1) + w (0, 2) + w (2, 2) = 0 := by
    have hthis := e 0 2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_0, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f3 : w (0, 2) + w (0, 3) + w (2, 3) = 0 := by
    have hthis := e 0 3
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_0, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f4 : w (0, 3) + w (0, 4) + w (2, 4) = 0 := by
    have hthis := e 0 4
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_0, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f5 : w (0, 0) + w (0, 1) + w (0, 4) + w (1, 0) + w (1, 3) + w (2, 1) = 0 := by
    have hthis := e 1 0
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_1, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f6 : w (0, 0) + w (0, 1) + w (0, 2) + w (1, 1) + w (1, 4) + w (2, 2) = 0 := by
    have hthis := e 1 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_1, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f7 : w (0, 1) + w (0, 2) + w (0, 3) + w (1, 0) + w (1, 2) + w (2, 3) = 0 := by
    have hthis := e 1 2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_1, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f8 : w (0, 2) + w (0, 3) + w (0, 4) + w (1, 1) + w (1, 3) + w (2, 4) = 0 := by
    have hthis := e 1 3
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_1, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f9 : w (0, 0) + w (0, 3) + w (0, 4) + w (1, 2) + w (1, 4) + w (2, 0) = 0 := by
    have hthis := e 1 4
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_1, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f10 : w (0, 0) + w (0, 1) + w (0, 3) + w (1, 0) + w (1, 2) + w (1, 3) + w (2, 1) + w (3, 0) = 0 := by
    have hthis := e 2 0
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_2, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f11 : w (0, 1) + w (0, 2) + w (0, 4) + w (1, 1) + w (1, 3) + w (1, 4) + w (2, 2) + w (3, 1) = 0 := by
    have hthis := e 2 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_2, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f12 : w (0, 0) + w (0, 2) + w (0, 3) + w (1, 0) + w (1, 2) + w (1, 4) + w (2, 3) + w (3, 2) = 0 := by
    have hthis := e 2 2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_2, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f13 : w (0, 1) + w (0, 3) + w (0, 4) + w (1, 0) + w (1, 1) + w (1, 3) + w (2, 4) + w (3, 3) = 0 := by
    have hthis := e 2 3
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_2, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f14 : w (0, 0) + w (0, 2) + w (0, 4) + w (1, 1) + w (1, 2) + w (1, 4) + w (2, 0) + w (3, 4) = 0 := by
    have hthis := e 2 4
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_2, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f15 : w (0, 3) + w (0, 4) + w (1, 0) + w (1, 2) + w (2, 0) + w (3, 0) = 0 := by
    have hthis := e 3 0
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_3, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f16 : w (0, 0) + w (0, 4) + w (1, 1) + w (1, 3) + w (2, 1) + w (3, 1) = 0 := by
    have hthis := e 3 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_3, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f17 : w (0, 0) + w (0, 1) + w (1, 2) + w (1, 4) + w (2, 2) + w (3, 2) = 0 := by
    have hthis := e 3 2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_3, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f18 : w (0, 1) + w (0, 2) + w (1, 0) + w (1, 3) + w (2, 3) + w (3, 3) = 0 := by
    have hthis := e 3 3
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_3, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  have f19 : w (0, 2) + w (0, 3) + w (1, 1) + w (1, 4) + w (2, 4) + w (3, 4) = 0 := by
    have hthis := e 3 4
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, coeff_trip_3, mul_one, mul_zero, add_zero, zero_add] at hthis
    linear_combination hthis
  -- The 20 equations e0..e3 at the five positions have invertible
  -- coefficient matrix; each weight is an explicit sum of
  -- equations (generated, checked by `module` normalization).
  have hw0 : w (0, 0) = 0 := by
    linear_combination f3 + f7 + f8 + f9 + f10 + f11 + f12 + f13 + f15 + f16 + f17 + f18 - 2 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 4 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - 3 * add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - 3 * add_self (w (1, 2)) - 3 * add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - 2 * add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 1)) - add_self (w (3, 2)) - add_self (w (3, 3))
  have hw1 : w (0, 1) = 0 := by
    linear_combination f4 + f5 + f8 + f9 + f11 + f12 + f13 + f14 + f16 + f17 + f18 + f19 - 3 * add_self (w (0, 0)) - 2 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 4 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - 3 * add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - 3 * add_self (w (1, 3)) - 3 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - 2 * add_self (w (2, 4)) - add_self (w (3, 1)) - add_self (w (3, 2)) - add_self (w (3, 3)) - add_self (w (3, 4))
  have hw2 : w (0, 2) = 0 := by
    linear_combination f0 + f5 + f6 + f9 + f10 + f12 + f13 + f14 + f15 + f17 + f18 + f19 - 4 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 2 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - 3 * add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - 3 * add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - 3 * add_self (w (1, 4)) - 2 * add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 2)) - add_self (w (3, 3)) - add_self (w (3, 4))
  have hw3 : w (0, 3) = 0 := by
    linear_combination f1 + f5 + f6 + f7 + f10 + f11 + f13 + f14 + f15 + f16 + f18 + f19 - 3 * add_self (w (0, 0)) - 4 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 2 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - 3 * add_self (w (1, 0)) - 3 * add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - 3 * add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - 2 * add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 1)) - add_self (w (3, 3)) - add_self (w (3, 4))
  have hw4 : w (0, 4) = 0 := by
    linear_combination f2 + f6 + f7 + f8 + f10 + f11 + f12 + f14 + f15 + f16 + f17 + f19 - 3 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 4 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 2 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - 3 * add_self (w (1, 1)) - 3 * add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - 3 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - 2 * add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 1)) - add_self (w (3, 2)) - add_self (w (3, 4))
  have hw5 : w (1, 0) = 0 := by
    linear_combination f0 + f2 + f3 + f5 + f6 + f9 + f10 + f13 + f14 + f15 + f18 + f19 - 3 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - 2 * add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 3)) - add_self (w (3, 4))
  have hw6 : w (1, 1) = 0 := by
    linear_combination f1 + f3 + f4 + f5 + f6 + f7 + f10 + f11 + f14 + f15 + f16 + f19 - 3 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - 2 * add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 1)) - add_self (w (3, 4))
  have hw7 : w (1, 2) = 0 := by
    linear_combination f0 + f2 + f4 + f6 + f7 + f8 + f10 + f11 + f12 + f15 + f16 + f17 - 3 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - 2 * add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 1)) - add_self (w (3, 2))
  have hw8 : w (1, 3) = 0 := by
    linear_combination f0 + f1 + f3 + f7 + f8 + f9 + f11 + f12 + f13 + f16 + f17 + f18 - 3 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - 2 * add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 1)) - add_self (w (3, 2)) - add_self (w (3, 3))
  have hw9 : w (1, 4) = 0 := by
    linear_combination f1 + f2 + f4 + f5 + f8 + f9 + f12 + f13 + f14 + f17 + f18 + f19 - 3 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - 2 * add_self (w (2, 4)) - add_self (w (3, 2)) - add_self (w (3, 3)) - add_self (w (3, 4))
  have hw10 : w (2, 0) = 0 := by
    linear_combination f0 + f2 + f3 + f6 + f9 + f13 + f14 + f18 + f19 - 2 * add_self (w (0, 0)) - 2 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 2 * add_self (w (0, 3)) - 2 * add_self (w (0, 4)) - add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - add_self (w (1, 2)) - add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 3)) - add_self (w (3, 4))
  have hw11 : w (2, 1) = 0 := by
    linear_combination f1 + f3 + f4 + f5 + f7 + f10 + f14 + f15 + f19 - 2 * add_self (w (0, 0)) - 2 * add_self (w (0, 1)) - 2 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 2 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - add_self (w (1, 3)) - add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 4))
  have hw12 : w (2, 2) = 0 := by
    linear_combination f0 + f2 + f4 + f6 + f8 + f10 + f11 + f15 + f16 - 2 * add_self (w (0, 0)) - 2 * add_self (w (0, 1)) - 2 * add_self (w (0, 2)) - 2 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 1))
  have hw13 : w (2, 3) = 0 := by
    linear_combination f0 + f1 + f3 + f7 + f9 + f11 + f12 + f16 + f17 - 3 * add_self (w (0, 0)) - 2 * add_self (w (0, 1)) - 2 * add_self (w (0, 2)) - 2 * add_self (w (0, 3)) - 2 * add_self (w (0, 4)) - add_self (w (1, 0)) - add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (3, 1)) - add_self (w (3, 2))
  have hw14 : w (2, 4) = 0 := by
    linear_combination f1 + f2 + f4 + f5 + f8 + f12 + f13 + f17 + f18 - 2 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 2 * add_self (w (0, 2)) - 2 * add_self (w (0, 3)) - 2 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - add_self (w (1, 1)) - add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - add_self (w (1, 4)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 2)) - add_self (w (3, 3))
  have hw15 : w (3, 0) = 0 := by
    linear_combination f0 + f1 + f4 + f6 + f7 + f11 + f13 + f15 + f16 + f18 - 2 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 2 * add_self (w (0, 2)) - 2 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 1)) - add_self (w (3, 3))
  have hw16 : w (3, 1) = 0 := by
    linear_combination f0 + f1 + f2 + f7 + f8 + f12 + f14 + f16 + f17 + f19 - 3 * add_self (w (0, 0)) - 2 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 2 * add_self (w (0, 3)) - 2 * add_self (w (0, 4)) - add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 2)) - add_self (w (3, 4))
  have hw17 : w (3, 2) = 0 := by
    linear_combination f1 + f2 + f3 + f8 + f9 + f10 + f13 + f15 + f17 + f18 - 2 * add_self (w (0, 0)) - 3 * add_self (w (0, 1)) - 2 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 2 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 3))
  have hw18 : w (3, 3) = 0 := by
    linear_combination f2 + f3 + f4 + f5 + f9 + f11 + f14 + f16 + f18 + f19 - 2 * add_self (w (0, 0)) - 2 * add_self (w (0, 1)) - 3 * add_self (w (0, 2)) - 2 * add_self (w (0, 3)) - 3 * add_self (w (0, 4)) - add_self (w (1, 0)) - 2 * add_self (w (1, 1)) - add_self (w (1, 2)) - 2 * add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 1)) - add_self (w (3, 4))
  have hw19 : w (3, 4) = 0 := by
    linear_combination f0 + f3 + f4 + f5 + f6 + f10 + f12 + f15 + f17 + f19 - 3 * add_self (w (0, 0)) - 2 * add_self (w (0, 1)) - 2 * add_self (w (0, 2)) - 3 * add_self (w (0, 3)) - 2 * add_self (w (0, 4)) - 2 * add_self (w (1, 0)) - add_self (w (1, 1)) - 2 * add_self (w (1, 2)) - add_self (w (1, 3)) - 2 * add_self (w (1, 4)) - add_self (w (2, 0)) - add_self (w (2, 1)) - add_self (w (2, 2)) - add_self (w (2, 3)) - add_self (w (2, 4)) - add_self (w (3, 0)) - add_self (w (3, 2))
  apply hw
  funext ⟨b, j⟩
  fin_cases b <;> fin_cases j <;>
    simp [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10,
      hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19]

/-- Rank-1 readout affine part. -/
def aff1 (i : Fin 5) (p : Row × ZMod 2) : Row × ZMod 2 :=
  ((fun j => if j = i then p.2
    else if j = i + 2 then p.2 + p.1 (i + 2) else 0), 0)

theorem readout1_id_0 (p : Row × ZMod 2) (x : Row) :
    h x 0 * A p x = A (aff1 0 p) x
      + (p.2 + p.1 (0 + 2)) * (x (0 + 1) * x (0 + 2))
      + p.1 (0 + 1) * (x 0 * x (0 + 1))
      + p.1 (0 + 2) * (x 0 * x (0 + 2))
      + p.1 0 * (h x 0 * x 0)
      + p.1 (0 + 3) * (h x 0 * x (0 + 3))
      + p.1 (0 + 4) * (h x 0 * x (0 + 4)) := by
  rcases zmod2_cases (x 0) with h0 | h0 <;>
    rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (x 2) with h2 | h2 <;>
    rcases zmod2_cases (x 3) with h3 | h3 <;>
    rcases zmod2_cases (x 4) with h4 | h4 <;>
    simp only [A, L, h, aff1, Fin.sum_univ_five, h0, h1, h2, h3, h4,
      add_zero, mul_zero, zero_mul, mul_one, zero_add, ite_true,
      ite_false, show ((0 : Fin 5) + 1) = 1 by decide,
      show ((0 : Fin 5) + 2) = 2 by decide,
      show ((0 : Fin 5) + 3) = 3 by decide,
      show ((0 : Fin 5) + 4) = 4 by decide] <;>
    (have e0 : p.1 0 = p.1 0 := rfl;
     have e1 : p.1 1 = p.1 1 := rfl;
     have e2 : p.1 2 = p.1 2 := rfl;
     have e3 : p.1 3 = p.1 3 := rfl;
     have e4 : p.1 4 = p.1 4 := rfl;
     have ec : p.2 = p.2 := rfl;
     generalize p.1 0 = a0 at e0 ⊢;
     generalize p.1 1 = a1 at e1 ⊢;
     generalize p.1 2 = a2 at e2 ⊢;
     generalize p.1 3 = a3 at e3 ⊢;
     generalize p.1 4 = a4 at e4 ⊢;
     generalize p.2 = c at ec ⊢;
     revert a0 a1 a2 a3 a4 c e0 e1 e2 e3 e4 ec; decide)

theorem readout1_id_1 (p : Row × ZMod 2) (x : Row) :
    h x 1 * A p x = A (aff1 1 p) x
      + (p.2 + p.1 (1 + 2)) * (x (1 + 1) * x (1 + 2))
      + p.1 (1 + 1) * (x 1 * x (1 + 1))
      + p.1 (1 + 2) * (x 1 * x (1 + 2))
      + p.1 1 * (h x 1 * x 1)
      + p.1 (1 + 3) * (h x 1 * x (1 + 3))
      + p.1 (1 + 4) * (h x 1 * x (1 + 4)) := by
  rcases zmod2_cases (x 0) with h0 | h0 <;>
    rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (x 2) with h2 | h2 <;>
    rcases zmod2_cases (x 3) with h3 | h3 <;>
    rcases zmod2_cases (x 4) with h4 | h4 <;>
    simp only [A, L, h, aff1, Fin.sum_univ_five, h0, h1, h2, h3, h4,
      add_zero, mul_zero, zero_mul, mul_one, zero_add, ite_true,
      ite_false, show ((1 : Fin 5) + 1) = 2 by decide,
      show ((1 : Fin 5) + 2) = 3 by decide,
      show ((1 : Fin 5) + 3) = 4 by decide,
      show ((1 : Fin 5) + 4) = 0 by decide] <;>
    (have e0 : p.1 0 = p.1 0 := rfl;
     have e1 : p.1 1 = p.1 1 := rfl;
     have e2 : p.1 2 = p.1 2 := rfl;
     have e3 : p.1 3 = p.1 3 := rfl;
     have e4 : p.1 4 = p.1 4 := rfl;
     have ec : p.2 = p.2 := rfl;
     generalize p.1 0 = a0 at e0 ⊢;
     generalize p.1 1 = a1 at e1 ⊢;
     generalize p.1 2 = a2 at e2 ⊢;
     generalize p.1 3 = a3 at e3 ⊢;
     generalize p.1 4 = a4 at e4 ⊢;
     generalize p.2 = c at ec ⊢;
     revert a0 a1 a2 a3 a4 c e0 e1 e2 e3 e4 ec; decide)

theorem readout1_id_2 (p : Row × ZMod 2) (x : Row) :
    h x 2 * A p x = A (aff1 2 p) x
      + (p.2 + p.1 (2 + 2)) * (x (2 + 1) * x (2 + 2))
      + p.1 (2 + 1) * (x 2 * x (2 + 1))
      + p.1 (2 + 2) * (x 2 * x (2 + 2))
      + p.1 2 * (h x 2 * x 2)
      + p.1 (2 + 3) * (h x 2 * x (2 + 3))
      + p.1 (2 + 4) * (h x 2 * x (2 + 4)) := by
  rcases zmod2_cases (x 0) with h0 | h0 <;>
    rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (x 2) with h2 | h2 <;>
    rcases zmod2_cases (x 3) with h3 | h3 <;>
    rcases zmod2_cases (x 4) with h4 | h4 <;>
    simp only [A, L, h, aff1, Fin.sum_univ_five, h0, h1, h2, h3, h4,
      add_zero, mul_zero, zero_mul, mul_one, zero_add, ite_true,
      ite_false, show ((2 : Fin 5) + 1) = 3 by decide,
      show ((2 : Fin 5) + 2) = 4 by decide,
      show ((2 : Fin 5) + 3) = 0 by decide,
      show ((2 : Fin 5) + 4) = 1 by decide] <;>
    (have e0 : p.1 0 = p.1 0 := rfl;
     have e1 : p.1 1 = p.1 1 := rfl;
     have e2 : p.1 2 = p.1 2 := rfl;
     have e3 : p.1 3 = p.1 3 := rfl;
     have e4 : p.1 4 = p.1 4 := rfl;
     have ec : p.2 = p.2 := rfl;
     generalize p.1 0 = a0 at e0 ⊢;
     generalize p.1 1 = a1 at e1 ⊢;
     generalize p.1 2 = a2 at e2 ⊢;
     generalize p.1 3 = a3 at e3 ⊢;
     generalize p.1 4 = a4 at e4 ⊢;
     generalize p.2 = c at ec ⊢;
     revert a0 a1 a2 a3 a4 c e0 e1 e2 e3 e4 ec; decide)

theorem readout1_id_3 (p : Row × ZMod 2) (x : Row) :
    h x 3 * A p x = A (aff1 3 p) x
      + (p.2 + p.1 (3 + 2)) * (x (3 + 1) * x (3 + 2))
      + p.1 (3 + 1) * (x 3 * x (3 + 1))
      + p.1 (3 + 2) * (x 3 * x (3 + 2))
      + p.1 3 * (h x 3 * x 3)
      + p.1 (3 + 3) * (h x 3 * x (3 + 3))
      + p.1 (3 + 4) * (h x 3 * x (3 + 4)) := by
  rcases zmod2_cases (x 0) with h0 | h0 <;>
    rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (x 2) with h2 | h2 <;>
    rcases zmod2_cases (x 3) with h3 | h3 <;>
    rcases zmod2_cases (x 4) with h4 | h4 <;>
    simp only [A, L, h, aff1, Fin.sum_univ_five, h0, h1, h2, h3, h4,
      add_zero, mul_zero, zero_mul, mul_one, zero_add, ite_true,
      ite_false, show ((3 : Fin 5) + 1) = 4 by decide,
      show ((3 : Fin 5) + 2) = 0 by decide,
      show ((3 : Fin 5) + 3) = 1 by decide,
      show ((3 : Fin 5) + 4) = 2 by decide] <;>
    (have e0 : p.1 0 = p.1 0 := rfl;
     have e1 : p.1 1 = p.1 1 := rfl;
     have e2 : p.1 2 = p.1 2 := rfl;
     have e3 : p.1 3 = p.1 3 := rfl;
     have e4 : p.1 4 = p.1 4 := rfl;
     have ec : p.2 = p.2 := rfl;
     generalize p.1 0 = a0 at e0 ⊢;
     generalize p.1 1 = a1 at e1 ⊢;
     generalize p.1 2 = a2 at e2 ⊢;
     generalize p.1 3 = a3 at e3 ⊢;
     generalize p.1 4 = a4 at e4 ⊢;
     generalize p.2 = c at ec ⊢;
     revert a0 a1 a2 a3 a4 c e0 e1 e2 e3 e4 ec; decide)

theorem readout1_id_4 (p : Row × ZMod 2) (x : Row) :
    h x 4 * A p x = A (aff1 4 p) x
      + (p.2 + p.1 (4 + 2)) * (x (4 + 1) * x (4 + 2))
      + p.1 (4 + 1) * (x 4 * x (4 + 1))
      + p.1 (4 + 2) * (x 4 * x (4 + 2))
      + p.1 4 * (h x 4 * x 4)
      + p.1 (4 + 3) * (h x 4 * x (4 + 3))
      + p.1 (4 + 4) * (h x 4 * x (4 + 4)) := by
  rcases zmod2_cases (x 0) with h0 | h0 <;>
    rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (x 2) with h2 | h2 <;>
    rcases zmod2_cases (x 3) with h3 | h3 <;>
    rcases zmod2_cases (x 4) with h4 | h4 <;>
    simp only [A, L, h, aff1, Fin.sum_univ_five, h0, h1, h2, h3, h4,
      add_zero, mul_zero, zero_mul, mul_one, zero_add, ite_true,
      ite_false, show ((4 : Fin 5) + 1) = 0 by decide,
      show ((4 : Fin 5) + 2) = 1 by decide,
      show ((4 : Fin 5) + 3) = 2 by decide,
      show ((4 : Fin 5) + 4) = 3 by decide] <;>
    (have e0 : p.1 0 = p.1 0 := rfl;
     have e1 : p.1 1 = p.1 1 := rfl;
     have e2 : p.1 2 = p.1 2 := rfl;
     have e3 : p.1 3 = p.1 3 := rfl;
     have e4 : p.1 4 = p.1 4 := rfl;
     have ec : p.2 = p.2 := rfl;
     generalize p.1 0 = a0 at e0 ⊢;
     generalize p.1 1 = a1 at e1 ⊢;
     generalize p.1 2 = a2 at e2 ⊢;
     generalize p.1 3 = a3 at e3 ⊢;
     generalize p.1 4 = a4 at e4 ⊢;
     generalize p.2 = c at ec ⊢;
     revert a0 a1 a2 a3 a4 c e0 e1 e2 e3 e4 ec; decide)

theorem readout1_id (i : Fin 5) (p : Row × ZMod 2) (x : Row) :
    h x i * A p x = A (aff1 i p) x
      + (p.2 + p.1 (i + 2)) * (x (i + 1) * x (i + 2))
      + p.1 (i + 1) * (x i * x (i + 1))
      + p.1 (i + 2) * (x i * x (i + 2))
      + p.1 i * (h x i * x i)
      + p.1 (i + 3) * (h x i * x (i + 3))
      + p.1 (i + 4) * (h x i * x (i + 4)) := by
  fin_cases i
  · exact readout1_id_0 p x
  · exact readout1_id_1 p x
  · exact readout1_id_2 p x
  · exact readout1_id_3 p x
  · exact readout1_id_4 p x

theorem A_gate_aff (i : Fin 5) (x : Row) :
    A ((fun j => if j = i ∨ j = i + 2 then (1 : ZMod 2) else 0), 0) x
      = x i + x (i + 2) := by
  fin_cases i <;> simp [A, L, Fin.sum_univ_five] <;> ring

/-- Rank-1 upper bound: six helpers
`x_{i+1}x_{i+2}, x_i x_{i+1}, x_i x_{i+2}, chi_i x_i,
chi_i x_{i+3}, chi_i x_{i+4}` jointly read out all 64 gated
outputs `chi_i * L_p` at fixed position `i`. -/
theorem upper1 (i : Fin 5) :
    Joint (fun s t : Fin 6 => s < t)
      (fun p x => h x i * A p x) := by
  refine ⟨![fun x => x (i + 1) * x (i + 2),
      fun x => x i * x (i + 1), fun x => x i * x (i + 2),
      fun x => h x i * x i, fun x => h x i * x (i + 3),
      fun x => h x i * x (i + 4)], ?_, ?_⟩
  · intro t
    fin_cases t
    · refine ⟨((Pi.single (i + 1) 1, 0), 0),
        ((Pi.single (i + 2) 1, 0), 0), by simp, by simp,
        fun x => ?_⟩
      simp [A_single, A_const]
    · refine ⟨((Pi.single i 1, 0), 0),
        ((Pi.single (i + 1) 1, 0), 0), by simp, by simp,
        fun x => ?_⟩
      simp [A_single, A_const]
    · refine ⟨((Pi.single i 1, 0), 0),
        ((Pi.single (i + 2) 1, 0), 0), by simp, by simp,
        fun x => ?_⟩
      simp [A_single, A_const]
    · refine ⟨(((fun j => if j = i ∨ j = i + 2
          then (1 : ZMod 2) else 0), 0), Pi.single 0 1),
        ((Pi.single i 1, 0), 0),
        single_eq_zero_of_not_lt (show (0 : Fin 6) < 3 by decide),
        by simp, fun x => ?_⟩
      simp only [sum_single_mul, A_single, A_const, A_gate_aff, h,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_fin_one]
      ring
    · refine ⟨(((fun j => if j = i ∨ j = i + 2
          then (1 : ZMod 2) else 0), 0), Pi.single 0 1),
        ((Pi.single (i + 3) 1, 0), 0),
        single_eq_zero_of_not_lt (show (0 : Fin 6) < 4 by decide),
        by simp, fun x => ?_⟩
      simp only [sum_single_mul, A_single, A_const, A_gate_aff, h,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_fin_one]
      ring
    · refine ⟨(((fun j => if j = i ∨ j = i + 2
          then (1 : ZMod 2) else 0), 0), Pi.single 0 1),
        ((Pi.single (i + 4) 1, 0), 0),
        single_eq_zero_of_not_lt (show (0 : Fin 6) < 5 by decide),
        by simp, fun x => ?_⟩
      simp only [sum_single_mul, A_single, A_const, A_gate_aff, h,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_fin_one]
      ring
  · refine ⟨fun p => (aff1 i p,
      ![p.2 + p.1 (i + 2), p.1 (i + 1), p.1 (i + 2), p.1 i,
        p.1 (i + 3), p.1 (i + 4)]), fun p x => ?_⟩
    rw [Fin.sum_univ_six]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one]
    convert readout1_id i p x using 1
    ring

#print axioms hindepT
theorem result : True := trivial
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
