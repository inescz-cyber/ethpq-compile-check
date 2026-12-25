-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import Mathlib.Tactic

/-!
Summit T5 exact cubic-times-linear centre frontier for the affine
plane code.

The centre is `u(x, y) = x ^ 3 * y` on `F × F` over a finite field
`F`, and the code is the affine plane code of total-degree-at-most-one
functions `(x, y) ↦ a * x + b * y + c`: the degree-one Reed-Muller /
tensor Reed-Solomon subcode.  This closes the first centre explicitly
left open by the credited square-times-linear frontier (pq-theory
#3440, whose limitation records centres `x ^ i * y ^ j` with `i ≥ 3`
as not covered).  The cubic centre is not a mechanical enlargement of
the quadratic one: the root count of `x ^ 3 = b` is never two, the
resonance of three root lines at once is governed by the cube roots
of unity, and the frontier level `4 * q - 3` is attained exactly when
three distinct cube roots of some `b` exist.

On a vertical line `x = const` the agreement equation is linear in
`y`: `(x ^ 3 - b) * y = a * x + c`.  Hence the fibre trichotomy: a
non-root line carries exactly one agreement, a resonant root line
(`x ^ 3 = b` and `a * x + c = 0`) carries the full line, and a
non-resonant root line carries none.  With `q = |F|`, `r` the number
of roots of `x ^ 3 = b` and `t` the number of resonant roots, summing
the fibre law gives the exact agreement count `(q - r) + t * q`.

The root count satisfies `r ∈ {0, 1, 3}`: two distinct roots force a
third (`t ^ 2 / s` for distinct roots `s, t`), and four distinct
roots are impossible (any two roots distinct from a fixed root `s`
sum to `-s`).  Resonant roots are all roots when `a = c = 0`, at most
one when `a ≠ 0`, and none when `a = 0, c ≠ 0`.  Therefore every
affine codeword agrees with the centre in at most `4 * q - 3` of the
`q ^ 2` grid points, with equality if and only if `a = c = 0` and
`x ^ 3 = b` has three roots; the distance from the centre to the
affine plane code is at least `(q - 1) * (q - 3)` in natural
subtraction.  The levels `2 * q - 1` (codeword `0`) and `q - 1`
(codeword `1`) always occur, and the frontier level occurs if and
only if some `b` has three cube roots.

The root statement is written strictly over baseline field and
`Finset` operations; candidate definitions occur only in proof
bodies.
-/

namespace CubicLinearCentreFrontier

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Agreement set of `a * x + b * y + c` with the centre `x ^ 3 * y`.
Proof-side abbreviation only. -/
def agreeSet (a b c : F) : Finset (F × F) :=
  Finset.univ.filter
    fun p : F × F => p.1 ^ 3 * p.2 = a * p.1 + b * p.2 + c

/-- Roots of `x ^ 3 = b`.  Proof-side abbreviation only. -/
def roots (b : F) : Finset F :=
  Finset.univ.filter fun x : F => x ^ 3 = b

/-- Resonant roots.  Proof-side abbreviation only. -/
def resonant (a b c : F) : Finset F :=
  (roots b).filter fun x : F => a * x + c = 0

theorem mem_roots {b x : F} : x ∈ roots b ↔ x ^ 3 = b := by
  simp [roots]

theorem mem_resonant {a b c x : F} :
    x ∈ resonant a b c ↔ x ^ 3 = b ∧ a * x + c = 0 := by
  simp [resonant, roots]

theorem two_le_card : 2 ≤ Fintype.card F := by
  have h : ({0, 1} : Finset F).card ≤ Finset.univ.card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_univ] at h
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  simp [h01] at h
  exact h

/-- Vertical-line fibre trichotomy. -/
theorem card_fiber (a b c x : F) :
    (Finset.univ.filter
      fun y : F => x ^ 3 * y = a * x + b * y + c).card
      = if x ^ 3 = b then
          (if a * x + c = 0 then Fintype.card F else 0)
        else 1 := by
  by_cases hroot : x ^ 3 = b
  · rw [if_pos hroot]
    by_cases hres : a * x + c = 0
    · rw [if_pos hres]
      have : (Finset.univ.filter
          fun y : F => x ^ 3 * y = a * x + b * y + c) = Finset.univ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro _; trivial
        · intro _
          linear_combination y * hroot - hres
      rw [this, Finset.card_univ]
    · rw [if_neg hres]
      have : (Finset.univ.filter
          fun y : F => x ^ 3 * y = a * x + b * y + c) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro h
        apply hres
        linear_combination -h + y * hroot
      rw [this, Finset.card_empty]
  · rw [if_neg hroot]
    have hne : x ^ 3 - b ≠ 0 := sub_ne_zero.mpr hroot
    have : (Finset.univ.filter
        fun y : F => x ^ 3 * y = a * x + b * y + c)
        = {(a * x + c) / (x ^ 3 - b)} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro h
        rw [eq_div_iff hne]
        linear_combination h
      · intro h
        have h2 : y * (x ^ 3 - b) = a * x + c := by
          rw [h]; field_simp [hne]
        linear_combination h2
    rw [this, Finset.card_singleton]

/-- Exact agreement count by summing the fibre law. -/
theorem card_agreeSet_eq (a b c : F) :
    (agreeSet a b c).card
      = Fintype.card F - (roots b).card
        + (resonant a b c).card * Fintype.card F := by
  classical
  have hfiber : ∀ x : F,
      ((agreeSet a b c).filter fun p : F × F => p.1 = x).card
        = if x ^ 3 = b then
            (if a * x + c = 0 then Fintype.card F else 0)
          else 1 := by
    intro x
    rw [← card_fiber a b c x]
    apply Finset.card_nbij' (fun p : F × F => p.2) (fun y : F => (x, y))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hp1, hp2⟩ := hp
      simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        at hp1
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rw [← hp2]; exact hp1
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy
      simp only [Finset.mem_coe, Finset.mem_filter, agreeSet,
        Finset.mem_univ, true_and]
      exact ⟨hy, trivial⟩
    · intro p hp
      have hp2 := (Finset.mem_filter.mp hp).2
      exact Prod.ext_iff.mpr ⟨hp2.symm, rfl⟩
    · intro y _
      rfl
  have hsum : (agreeSet a b c).card
      = ∑ x : F, (if x ^ 3 = b then
          (if a * x + c = 0 then Fintype.card F else 0) else 1) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : F × F => p.1) (t := Finset.univ)
      (fun p _ => Finset.mem_univ p.1)]
    exact Finset.sum_congr rfl fun x _ => hfiber x
  rw [hsum]
  -- Split the summand into a non-root indicator plus a resonant term.
  have hsplit : ∀ x : F,
      (if x ^ 3 = b then
          (if a * x + c = 0 then Fintype.card F else 0) else 1)
        = (if x ∈ roots b then 0 else 1)
          + (if x ∈ resonant a b c then Fintype.card F else 0) := by
    intro x
    by_cases hr : x ^ 3 = b
    · by_cases hres : a * x + c = 0
      · rw [if_pos hr, if_pos hres,
          if_pos (mem_roots.mpr hr),
          if_pos (mem_resonant.mpr ⟨hr, hres⟩)]
        simp
      · rw [if_pos hr, if_neg hres,
          if_pos (mem_roots.mpr hr),
          if_neg (fun h => hres (mem_resonant.mp h).2)]
    · rw [if_neg hr, if_neg (fun h => hr (mem_roots.mp h)),
        if_neg (fun h => hr (mem_resonant.mp h).1)]
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib]
  congr 1
  · -- Non-root indicator sums to `q - r`.
    have hsub := Finset.sum_subset (s₁ := Finset.univ \ roots b)
      (s₂ := Finset.univ)
      (f := fun x : F => if x ∈ roots b then 0 else 1)
      Finset.sdiff_subset
      (fun x _ hx => by
        have hxr : x ∈ roots b := by
          by_contra h
          exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩)
        rw [if_pos hxr])
    have hdiff : (∑ x ∈ Finset.univ \ roots b,
          if x ∈ roots b then 0 else 1)
        = ∑ _x ∈ Finset.univ \ roots b, 1 :=
      Finset.sum_congr rfl fun x hx => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        rw [if_neg hx]
    rw [← hsub, hdiff, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_sdiff, Finset.card_univ]
    simp
  · -- Resonant term sums to `t * q`.
    have hsub := Finset.sum_subset (s₁ := resonant a b c)
      (s₂ := Finset.univ)
      (f := fun x : F => if x ∈ resonant a b c then Fintype.card F else 0)
      (Finset.subset_univ _)
      (fun x _ hx => by rw [if_neg hx])
    have hdiff : (∑ x ∈ resonant a b c,
          if x ∈ resonant a b c then Fintype.card F else 0)
        = ∑ _x ∈ resonant a b c, Fintype.card F :=
      Finset.sum_congr rfl fun x hx => by rw [if_pos hx]
    rw [← hsub, hdiff, Finset.sum_const, smul_eq_mul]

/-- Four distinct cube roots of one value are impossible. -/
theorem roots_card_le_three (b : F) : (roots b).card ≤ 3 := by
  by_contra h
  push_neg at h
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (roots b).card)
  have h1 : 3 ≤ ((roots b).erase s).card := by
    rw [Finset.card_erase_of_mem hs]; omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega :
    0 < ((roots b).erase s).card)
  rw [Finset.mem_erase] at ht
  have h2 : 2 ≤ (((roots b).erase s).erase t).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht.1, ht.2⟩)]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega :
    0 < (((roots b).erase s).erase t).card)
  rw [Finset.mem_erase, Finset.mem_erase] at hu
  have h3 : 1 ≤ ((((roots b).erase s).erase t).erase u).card := by
    rw [Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hu.1, Finset.mem_erase.mpr ⟨hu.2.1, hu.2.2⟩⟩)]
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega :
    0 < ((((roots b).erase s).erase t).erase u).card)
  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hv
  -- Distinctness and root equations.
  have hs3 : s ^ 3 = b := mem_roots.mp hs
  have ht3 : t ^ 3 = b := mem_roots.mp ht.2
  have hu3 : u ^ 3 = b := mem_roots.mp hu.2.2
  have hv3 : v ^ 3 = b := mem_roots.mp hv.2.2.2
  have hquad : ∀ x : F, x ^ 3 = b → x ≠ s → x ^ 2 + x * s + s ^ 2 = 0 := by
    intro x hx hxs
    have hfact : (x - s) * (x ^ 2 + x * s + s ^ 2) = 0 := by
      linear_combination hx - hs3
    rcases mul_eq_zero.mp hfact with h1 | h1
    · exfalso; exact hxs (by linear_combination h1)
    · exact h1
  have hsum : ∀ x y : F, x ^ 3 = b → y ^ 3 = b → x ≠ s → y ≠ s →
      x ≠ y → x + y + s = 0 := by
    intro x y hx hy hxs hys hxy
    have hfact : (x - y) * (x + y + s) = 0 := by
      linear_combination hquad x hx hxs - hquad y hy hys
    rcases mul_eq_zero.mp hfact with h1 | h1
    · exfalso; exact hxy (by linear_combination h1)
    · exact h1
  have htu : t + u + s = 0 :=
    hsum t u ht3 hu3 ht.1 hu.2.1 (Ne.symm hu.1)
  have htv : t + v + s = 0 :=
    hsum t v ht3 hv3 ht.1 hv.2.2.1 (Ne.symm hv.2.1)
  exact hv.1 (by linear_combination htv - htu)

/-- Two distinct cube roots force a third: the count is never two. -/
theorem roots_card_ne_two (b : F) : (roots b).card ≠ 2 := by
  intro hcard
  obtain ⟨s, t, hs, ht, hst⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < (roots b).card)
  have hs3 : s ^ 3 = b := mem_roots.mp hs
  have ht3 : t ^ 3 = b := mem_roots.mp ht
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs3
    rw [← hs3] at ht3
    simp only [pow_eq_zero_iff (show (3 : ℕ) ≠ 0 by norm_num)] at ht3
    exact hst ht3.symm
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht3
    rw [← ht3] at hs3
    simp only [pow_eq_zero_iff (show (3 : ℕ) ≠ 0 by norm_num)] at hs3
    exact hst hs3
  have hb0 : b ≠ 0 := by
    rw [← hs3]; exact pow_ne_zero 3 hs0
  set w : F := t ^ 2 / s with hw
  have hw3 : w ^ 3 = b := by
    rw [hw, div_pow, ← pow_mul t 2 3, show 2 * 3 = 3 * 2 from rfl,
      pow_mul t 3 2, ht3, hs3]
    field_simp [hb0]
  have hws : w ≠ s := by
    intro h
    have hsq : t ^ 2 = s ^ 2 := by
      have := congrArg (· * s) h
      rw [hw, div_mul_cancel₀ _ hs0] at this
      linear_combination this
    have hfact : (t - s) * (t + s) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfact with h1 | h1
    · exact hst (by linear_combination -h1)
    · have hts : t = -s := by linear_combination h1
      by_cases h2 : (2 : F) = 0
      · apply hst
        rw [hts]
        linear_combination s * h2
      · apply hb0
        have hbb : b = -b := by
          calc b = t ^ 3 := ht3.symm
            _ = -s ^ 3 := by rw [hts]; ring
            _ = -b := by rw [hs3]
        have : (2 : F) * b = 0 := by linear_combination hbb
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd h1 h2
        · exact h1
  have hwt : w ≠ t := by
    intro h
    have hsq : t ^ 2 = t * s := by
      have := congrArg (· * s) h
      rw [hw, div_mul_cancel₀ _ hs0] at this
      linear_combination this
    apply hst
    have : t * t = t * s := by linear_combination hsq
    exact (mul_left_cancel₀ ht0 this).symm
  have hsub : ({s, t, w} : Finset F) ⊆ roots b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hs
    · exact ht
    · exact mem_roots.mpr hw3
  have hcard3 : ({s, t, w} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hwt)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hst, Ne.symm hws⟩
  have := Finset.card_le_card hsub
  omega

theorem roots_card_mem (b : F) :
    (roots b).card = 0 ∨ (roots b).card = 1 ∨ (roots b).card = 3 := by
  have h1 := roots_card_le_three b
  have h2 := roots_card_ne_two b
  omega

theorem resonant_card_le (a b c : F) :
    (resonant a b c).card ≤ (roots b).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem resonant_eq_roots_of_zero (b : F) :
    resonant 0 b 0 = roots b := by
  ext x
  simp [mem_resonant, mem_roots]

theorem resonant_card_le_one_of_ne {a b c : F} (ha : a ≠ 0) :
    (resonant a b c).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  have hx2 := (mem_resonant.mp hx).2
  have hy2 := (mem_resonant.mp hy).2
  have : a * x = a * y := by linear_combination hx2 - hy2
  exact mul_left_cancel₀ ha this

theorem resonant_eq_empty_of_zero_ne {b c : F} (hc : c ≠ 0) :
    resonant 0 b c = ∅ := by
  ext x
  simp [mem_resonant, hc]

/-- Root theorem: exact cubic-times-linear centre frontier, stated
over baseline field and `Finset` operations only. -/
theorem t5_cubic_linear_centre_exact_frontier :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      let n : F → F → F → ℕ := fun a b c =>
        (Finset.univ.filter
          fun p : F × F => p.1 ^ 3 * p.2 = a * p.1 + b * p.2 + c).card
      (∀ a b c x : F,
        (Finset.univ.filter
          fun y : F => x ^ 3 * y = a * x + b * y + c).card
          = if x ^ 3 = b then
              (if a * x + c = 0 then Fintype.card F else 0)
            else 1) ∧
      (∀ a b c : F,
        n a b c
          = Fintype.card F
            - (Finset.univ.filter fun x : F => x ^ 3 = b).card
            + ((Finset.univ.filter fun x : F => x ^ 3 = b).filter
                fun x : F => a * x + c = 0).card
              * Fintype.card F) ∧
      (∀ b : F,
        (Finset.univ.filter fun x : F => x ^ 3 = b).card = 0
          ∨ (Finset.univ.filter fun x : F => x ^ 3 = b).card = 1
          ∨ (Finset.univ.filter fun x : F => x ^ 3 = b).card = 3) ∧
      (∀ a b c : F,
        n a b c ≤ 4 * Fintype.card F - 3 ∧
        (n a b c = 4 * Fintype.card F - 3 ↔
          a = 0 ∧ c = 0 ∧
            (Finset.univ.filter fun x : F => x ^ 3 = b).card = 3)) ∧
      ((∃ a b c : F, n a b c = 2 * Fintype.card F - 1) ∧
       (∃ a b c : F, n a b c = Fintype.card F - 1) ∧
       ((∃ a b c : F, n a b c = 4 * Fintype.card F - 3) ↔
         ∃ b : F,
           (Finset.univ.filter fun x : F => x ^ 3 = b).card = 3)) := by
  intro F _ _ _
  have hq : 2 ≤ Fintype.card F := two_le_card
  refine ⟨fun a b c x => card_fiber a b c x,
    fun a b c => card_agreeSet_eq a b c,
    fun b => roots_card_mem b,
    ?_, ?_⟩
  · intro a b c
    show (agreeSet a b c).card ≤ 4 * Fintype.card F - 3 ∧
      ((agreeSet a b c).card = 4 * Fintype.card F - 3 ↔
        a = 0 ∧ c = 0 ∧ (roots b).card = 3)
    have hagr := card_agreeSet_eq a b c
    have hr := roots_card_mem b
    have ht := resonant_card_le a b c
    have hrq : (roots b).card ≤ Fintype.card F := by
      have := Finset.card_le_card (Finset.subset_univ (roots b))
      rwa [Finset.card_univ] at this
    -- Key dichotomy: either at most one resonant root, or `a = c = 0`
    -- and every root resonates.
    have hdich : (resonant a b c).card ≤ 1
        ∨ (a = 0 ∧ c = 0 ∧ (resonant a b c).card = (roots b).card) := by
      by_cases ha : a = 0
      · by_cases hc : c = 0
        · right
          refine ⟨ha, hc, ?_⟩
          rw [ha, hc, resonant_eq_roots_of_zero]
        · left
          rw [ha, resonant_eq_empty_of_zero_ne hc]
          simp
      · left
        exact resonant_card_le_one_of_ne ha
    constructor
    · rcases hdich with ht1 | ⟨ha, hc, htr⟩
      · -- `n ≤ q + q = 2q ≤ 4q - 3`.
        have h1 : (resonant a b c).card * Fintype.card F
            ≤ Fintype.card F := by
          calc (resonant a b c).card * Fintype.card F
              ≤ 1 * Fintype.card F :=
                Nat.mul_le_mul_right _ ht1
            _ = Fintype.card F := one_mul _
        have hd : Fintype.card F - (roots b).card ≤ Fintype.card F :=
          Nat.sub_le _ _
        omega
      · rcases hr with hr | hr | hr <;> rw [hagr, htr, hr] <;> omega
    · constructor
      · intro heq
        rcases hdich with ht1 | ⟨ha, hc, htr⟩
        · exfalso
          have h1 : (resonant a b c).card * Fintype.card F
              ≤ Fintype.card F := by
            calc (resonant a b c).card * Fintype.card F
                ≤ 1 * Fintype.card F :=
                  Nat.mul_le_mul_right _ ht1
              _ = Fintype.card F := one_mul _
          have hd : Fintype.card F - (roots b).card ≤ Fintype.card F :=
            Nat.sub_le _ _
          omega
        · refine ⟨ha, hc, ?_⟩
          rcases hr with hr | hr | hr
          · rw [hagr, htr, hr] at heq; simp at heq; omega
          · rw [hagr, htr, hr] at heq; simp at heq; omega
          · exact hr
      · rintro ⟨ha, hc, hr3⟩
        have htr : (resonant a b c).card = (roots b).card := by
          rw [ha, hc, resonant_eq_roots_of_zero]
        rw [hagr, htr, hr3]; omega
  · -- Attained levels.
    have hroots0 : (roots (0 : F)).card = 1 := by
      have : roots (0 : F) = {0} := by
        ext x
        simp [mem_roots]
      rw [this, Finset.card_singleton]
    refine ⟨⟨0, 0, 0, ?_⟩, ⟨0, 0, 1, ?_⟩, ?_⟩
    · show (agreeSet 0 0 0).card = 2 * Fintype.card F - 1
      have hagr := card_agreeSet_eq (0 : F) 0 0
      rw [resonant_eq_roots_of_zero, hroots0] at hagr
      simp at hagr; omega
    · show (agreeSet 0 0 1).card = Fintype.card F - 1
      have hagr := card_agreeSet_eq (0 : F) 0 1
      rw [resonant_eq_empty_of_zero_ne one_ne_zero, hroots0] at hagr
      simp at hagr
      omega
    · constructor
      · rintro ⟨a, b, c, heq⟩
        change (agreeSet a b c).card = 4 * Fintype.card F - 3 at heq
        -- Reuse the equality classification via the formula directly.
        have hagr := card_agreeSet_eq a b c
        have hr := roots_card_mem b
        have ht := resonant_card_le a b c
        have hrq : (roots b).card ≤ Fintype.card F := by
          have := Finset.card_le_card (Finset.subset_univ (roots b))
          rwa [Finset.card_univ] at this
        have hdich : (resonant a b c).card ≤ 1
            ∨ (a = 0 ∧ c = 0
              ∧ (resonant a b c).card = (roots b).card) := by
          by_cases ha : a = 0
          · by_cases hc : c = 0
            · right
              refine ⟨ha, hc, ?_⟩
              rw [ha, hc, resonant_eq_roots_of_zero]
            · left
              rw [ha, resonant_eq_empty_of_zero_ne hc]
              simp
          · left
            exact resonant_card_le_one_of_ne ha
        refine ⟨b, ?_⟩
        rcases hdich with ht1 | ⟨ha, hc, htr⟩
        · exfalso
          have h1 : (resonant a b c).card * Fintype.card F
              ≤ Fintype.card F := by
            calc (resonant a b c).card * Fintype.card F
                ≤ 1 * Fintype.card F :=
                  Nat.mul_le_mul_right _ ht1
              _ = Fintype.card F := one_mul _
          have hd : Fintype.card F - (roots b).card ≤ Fintype.card F :=
            Nat.sub_le _ _
          omega
        · rcases hr with hr | hr | hr
          · rw [hagr, htr, hr] at heq; simp at heq; omega
          · rw [hagr, htr, hr] at heq; simp at heq; omega
          · exact hr
      · rintro ⟨b, hb⟩
        refine ⟨0, b, 0, ?_⟩
        show (agreeSet 0 b 0).card = 4 * Fintype.card F - 3
        have hagr := card_agreeSet_eq (0 : F) b 0
        rw [resonant_eq_roots_of_zero] at hagr
        have hb' : (roots b).card = 3 := hb
        have hrq : (roots b).card ≤ Fintype.card F := by
          have := Finset.card_le_card (Finset.subset_univ (roots b))
          rwa [Finset.card_univ] at this
        rw [hagr, hb']; omega

end CubicLinearCentreFrontier

#print axioms CubicLinearCentreFrontier.t5_cubic_linear_centre_exact_frontier
