-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

#check @Module.finrank_fintype_fun_eq_card
#check @Module.finrank_pi
#check @Pi.basisFun
#check @Prod.fst_add
#check @Prod.smul_fst

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Keccak196 core lemma: restricted Koszul-Z kernel has dimension at most 119

Formalisation of the core linear-algebra lemma of
`research/keccak-196-uniform-2026-12-27-malam/LAPORAN.md` §1, §3, §4, §6.

Setup (LAPORAN §1): slices `C = Fin 5 × Fin 5`, parameters `mu nu : C → C → F`
arbitrary, and a pair `w = (alpha, beta)` of functions `C → C → F` with
`alpha P P = 0`, `beta P P = 0`.  The kernel hypothesis is taken directly in
the form of Lemma 1 of the report: for every sector `s` and `P ≠ Q`, the
functions

  `x ↦ U_x(P,Q) - U_x(Q,P)` and `x ↦ V_x(P,Q) - V_x(Q,P)`

are constant, where

  `U_x(P,Q) = beta P (x, s+2) * mu (x,s) Q + [Q = (x,s)] * alpha P Q`,
  `V_x(P,Q) = alpha P (x, s+2) * nu (x,s) Q + [Q = (x,s)] * beta P Q`.

Conclusion: the kernel submodule `K mu nu` has `finrank ≤ 119`, for every
field `F` and every `mu, nu`.

Proof (LAPORAN §3–§4): constancy gives propagation `beta^(s+2) = 0 →
alpha^s = 0` and `alpha^(s+2) = 0 → beta^s = 0`; these form a 10-node cycle,
so projection of the kernel to the level `beta^2` (120 coordinates) is
injective and `finrank ≤ 120`.  If equality held, the projection would be
surjective; realising basis vectors then forces `mu` diagonal in sector `0`
(step 1), and one further basis vector forces `alpha^0 = 0`, contradicting
injectivity of the `alpha^0` projection via the cycle (step 2).

Out of scope / UNVERIFIED here: the bridge from the T3 tensor and its Koszul
complex to the Lemma-1 constancy hypothesis, the elimination of 150, and the
per-term bound `CP ≤ 24`.  This file is the isolated core lemma only.
-/

namespace Keccak196Core

/-- Slice index set `C = F₅²`, modelled with `Fin 5` so that concrete index
arithmetic is closed by `decide`. -/
abbrev C : Type := Fin 5 × Fin 5

variable {F : Type*} [Field F]

/-- Ambient space of pairs `(alpha, beta)`. -/
abbrev W (F : Type*) : Type _ := (C → C → F) × (C → C → F)

/-- `U_x(P,Q)` of LAPORAN §1 (sector `s`): the `beta`/`mu` term plus the
spike `[Q = (x,s)] * alpha P Q`, written with an indicator factor so that
linearity in `w` is plain ring arithmetic. -/
def U (mu : C → C → F) (w : W F) (s : Fin 5) (P Q : C) (x : Fin 5) : F :=
  w.2 P (x, s + 2) * mu (x, s) Q + (if Q = (x, s) then 1 else 0) * w.1 P Q

/-- `V_x(P,Q)` of LAPORAN §1: the `alpha`/`nu` term plus the spike
`[Q = (x,s)] * beta P Q`. -/
def V (nu : C → C → F) (w : W F) (s : Fin 5) (P Q : C) (x : Fin 5) : F :=
  w.1 P (x, s + 2) * nu (x, s) Q + (if Q = (x, s) then 1 else 0) * w.2 P Q

/-- The difference whose constancy in `x` is the `U`-half of Lemma 1. -/
def DU (mu : C → C → F) (w : W F) (s : Fin 5) (P Q : C) (x : Fin 5) : F :=
  U mu w s P Q x - U mu w s Q P x

/-- The difference whose constancy in `x` is the `V`-half of Lemma 1. -/
def DV (nu : C → C → F) (w : W F) (s : Fin 5) (P Q : C) (x : Fin 5) : F :=
  V nu w s P Q x - V nu w s Q P x

/-- Kernel predicate: vanishing diagonal plus Lemma-1 constancy of `U`/`V`
differences in every sector. -/
def IsKer (mu nu : C → C → F) (w : W F) : Prop :=
  (∀ P, w.1 P P = 0 ∧ w.2 P P = 0) ∧
    ∀ s P Q, P ≠ Q →
      (∀ x x', DU mu w s P Q x = DU mu w s P Q x') ∧
      (∀ x x', DV nu w s P Q x = DV nu w s P Q x')

/-- The restricted kernel as a submodule of the ambient pair space. -/
def K (mu nu : C → C → F) : Submodule F (W F) where
  carrier := {w | IsKer mu nu w}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun P => ⟨?_, ?_⟩, fun s P Q hPQ => ⟨?_, ?_⟩⟩
    · simp [Prod.fst_add, Pi.add_apply, (ha1 P).1, (hb1 P).1]
    · simp [Prod.snd_add, Pi.add_apply, (ha1 P).2, (hb1 P).2]
    · intro x x'
      have h1 := (ha2 s P Q hPQ).1 x x'
      have h2 := (hb2 s P Q hPQ).1 x x'
      simp only [DU, U, Prod.fst_add, Prod.snd_add, Pi.add_apply] at h1 h2 ⊢
      linear_combination h1 + h2
    · intro x x'
      have h1 := (ha2 s P Q hPQ).2 x x'
      have h2 := (hb2 s P Q hPQ).2 x x'
      simp only [DV, V, Prod.fst_add, Prod.snd_add, Pi.add_apply] at h1 h2 ⊢
      linear_combination h1 + h2
  zero_mem' := by
    refine ⟨fun P => ⟨?_, ?_⟩, fun s P Q _ => ⟨?_, ?_⟩⟩ <;>
      simp [DU, DV, U, V]
  smul_mem' := by
    rintro r a ⟨ha1, ha2⟩
    refine ⟨fun P => ⟨?_, ?_⟩, fun s P Q hPQ => ⟨?_, ?_⟩⟩
    · simp [(ha1 P).1]
    · simp [(ha1 P).2]
    · intro x x'
      have h1 := (ha2 s P Q hPQ).1 x x'
      simp only [DU, U, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] at h1 ⊢
      linear_combination r * h1
    · intro x x'
      have h1 := (ha2 s P Q hPQ).2 x x'
      simp only [DV, V, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] at h1 ⊢
      linear_combination r * h1

lemma mem_K_iff {mu nu : C → C → F} {w : W F} :
    w ∈ K mu nu ↔ IsKer mu nu w :=
  Iff.rfl

/-- There is an index in `Fin 5` distinct from two given indices; used to
pick the auxiliary point `x₀` of Lemma 2 (LAPORAN §3). -/
lemma exists_ne_ne (a b : Fin 5) : ∃ x : Fin 5, x ≠ a ∧ x ≠ b := by
  have h : ∀ a b : Fin 5, ∃ x : Fin 5, x ≠ a ∧ x ≠ b := by decide
  exact h a b

/-- The level `alpha^s` vanishes: `alpha P (x,s) = 0` for all `P, x`. -/
def Alev (w : W F) (s : Fin 5) : Prop :=
  ∀ P x, w.1 P (x, s) = 0

/-- The level `beta^s` vanishes: `beta P (x,s) = 0` for all `P, x`. -/
def Blev (w : W F) (s : Fin 5) : Prop :=
  ∀ P x, w.2 P (x, s) = 0

/-- Propagation, `U`-half (LAPORAN §3, Lemma 2, zero form): if the level
`beta^(s+2)` vanishes then so does `alpha^s`.  Only the constancy equation
at `x = x_Q` versus an auxiliary `x₀` is needed; no explicit formula for
the constant is required. -/
lemma A_of_B {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu) {s : Fin 5}
    (hB : Blev w (s + 2)) : Alev w s := by
  obtain ⟨hdiag, hconst⟩ := mem_K_iff.mp hw
  intro P x
  by_cases hP : P = (x, s)
  · subst hP
    exact (hdiag (x, s)).1
  · obtain ⟨x0, hx0P, hx0x⟩ := exists_ne_ne P.1 x
    have hP0 : P ≠ (x0, s) :=
      fun h => hx0P (congrArg Prod.fst h).symm
    have h := (hconst s P (x, s) hP).1 x x0
    simp only [DU, U] at h
    rw [hB P x, hB (x, s) x, hB P x0, hB (x, s) x0] at h
    simp [hP, hP0, Ne.symm hx0x] at h
    exact h

/-- Propagation, `V`-half: if the level `alpha^(s+2)` vanishes then so does
`beta^s`. -/
lemma B_of_A {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu) {s : Fin 5}
    (hA : Alev w (s + 2)) : Blev w s := by
  obtain ⟨hdiag, hconst⟩ := mem_K_iff.mp hw
  intro P x
  by_cases hP : P = (x, s)
  · subst hP
    exact (hdiag (x, s)).2
  · obtain ⟨x0, hx0P, hx0x⟩ := exists_ne_ne P.1 x
    have hP0 : P ≠ (x0, s) :=
      fun h => hx0P (congrArg Prod.fst h).symm
    have h := (hconst s P (x, s) hP).2 x x0
    simp only [DV, V] at h
    rw [hA P x, hA (x, s) x, hA P x0, hA (x, s) x0] at h
    simp [hP, hP0, Ne.symm hx0x] at h
    exact h

/-- Propagation with the target level named explicitly, so concrete levels
can be chained by `decide`-checked index arithmetic. -/
lemma A_of_B' {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu)
    {s t : Fin 5} (ht : t = s + 2) (hB : Blev w t) : Alev w s := by
  subst ht
  exact A_of_B hw hB

/-- Explicit-level form of `B_of_A`. -/
lemma B_of_A' {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu)
    {s t : Fin 5} (ht : t = s + 2) (hA : Alev w t) : Blev w s := by
  subst ht
  exact B_of_A hw hA

/-- The 10-node cycle (LAPORAN §3): vanishing of `beta^2` propagates
`beta^2 → alpha^0 → beta^3 → alpha^1 → beta^4 → alpha^2 → beta^0 →
alpha^3 → beta^1 → alpha^4` (and back to `beta^2`), hence `w = 0`. -/
lemma eq_zero_of_B2 {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu)
    (hB2 : Blev w 2) : w = 0 := by
  have hA0 : Alev w 0 := A_of_B' hw (by decide) hB2
  have hB3 : Blev w 3 := B_of_A' hw (by decide) hA0
  have hA1 : Alev w 1 := A_of_B' hw (by decide) hB3
  have hB4 : Blev w 4 := B_of_A' hw (by decide) hA1
  have hA2 : Alev w 2 := A_of_B' hw (by decide) hB4
  have hB0 : Blev w 0 := B_of_A' hw (by decide) hA2
  have hA3 : Alev w 3 := A_of_B' hw (by decide) hB0
  have hB1 : Blev w 1 := B_of_A' hw (by decide) hA3
  have hA4 : Alev w 4 := A_of_B' hw (by decide) hB1
  have hA : ∀ s : Fin 5, Alev w s := by
    intro s
    fin_cases s
    · exact hA0
    · exact hA1
    · exact hA2
    · exact hA3
    · exact hA4
  have hB : ∀ s : Fin 5, Blev w s := by
    intro s
    fin_cases s
    · exact hB0
    · exact hB1
    · exact hB2
    · exact hB3
    · exact hB4
  apply Prod.ext <;> funext P Q
  · simpa using hA Q.2 P Q.1
  · simpa using hB Q.2 P Q.1

/-- Vanishing of `alpha^0` also forces `w = 0`: the cycle
`alpha^0 → beta^3 → alpha^1 → beta^4 → alpha^2 → beta^0 → alpha^3 →
beta^1 → alpha^4 → beta^2` reaches `beta^2`. -/
lemma eq_zero_of_A0 {mu nu : C → C → F} {w : W F} (hw : w ∈ K mu nu)
    (hA0 : Alev w 0) : w = 0 := by
  have hB3 : Blev w 3 := B_of_A' hw (by decide) hA0
  have hA1 : Alev w 1 := A_of_B' hw (by decide) hB3
  have hB4 : Blev w 4 := B_of_A' hw (by decide) hA1
  have hA2 : Alev w 2 := A_of_B' hw (by decide) hB4
  have hB0 : Blev w 0 := B_of_A' hw (by decide) hA2
  have hA3 : Alev w 3 := A_of_B' hw (by decide) hB0
  have hB1 : Blev w 1 := B_of_A' hw (by decide) hA3
  have hA4 : Alev w 4 := A_of_B' hw (by decide) hB1
  have hB2 : Blev w 2 := B_of_A' hw (by decide) hA4
  exact eq_zero_of_B2 hw hB2

/-- Coordinates of the level `beta^2`: pairs `(P, x)` with `(x, 2) ≠ P`.
There are `125 - 5 = 120` of them. -/
abbrev LevelIdx : Type :=
  {q : C × Fin 5 // (q.2, (2 : Fin 5)) ≠ q.1}

/-- Projection of the kernel to the level `beta^2`. -/
def proj (mu nu : C → C → F) : K mu nu →ₗ[F] (LevelIdx → F) where
  toFun w q := w.1.2 q.1.1 (q.1.2, 2)
  map_add' w w' := by
    funext q
    simp
  map_smul' r w := by
    funext q
    simp [smul_eq_mul]

lemma proj_apply {mu nu : C → C → F} (w : K mu nu) (q : LevelIdx) :
    proj mu nu w q = w.1.2 q.1.1 (q.1.2, 2) :=
  rfl

/-- The level `beta^2` has dimension 120. -/
lemma finrank_level : Module.finrank F (LevelIdx → F) = 120 := by
  rw [Module.finrank_fintype_fun_eq_card]
  decide

/-- The projection to `beta^2` is injective, by the 10-node cycle. -/
lemma proj_injective (mu nu : C → C → F) :
    Function.Injective (proj mu nu) := by
  intro w w' h
  have hsub : proj mu nu (w - w') = 0 := by
    rw [map_sub, h, sub_self]
  have hdiag := (mem_K_iff.mp (w - w').2).1
  have hB2 : Blev (w - w').1 2 := by
    intro P x
    by_cases hPx : (x, (2 : Fin 5)) = P
    · rw [← hPx]
      exact (hdiag P).2
    · have hcoord := congrFun hsub ⟨(P, x), hPx⟩
      rw [proj_apply] at hcoord
      simpa using hcoord
  have hzero : (w - w').1 = 0 := eq_zero_of_B2 (w - w').2 hB2
  have : w - w' = 0 := Subtype.ext hzero
  exact sub_eq_zero.mp this

/-- Coordinate value of a kernel element realising a basis vector of the
level `beta^2`: `beta P (x,2)` is `1` at the centre `(P₀, x₀)` and `0`
at every other coordinate (the diagonal case `(x,2) = P` is covered by
`beta P P = 0`). -/
lemma beta_single {mu nu : C → C → F} {w : K mu nu} {P0 : C} {x0 : Fin 5}
    (hcoord : (x0, (2 : Fin 5)) ≠ P0)
    (hw : proj mu nu w = Pi.single ⟨(P0, x0), hcoord⟩ 1)
    {P : C} {x : Fin 5} :
    w.1.2 P (x, 2) = if (P, x) = (P0, x0) then 1 else 0 := by
  by_cases hPx : (x, (2 : Fin 5)) = P
  · have hne : (P, x) ≠ (P0, x0) := by
      intro hh
      apply hcoord
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      change P = P0 at h1
      change x = x0 at h2
      calc (x0, (2 : Fin 5)) = (x, 2) := by rw [h2]
        _ = P := hPx
        _ = P0 := h1
    rw [if_neg hne, ← hPx]
    exact ((mem_K_iff.mp w.2).1 (x, 2)).2
  · have hcoord' := congrFun hw ⟨(P, x), hPx⟩
    rw [proj_apply, Pi.single_apply] at hcoord'
    by_cases hh : (P, x) = (P0, x0)
    · rw [if_pos hh]
      rw [if_pos (Subtype.ext hh)] at hcoord'
      exact hcoord'
    · rw [if_neg hh]
      rw [if_neg (fun hsub => hh (congrArg Subtype.val hsub))] at hcoord'
      exact hcoord'

/-- **Core lemma (LAPORAN §4).** For every field `F` and all parameters
`mu, nu`, the restricted kernel has dimension at most 119. -/
theorem finrank_kernel_le_119 (mu nu : C → C → F) :
    Module.finrank F (K mu nu) ≤ 119 := by
  have hle : Module.finrank F (K mu nu) ≤ 120 := by
    have h := LinearMap.finrank_le_finrank_of_injective (proj mu nu)
      (proj_injective mu nu)
    rwa [finrank_level] at h
  by_contra hnot
  push_neg at hnot
  have heq : Module.finrank F (K mu nu) = 120 := by omega
  -- Equality of dimensions makes the injective projection surjective.
  have hsurj : Function.Surjective (proj mu nu) := by
    have hiff := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := proj mu nu) (by rw [heq, finrank_level])
    exact hiff.mp (proj_injective mu nu)
  have h02 : (0 : Fin 5) + 2 = 2 := by decide
  -- Step 1 (LAPORAN §4): surjectivity forces `mu` diagonal in sector 0.
  have hmu : ∀ x Q, Q ≠ (x, 0) → mu (x, 0) Q = 0 := by
    intro x Q hQ
    obtain ⟨P, hP2, hPQ⟩ : ∃ P : C, P.2 = 1 ∧ P ≠ Q := by
      by_cases h : Q = (0, 1)
      · exact ⟨(1, 1), rfl, by rw [h]; decide⟩
      · exact ⟨(0, 1), rfl, fun hh => h hh.symm⟩
    obtain ⟨x', hx'x, hx'Q⟩ := exists_ne_ne x Q.1
    have hcoord : (x, (2 : Fin 5)) ≠ P := by
      intro h
      have h2 := congrArg Prod.snd h
      rw [hP2] at h2
      exact (by decide : (2 : Fin 5) ≠ 1) h2
    obtain ⟨w, hw⟩ := hsurj (Pi.single ⟨(P, x), hcoord⟩ 1)
    have hbeta : ∀ P' x', w.1.2 P' (x', 2) =
        if (P', x') = (P, x) then 1 else 0 :=
      fun P' x' => beta_single hcoord hw
    obtain ⟨hdiag, hconst⟩ := mem_K_iff.mp w.2
    have hP0 : P ≠ (x, 0) := by
      intro h
      have h2 := congrArg Prod.snd h
      rw [hP2] at h2
      exact (by decide : (1 : Fin 5) ≠ 0) h2
    have hP0' : P ≠ (x', 0) := by
      intro h
      have h2 := congrArg Prod.snd h
      rw [hP2] at h2
      exact (by decide : (1 : Fin 5) ≠ 0) h2
    have hQ0' : Q ≠ (x', 0) :=
      fun h => hx'Q (congrArg Prod.fst h).symm
    have h := (hconst 0 P Q hPQ).1 x x'
    simp only [DU, U] at h
    rw [h02, hbeta P x, hbeta Q x, hbeta P x', hbeta Q x'] at h
    simp [hQ, hP0, hP0', hQ0', hPQ, Ne.symm hPQ, hx'x] at h
    exact h
  -- Step 2 (LAPORAN §4): the basis vector at `((0,0), 0)` forces
  -- `alpha^0 = 0`, contradicting the cycle.
  have hcoord : ((0 : Fin 5), (2 : Fin 5)) ≠ (0, 0) := by decide
  obtain ⟨w, hw⟩ := hsurj (Pi.single ⟨((0, 0), 0), hcoord⟩ 1)
  have hbeta : ∀ P' x', w.1.2 P' (x', 2) =
      if (P', x') = ((0, 0), 0) then 1 else 0 :=
    fun P' x' => beta_single hcoord hw
  have hbeta1 : w.1.2 (0, 0) (0, 2) = 1 := by
    rw [hbeta (0, 0) 0, if_pos rfl]
  obtain ⟨hdiag, hconst⟩ := mem_K_iff.mp w.2
  have hA0 : Alev w.1 0 := by
    intro P x
    by_cases hP : P = (x, 0)
    · subst hP
      exact (hdiag (x, 0)).1
    · obtain ⟨x0, hx0P, hx0x⟩ := exists_ne_ne P.1 x
      have hP0 : P ≠ (x0, 0) :=
        fun h => hx0P (congrArg Prod.fst h).symm
      have hQ0 : (x, (0 : Fin 5)) ≠ (x0, 0) := by
        intro h
        exact hx0x (congrArg Prod.fst h).symm
      have h := (hconst 0 P (x, 0) hP).1 x x0
      simp only [DU, U] at h
      rw [h02, hmu x P hP, hmu x0 (x, 0) hQ0, hmu x0 P hP0] at h
      simp [hP, hP0, hQ0] at h
      -- `h : beta P (x,2) * mu (x,0) (x,0) + alpha P (x,0) = 0`, and the
      -- `beta` factor vanishes: its only possible nonzero coordinate
      -- `((0,0), 0)` would give `P = (x, 0)`, excluded by `hP`.
      have hbeta0 : w.1.2 P (x, 2) = 0 := by
        rw [hbeta P x, if_neg]
        intro hh
        apply hP
        have h1 := congrArg Prod.fst hh
        have h2 := congrArg Prod.snd hh
        change P = (0, 0) at h1
        change x = 0 at h2
        rw [h1, h2]
      rw [hbeta0] at h
      simpa using h
  have hw0 : w.1 = 0 := eq_zero_of_A0 w.2 hA0
  rw [hw0] at hbeta1
  simp at hbeta1

end Keccak196Core

#print axioms Keccak196Core.finrank_kernel_le_119
