-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Keccak197 core lemma: p=2 restricted Koszul-Z kernel dimension at most 1060

Formalisation of the uniform kernel bound of
`research/keccak-197-lemma-2026-12-28-malam/child-alt2/LAPORAN.md` §1–§4
(which proves `≤ 1057`; the formal bound here is `≤ 1060`, still below the
`1103` threshold needed for `13800 ≤ 1060 + 276 * r` to force `r ≥ 47`).

Setup: slices `C = Fin 5 × Fin 5`, parameters `mu nu : C → C → F` arbitrary,
and a pair `w = (alpha, beta)` of functions `C → C → C → F`, antisymmetric in
the first two arguments and vanishing when the third argument equals one of
the first two or the first two coincide.  The kernel hypothesis is the full
constancy of the two spike functions: for every sector `s` and distinct
`P Q R`, the functions `x ↦ Ft mu w s P Q R x` and `x ↦ Gt nu w s P Q R x`
are constant, where (with `l = s + 2`)

  `Ft = beta Q R (x,l) mu (x,s) P - beta P R (x,l) mu (x,s) Q
        + beta P Q (x,l) mu (x,s) R + spike_alpha`,
  `spike_alpha = [(x,s)=P] alpha Q R (x,s) - [(x,s)=Q] alpha P R (x,s)
        + [(x,s)=R] alpha P Q (x,s)`,

and `Gt` is the same with `alpha/beta` and `mu/nu` swapped.  On valid points
`(x,s) ∉ {P,Q,R}` the spike vanishes and `Ft` is the `F_U(x)` of the report
for `U = {P,Q,R}`; on invalid points constancy expresses the next level
`alpha^s` through `beta^(s+2)` (the report's `Phi`).

Proof by the report's three cases on the ten blocks `(mu,s)`, `(nu,s)`,
where a row `x` of a block is *deviating* if `mu (x,s) R ≠ 0` for some
`R ≠ (x,s)`:

* some block has two deviating rows: selected constancy equations at a fixed
  reference point outside the two rows determine `≥ 408` pivot coordinates
  of the level `beta^(s+2)` (1380 coordinates) from the others, so the
  kernel injects into the remaining `≤ 972` coordinates (report §2, with
  the reference point fixed in advance and a union bound for the pivot
  count, instead of the report's good/bad analysis);
* some block has exactly one deviating row `x0`: then `K_U = 0` for that
  node, the next level `alpha^s` decomposes into five blocks, the four
  diagonal blocks are supported on `253` coordinates each, and the `x0`
  block factors through the kernel of the selected equations
  `F_U(x0) = 0`, of dimension `≤ 276 - 228 = 48`; total `≤ 1060`
  (report §3);
* every block is diagonal: three propagation steps show the level
  `alpha^1` is supported on `5 * 210 = 1050` coordinates (report §4).

Projection of the kernel to any single level is injective by the 10-node
propagation cycle (report §1).  The `nu` cases follow from the `mu` cases
by the symmetry swapping the two components.
-/

namespace Keccak197Core

/-- Slice index set `C = F₅²`. -/
abbrev C : Type := Fin 5 × Fin 5

/-- Lexicographic order on slices, via the numeric code `5 * x + y`
(`C` has no linear order instance). -/
def PairLT (P Q : C) : Prop := P.1.val * 5 + P.2.val < Q.1.val * 5 + Q.2.val

instance (P Q : C) : Decidable (PairLT P Q) := by
  unfold PairLT
  infer_instance

lemma pairLT_trichotomy (P Q : C) : PairLT P Q ∨ P = Q ∨ PairLT Q P := by
  rcases lt_trichotomy (P.1.val * 5 + P.2.val) (Q.1.val * 5 + Q.2.val) with
    h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    have h1 : P.1.val = Q.1.val := by
      have := P.1.isLt; have := P.2.isLt; have := Q.1.isLt; have := Q.2.isLt
      omega
    have h2 : P.2.val = Q.2.val := by
      have := P.1.isLt; have := P.2.isLt; have := Q.1.isLt; have := Q.2.isLt
      omega
    apply Prod.ext
    · exact Fin.ext h1
    · exact Fin.ext h2
  · exact Or.inr (Or.inr h)

lemma pairLT_ne {P Q : C} (h : PairLT P Q) : P ≠ Q := by
  intro heq
  subst heq
  exact lt_irrefl _ h

lemma pairLT_asymm {P Q : C} (h : PairLT Q P) : ¬PairLT P Q :=
  fun h' => lt_asymm h h'

variable {F : Type*} [Field F]

/-- Ambient space of pairs `(alpha, beta)`, each a function of a pair of
slices and a third slice. -/
abbrev W2 (F : Type*) : Type _ := (C → C → C → F) × (C → C → C → F)

/-- The `mu`-spike function `Ft` (sector `s`, ordered triple `P Q R`). -/
def Ft (mu : C → C → F) (w : W2 F) (s : Fin 5) (P Q R : C) (x : Fin 5) : F :=
  w.2 Q R (x, s + 2) * mu (x, s) P - w.2 P R (x, s + 2) * mu (x, s) Q +
    w.2 P Q (x, s + 2) * mu (x, s) R +
    ((if (x, s) = P then w.1 Q R (x, s) else 0) -
      (if (x, s) = Q then w.1 P R (x, s) else 0) +
      (if (x, s) = R then w.1 P Q (x, s) else 0))

/-- The `nu`-spike function `Gt`. -/
def Gt (nu : C → C → F) (w : W2 F) (s : Fin 5) (P Q R : C) (x : Fin 5) : F :=
  w.1 Q R (x, s + 2) * nu (x, s) P - w.1 P R (x, s + 2) * nu (x, s) Q +
    w.1 P Q (x, s + 2) * nu (x, s) R +
    ((if (x, s) = P then w.2 Q R (x, s) else 0) -
      (if (x, s) = Q then w.2 P R (x, s) else 0) +
      (if (x, s) = R then w.2 P Q (x, s) else 0))

/-- Kernel predicate: antisymmetry, diagonal vanishing, and constancy of
the spike functions in every sector. -/
def IsKer2 (mu nu : C → C → F) (w : W2 F) : Prop :=
  (∀ P Q T, w.1 P Q T = -w.1 Q P T) ∧
  (∀ P Q T, w.2 P Q T = -w.2 Q P T) ∧
  (∀ P T, w.1 P P T = 0) ∧
  (∀ P T, w.2 P P T = 0) ∧
  (∀ P Q, w.1 P Q P = 0 ∧ w.1 P Q Q = 0) ∧
  (∀ P Q, w.2 P Q P = 0 ∧ w.2 P Q Q = 0) ∧
  ∀ s P Q R, P ≠ Q → P ≠ R → Q ≠ R →
    (∀ x x', Ft mu w s P Q R x = Ft mu w s P Q R x') ∧
    (∀ x x', Gt nu w s P Q R x = Gt nu w s P Q R x')

lemma Ft_add (mu : C → C → F) (w w' : W2 F) (s : Fin 5) (P Q R : C)
    (x : Fin 5) : Ft mu (w + w') s P Q R x = Ft mu w s P Q R x + Ft mu w' s P Q R x := by
  simp only [Ft, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  split_ifs <;> ring

lemma Ft_smul (mu : C → C → F) (r : F) (w : W2 F) (s : Fin 5) (P Q R : C)
    (x : Fin 5) : Ft mu (r • w) s P Q R x = r * Ft mu w s P Q R x := by
  simp only [Ft, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma Gt_add (nu : C → C → F) (w w' : W2 F) (s : Fin 5) (P Q R : C)
    (x : Fin 5) : Gt nu (w + w') s P Q R x = Gt nu w s P Q R x + Gt nu w' s P Q R x := by
  simp only [Gt, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  split_ifs <;> ring

lemma Gt_smul (nu : C → C → F) (r : F) (w : W2 F) (s : Fin 5) (P Q R : C)
    (x : Fin 5) : Gt nu (r • w) s P Q R x = r * Gt nu w s P Q R x := by
  simp only [Gt, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The p=2 restricted kernel as a submodule of the ambient pair space. -/
def K2 (mu nu : C → C → F) : Submodule F (W2 F) where
  carrier := {w | IsKer2 mu nu w}
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
    refine ⟨fun P Q T => ?_, fun P Q T => ?_, fun P T => ?_, fun P T => ?_,
      fun P Q => ⟨?_, ?_⟩, fun P Q => ⟨?_, ?_⟩, fun s P Q R h1 h2 h3 => ⟨?_, ?_⟩⟩
    · simp only [Prod.fst_add, Pi.add_apply]
      rw [ha1 P Q T, hb1 P Q T]
      ring
    · simp only [Prod.snd_add, Pi.add_apply]
      rw [ha2 P Q T, hb2 P Q T]
      ring
    · simp [ha3, hb3]
    · simp [ha4, hb4]
    · simp [(ha5 P Q).1, (hb5 P Q).1]
    · simp [(ha5 P Q).2, (hb5 P Q).2]
    · simp [(ha6 P Q).1, (hb6 P Q).1]
    · simp [(ha6 P Q).2, (hb6 P Q).2]
    · intro x x'
      rw [Ft_add, Ft_add, (ha7 s P Q R h1 h2 h3).1 x x', (hb7 s P Q R h1 h2 h3).1 x x']
    · intro x x'
      rw [Gt_add, Gt_add, (ha7 s P Q R h1 h2 h3).2 x x', (hb7 s P Q R h1 h2 h3).2 x x']
  smul_mem' := by
    rintro r a ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
    refine ⟨fun P Q T => ?_, fun P Q T => ?_, fun P T => ?_, fun P T => ?_,
      fun P Q => ⟨?_, ?_⟩, fun P Q => ⟨?_, ?_⟩, fun s P Q R h1 h2 h3 => ⟨?_, ?_⟩⟩
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      rw [ha1 P Q T]
      ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [ha2 P Q T]
      ring
    · simp [ha3]
    · simp [ha4]
    · simp [(ha5 P Q).1]
    · simp [(ha5 P Q).2]
    · simp [(ha6 P Q).1]
    · simp [(ha6 P Q).2]
    · intro x x'
      rw [Ft_smul, Ft_smul, (ha7 s P Q R h1 h2 h3).1 x x']
    · intro x x'
      rw [Gt_smul, Gt_smul, (ha7 s P Q R h1 h2 h3).2 x x']
  zero_mem' := by
    refine ⟨fun P Q T => ?_, fun P Q T => ?_, fun P T => ?_, fun P T => ?_,
      fun P Q => ⟨?_, ?_⟩, fun P Q => ⟨?_, ?_⟩, fun s P Q R h1 h2 h3 => ⟨?_, ?_⟩⟩ <;>
      simp [Ft, Gt]

/-- Symmetry: swapping the components exchanges the `mu` and `nu` roles. -/
lemma isKer2_swap {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w) :
    IsKer2 nu mu (w.2, w.1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  refine ⟨h2, h1, h4, h3, h6, h5, fun s P Q R a b c => ⟨?_, ?_⟩⟩
  · intro x x'
    exact (h7 s P Q R a b c).2 x x'
  · intro x x'
    exact (h7 s P Q R a b c).1 x x'

/-- The swap as a linear equivalence of kernels. -/
def swapEquiv (mu nu : C → C → F) : K2 mu nu ≃ₗ[F] K2 nu mu where
  toFun w := ⟨(w.1.2, w.1.1), isKer2_swap w.2⟩
  map_add' w w' := by
    apply Subtype.ext
    apply Prod.ext <;> funext P Q T <;> simp
  map_smul' r w := by
    apply Subtype.ext
    apply Prod.ext <;> funext P Q T <;> simp [smul_eq_mul]
  invFun w := ⟨(w.1.2, w.1.1), isKer2_swap w.2⟩
  left_inv w := by
    apply Subtype.ext
    apply Prod.ext <;> rfl
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext <;> rfl

lemma finrank_K2_swap (mu nu : C → C → F) :
    Module.finrank F (K2 mu nu) = Module.finrank F (K2 nu mu) :=
  LinearEquiv.finrank_eq (swapEquiv mu nu)

/-- A row `x` of the block `(mu, s)` is deviating if it has a nonzero
entry off the diagonal slice `(x, s)`. -/
def Dev (mu : C → C → F) (s x : Fin 5) : Prop :=
  ∃ R, R ≠ (x, s) ∧ mu (x, s) R ≠ 0

lemma exists_z_ne (s x0 : Fin 5) (P Q R : C) :
    ∃ z : Fin 5, z ≠ x0 ∧ (z, s) ≠ P ∧ (z, s) ≠ Q ∧ (z, s) ≠ R := by
  by_contra hcon
  have hall : ∀ z : Fin 5, z = x0 ∨ (z, s) = P ∨ (z, s) = Q ∨ (z, s) = R := by
    intro z
    rcases eq_or_ne z x0 with h | h
    · exact Or.inl h
    rcases eq_or_ne (z, s) P with hP | hP
    · exact Or.inr (Or.inl hP)
    rcases eq_or_ne (z, s) Q with hQ | hQ
    · exact Or.inr (Or.inr (Or.inl hQ))
    rcases eq_or_ne (z, s) R with hR | hR
    · exact Or.inr (Or.inr (Or.inr hR))
    · exact absurd ⟨z, h, hP, hQ, hR⟩ hcon
  have hsub : (Finset.univ : Finset (Fin 5)) ⊆ {x0, P.1, Q.1, R.1} := by
    intro z _
    rcases hall z with h | h | h | h
    · simp [h]
    · have hz : z = P.1 := congrArg Prod.fst h
      simp [hz]
    · have hz : z = Q.1 := congrArg Prod.fst h
      simp [hz]
    · have hz : z = R.1 := congrArg Prod.fst h
      simp [hz]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ] at hcard
  simp only [Fintype.card_fin] at hcard
  have hle : ({x0, P.1, Q.1, R.1} : Finset (Fin 5)).card ≤ 4 := by
    have h1 := Finset.card_insert_le x0 ({P.1, Q.1, R.1} : Finset (Fin 5))
    have h2 := Finset.card_insert_le P.1 ({Q.1, R.1} : Finset (Fin 5))
    have h3 := Finset.card_insert_le Q.1 ({R.1} : Finset (Fin 5))
    simp at h3
    omega
  omega

lemma exists_ne_ne_fin5 (a b : Fin 5) : ∃ x : Fin 5, x ≠ a ∧ x ≠ b := by
  revert a b
  decide

/-! ## Generic dimension lemmas -/

/-- Restriction of a coordinate map to the complement of a pivot set. -/
def restrictCompl {ι M : Type*} [DecidableEq ι] [Fintype ι] [AddCommGroup M] [Module F M]
    (Ψ : M →ₗ[F] (ι → F)) (P : Finset ι) : M →ₗ[F] ({i : ι // i ∈ Pᶜ} → F) where
  toFun w i := Ψ w i.1
  map_add' w w' := by funext i; simp
  map_smul' r w := by funext i; simp

/-- If pivot coordinates of an injective coordinate map are determined by
the non-pivot coordinates, the domain injects into the non-pivot
coordinates. -/
lemma finrank_le_card_sub_of_determine {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module F M] (Ψ : M →ₗ[F] (ι → F))
    (hΨ : Function.Injective Ψ) (P : Finset ι)
    (hdet : ∀ w : M, (∀ i ∉ P, Ψ w i = 0) → ∀ i ∈ P, Ψ w i = 0) :
    Module.finrank F M ≤ Fintype.card ι - P.card := by
  have hΦ : Function.Injective (restrictCompl Ψ P) := by
    intro w w' h
    have hsub : restrictCompl Ψ P (w - w') = 0 := by rw [map_sub, h, sub_self]
    have hnon : ∀ i ∉ P, Ψ (w - w') i = 0 := by
      intro i hi
      have := congrFun hsub ⟨i, Finset.mem_compl.mpr hi⟩
      simpa [restrictCompl] using this
    have hall : Ψ (w - w') = 0 := by
      funext i
      by_cases hi : i ∈ P
      · exact hdet (w - w') hnon i hi
      · exact hnon i hi
    have hzero : w - w' = 0 := by
      have h0 : Ψ (w - w') = Ψ 0 := by rw [hall, map_zero]
      exact hΨ h0
    exact sub_eq_zero.mp hzero
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := restrictCompl Ψ P) hΦ
  rw [Module.finrank_fintype_fun_eq_card] at hle
  have hcard : Fintype.card {i : ι // i ∈ Pᶜ} = Fintype.card ι - P.card := by
    rw [Fintype.card_coe, Finset.card_compl]
  rwa [hcard] at hle

/-- Restriction of a range element to supporting coordinates. -/
def restrictSupport {ι M : Type*} [AddCommGroup M] [Module F M]
    (Ψ : M →ₗ[F] (ι → F)) (cond : ι → Prop) :
    (LinearMap.range Ψ) →ₗ[F] ({i : ι // cond i} → F) where
  toFun v i := v.1 i.1
  map_add' v v' := by funext i; simp
  map_smul' r v := by funext i; simp

/-- If the range of a coordinate map is supported on a subtype of
coordinates, its dimension is at most the number of supporting
coordinates. -/
lemma finrank_range_le_card_support {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module F M] (Ψ : M →ₗ[F] (ι → F))
    (cond : ι → Prop) [DecidablePred cond]
    (hsupp : ∀ w i, ¬cond i → Ψ w i = 0) :
    Module.finrank F (LinearMap.range Ψ) ≤ Fintype.card {i : ι // cond i} := by
  have hΦ : Function.Injective (restrictSupport Ψ cond) := by
    intro v v' h
    obtain ⟨w, hw⟩ := v.2
    obtain ⟨w', hw'⟩ := v'.2
    apply Subtype.ext
    funext i
    by_cases hi : cond i
    · have := congrFun h ⟨i, hi⟩
      simpa [restrictSupport] using this
    · have h1 : v.1 i = 0 := by rw [← hw]; exact hsupp w i hi
      have h2 : v'.1 i = 0 := by rw [← hw']; exact hsupp w' i hi
      rw [h1, h2]
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := restrictSupport Ψ cond) hΦ
  rwa [Module.finrank_fintype_fun_eq_card] at hle

/-- The map into the product of component ranges. -/
def rangePiMap {ι : Fin 5 → Type*} {M : Type*}
    [AddCommGroup M] [Module F M] (Ψ : M →ₗ[F] (∀ x, ι x → F)) :
    M →ₗ[F] (∀ x, LinearMap.range ((LinearMap.proj x).comp Ψ)) where
  toFun w x := ⟨Ψ w x, ⟨w, rfl⟩⟩
  map_add' w w' := by
    funext x
    apply Subtype.ext
    simp
  map_smul' r w := by
    funext x
    apply Subtype.ext
    simp

/-- Block decomposition bound: an injective map into a product of five
coordinate spaces has domain dimension at most the sum of the component
range dimensions. -/
lemma finrank_le_sum_range {ι : Fin 5 → Type*} [∀ x, Fintype (ι x)] {M : Type*}
    [AddCommGroup M] [Module F M] (Ψ : M →ₗ[F] (∀ x, ι x → F))
    (hΨ : Function.Injective Ψ) (b : Fin 5 → ℕ)
    (hb : ∀ x, Module.finrank F (LinearMap.range ((LinearMap.proj x).comp Ψ)) ≤ b x) :
    Module.finrank F M ≤ ∑ x, b x := by
  have hΦ : Function.Injective (rangePiMap Ψ) := by
    intro w w' h
    apply hΨ
    funext x
    have := congrFun h x
    exact congrArg Subtype.val this
  have hle := LinearMap.finrank_le_finrank_of_injective (f := rangePiMap Ψ) hΦ
  refine le_trans hle ?_
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_le_sum fun x _ => hb x

set_option maxRecDepth 16384 in
/-- Counting pairs avoiding a small set of slices, by a union bound. -/
lemma card_pairs_avoiding_ge (A : Finset C) :
    300 - 24 * A.card ≤
      Fintype.card {p : C × C // PairLT p.1 p.2 ∧ p.1 ∉ A ∧ p.2 ∉ A} := by
  have htotal : (Finset.univ.filter (fun p : C × C => PairLT p.1 p.2)).card = 300 := by
    have h : Fintype.card {p : C × C // PairLT p.1 p.2} = 300 := by decide
    rwa [Fintype.card_subtype] at h
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun p : C × C => PairLT p.1 p.2))
    (p := fun p : C × C => p.1 ∉ A ∧ p.2 ∉ A)
  have hbad : ((Finset.univ.filter (fun p : C × C => PairLT p.1 p.2)).filter
      (fun p : C × C => ¬(p.1 ∉ A ∧ p.2 ∉ A))).card ≤ 24 * A.card := by
    have hsub : (Finset.univ.filter (fun p : C × C => PairLT p.1 p.2)).filter
          (fun p : C × C => ¬(p.1 ∉ A ∧ p.2 ∉ A)) ⊆
        A.biUnion (fun a => Finset.univ.filter
          (fun p : C × C => PairLT p.1 p.2 ∧ (p.1 = a ∨ p.2 = a))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hlt, hmeet⟩ := hp
      by_cases h : p.1 ∈ A
      · exact Finset.mem_biUnion.mpr ⟨p.1, h, by
          simp [Finset.mem_filter, hlt]⟩
      · have h2 : p.2 ∈ A := by
          by_contra h2
          exact hmeet ⟨h, h2⟩
        exact Finset.mem_biUnion.mpr ⟨p.2, h2, by
          simp [Finset.mem_filter, hlt]⟩
    have h24 : ∀ a : C,
        (Finset.univ.filter (fun p : C × C => PairLT p.1 p.2 ∧ (p.1 = a ∨ p.2 = a))).card
          = 24 := by
      intro a
      revert a
      decide
    calc ((Finset.univ.filter (fun p : C × C => PairLT p.1 p.2)).filter
          (fun p : C × C => ¬(p.1 ∉ A ∧ p.2 ∉ A))).card
        ≤ (A.biUnion (fun a => Finset.univ.filter
            (fun p : C × C => PairLT p.1 p.2 ∧ (p.1 = a ∨ p.2 = a)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a ∈ A, (Finset.univ.filter
            (fun p : C × C => PairLT p.1 p.2 ∧ (p.1 = a ∨ p.2 = a))).card :=
          Finset.card_biUnion_le
      _ = 24 * A.card := by
          rw [Finset.sum_congr rfl (fun a _ => h24 a), Finset.sum_const,
            smul_eq_mul, mul_comm]
  have hcard : Fintype.card {p : C × C // PairLT p.1 p.2 ∧ p.1 ∉ A ∧ p.2 ∉ A}
      = ((Finset.univ.filter (fun p : C × C => PairLT p.1 p.2)).filter
          (fun p : C × C => p.1 ∉ A ∧ p.2 ∉ A)).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  rw [hcard]
  omega

/-! ## Levels, projections, propagation -/

/-- Coordinates of a level: ordered pair `PairLT P Q` and column `x`, with the
level slice `(x, l)` outside the pair.  There are `5 * 276 = 1380`. -/
abbrev Coord (l : Fin 5) : Type :=
  {c : C × C × Fin 5 // PairLT c.1 c.2.1 ∧ (c.2.2, l) ≠ c.1 ∧ (c.2.2, l) ≠ c.2.1}

set_option maxRecDepth 16384 in
lemma card_coord (l : Fin 5) : Fintype.card (Coord l) = 1380 := by
  revert l
  decide

/-- Coordinates of one block of a level: pairs avoiding `(x, l)`. -/
abbrev BlockCoord (x l : Fin 5) : Type :=
  {p : C × C // PairLT p.1 p.2 ∧ (x, l) ≠ p.1 ∧ (x, l) ≠ p.2}

set_option maxRecDepth 16384 in
lemma card_blockCoord (x l : Fin 5) : Fintype.card (BlockCoord x l) = 276 := by
  revert x l
  decide

/-- Projection of the kernel to the `beta` level `l`. -/
def projB {mu nu : C → C → F} (l : Fin 5) :
    K2 mu nu →ₗ[F] (Coord l → F) where
  toFun w c := w.1.2 c.1.1 c.1.2.1 (c.1.2.2, l)
  map_add' w w' := by funext c; simp
  map_smul' r w := by funext c; simp

/-- Projection of the kernel to the `alpha` level `l`. -/
def projA {mu nu : C → C → F} (l : Fin 5) :
    K2 mu nu →ₗ[F] (Coord l → F) where
  toFun w c := w.1.1 c.1.1 c.1.2.1 (c.1.2.2, l)
  map_add' w w' := by funext c; simp
  map_smul' r w := by funext c; simp

/-- Propagation: if the `beta` level `s + 2` vanishes, so does the
`alpha` level `s` (spike constancy against a valid reference point). -/
lemma alpha_level_eq_zero {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w)
    (s : Fin 5) (hB : ∀ P Q x, w.2 P Q (x, s + 2) = 0) :
    ∀ P Q x, w.1 P Q (x, s) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  intro P Q x
  by_cases hPQ : P = Q
  · rw [hPQ]; exact h3 Q (x, s)
  by_cases hP : (x, s) = P
  · rw [← hP]; exact (h5 (x, s) Q).1
  by_cases hQ : (x, s) = Q
  · rw [← hQ]; exact (h5 P (x, s)).2
  obtain ⟨z, hz, hzP, hzQ, hzx⟩ := exists_z_ne s x P Q (x, s)
  have hconst := (h7 s P Q (x, s) hPQ (fun h => hP h.symm)
    (fun h => hQ h.symm)).1 x z
  have hFz : Ft mu w s P Q (x, s) z = 0 := by
    unfold Ft
    rw [hB Q (x, s) z, hB P (x, s) z, hB P Q z,
      ite_eq_right hzP, ite_eq_right hzQ, ite_eq_right hzx]
    simp
  have hFx : Ft mu w s P Q (x, s) x = w.1 P Q (x, s) := by
    unfold Ft
    rw [hB Q (x, s) x, hB P (x, s) x, hB P Q x,
      ite_eq_right hP, ite_eq_right hQ, ite_eq_left rfl]
    simp
  rw [hFx, hFz] at hconst
  exact hconst

/-- Propagation, swapped: if the `alpha` level `s + 2` vanishes, so does
the `beta` level `s`. -/
lemma beta_level_eq_zero {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w)
    (s : Fin 5) (hA : ∀ P Q x, w.1 P Q (x, s + 2) = 0) :
    ∀ P Q x, w.2 P Q (x, s) = 0 :=
  alpha_level_eq_zero (isKer2_swap hw) s hA

lemma fin5_cycle_arith (l : Fin 5) :
    l - 2 + 2 = l ∧ l - 4 + 2 = l - 2 ∧ l - 6 + 2 = l - 4 ∧
    l - 8 + 2 = l - 6 ∧ l - 10 + 2 = l - 8 ∧ l - 12 + 2 = l - 10 ∧
    l - 14 + 2 = l - 12 ∧ l - 16 + 2 = l - 14 ∧ l - 18 + 2 = l - 16 ∧
    l - 0 = l := by
  revert l
  decide

/-- If the `beta` level `l` of a kernel element vanishes, the element is
zero: the 10-node propagation cycle reaches every level of both types. -/
lemma eq_zero_of_projB_eq_zero {mu nu : C → C → F} {w : K2 mu nu} (l : Fin 5)
    (h : projB l w = 0) : w = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := w.2
  have hB : ∀ P Q x, w.1.2 P Q (x, l) = 0 := by
    intro P Q x
    by_cases hPQ : P = Q
    · rw [hPQ]; exact h4 Q (x, l)
    by_cases huP : (x, l) = P
    · rw [← huP]; exact (h6 (x, l) Q).1
    by_cases huQ : (x, l) = Q
    · rw [← huQ]; exact (h6 P (x, l)).2
    rcases pairLT_trichotomy P Q with hlt | heq | hgt
    · have hc := congrFun h ⟨(P, Q, x), hlt, huP, huQ⟩
      simpa [projB] using hc
    · exact absurd heq hPQ
    · have hc := congrFun h ⟨(Q, P, x), hgt, huQ, huP⟩
      have : w.1.2 Q P (x, l) = 0 := by simpa [projB] using hc
      rw [h2 P Q (x, l), this, neg_zero]
  -- The 10-node cycle, levels written as `l - k`.
  obtain ⟨e2, e4, e6, e8, e10, e12, e14, e16, e18, e0⟩ := fin5_cycle_arith l
  have hB0 : ∀ P Q x, w.1.2 P Q (x, l - 0) = 0 := by
    intro P Q x
    rw [e0]
    exact hB P Q x
  have hA2 : ∀ P Q x, w.1.1 P Q (x, l - 2) = 0 :=
    alpha_level_eq_zero w.2 (l - 2) (by intro P Q x; rw [e2]; exact hB P Q x)
  have hB4 : ∀ P Q x, w.1.2 P Q (x, l - 4) = 0 :=
    beta_level_eq_zero w.2 (l - 4) (by intro P Q x; rw [e4]; exact hA2 P Q x)
  have hA6 : ∀ P Q x, w.1.1 P Q (x, l - 6) = 0 :=
    alpha_level_eq_zero w.2 (l - 6) (by intro P Q x; rw [e6]; exact hB4 P Q x)
  have hB8 : ∀ P Q x, w.1.2 P Q (x, l - 8) = 0 :=
    beta_level_eq_zero w.2 (l - 8) (by intro P Q x; rw [e8]; exact hA6 P Q x)
  have hA10 : ∀ P Q x, w.1.1 P Q (x, l - 10) = 0 :=
    alpha_level_eq_zero w.2 (l - 10) (by intro P Q x; rw [e10]; exact hB8 P Q x)
  have hB12 : ∀ P Q x, w.1.2 P Q (x, l - 12) = 0 :=
    beta_level_eq_zero w.2 (l - 12) (by intro P Q x; rw [e12]; exact hA10 P Q x)
  have hA14 : ∀ P Q x, w.1.1 P Q (x, l - 14) = 0 :=
    alpha_level_eq_zero w.2 (l - 14) (by intro P Q x; rw [e14]; exact hB12 P Q x)
  have hB16 : ∀ P Q x, w.1.2 P Q (x, l - 16) = 0 :=
    beta_level_eq_zero w.2 (l - 16) (by intro P Q x; rw [e16]; exact hA14 P Q x)
  have hA18 : ∀ P Q x, w.1.1 P Q (x, l - 18) = 0 :=
    alpha_level_eq_zero w.2 (l - 18) (by intro P Q x; rw [e18]; exact hB16 P Q x)
  apply Subtype.ext
  apply Prod.ext <;> funext P Q T
  · have hcases : T.2 = l - 2 ∨ T.2 = l - 6 ∨ T.2 = l - 10 ∨ T.2 = l - 14 ∨
        T.2 = l - 18 := by
      have hall : ∀ (l : Fin 5) (T : C),
          T.2 = l - 2 ∨ T.2 = l - 6 ∨ T.2 = l - 10 ∨ T.2 = l - 14 ∨
            T.2 = l - 18 := by decide
      exact hall l T
    have hT : T = (T.1, T.2) := (Prod.ext rfl rfl).symm
    rcases hcases with hc | hc | hc | hc | hc <;>
      rw [hT, hc]
    · exact hA2 P Q T.1
    · exact hA6 P Q T.1
    · exact hA10 P Q T.1
    · exact hA14 P Q T.1
    · exact hA18 P Q T.1
  · have hcases : T.2 = l - 0 ∨ T.2 = l - 4 ∨ T.2 = l - 8 ∨ T.2 = l - 12 ∨
        T.2 = l - 16 := by
      have hall : ∀ (l : Fin 5) (T : C),
          T.2 = l - 0 ∨ T.2 = l - 4 ∨ T.2 = l - 8 ∨ T.2 = l - 12 ∨
            T.2 = l - 16 := by decide
      exact hall l T
    have hT : T = (T.1, T.2) := (Prod.ext rfl rfl).symm
    rcases hcases with hc | hc | hc | hc | hc <;>
      rw [hT, hc]
    · exact hB0 P Q T.1
    · exact hB4 P Q T.1
    · exact hB8 P Q T.1
    · exact hB12 P Q T.1
    · exact hB16 P Q T.1

lemma projB_injective {mu nu : C → C → F} (l : Fin 5) :
    Function.Injective (projB (mu := mu) (nu := nu) l) := by
  intro w w' h
  have hsub : projB l (w - w') = 0 := by rw [map_sub, h, sub_self]
  have := eq_zero_of_projB_eq_zero l hsub
  exact sub_eq_zero.mp this

lemma eq_zero_of_projA_eq_zero {mu nu : C → C → F} {w : K2 mu nu} (l : Fin 5)
    (h : projA l w = 0) : w = 0 := by
  have hswap : projB l (swapEquiv mu nu w) = 0 := by
    funext c
    have hc := congrFun h c
    simpa [projA, projB, swapEquiv] using hc
  have := eq_zero_of_projB_eq_zero l hswap
  have hinj := (swapEquiv mu nu).injective
  have h0 : swapEquiv mu nu w = swapEquiv mu nu 0 := by rw [this, map_zero]
  exact hinj h0

lemma projA_injective {mu nu : C → C → F} (l : Fin 5) :
    Function.Injective (projA (mu := mu) (nu := nu) l) := by
  intro w w' h
  have hsub : projA l (w - w') = 0 := by rw [map_sub, h, sub_self]
  have := eq_zero_of_projA_eq_zero l hsub
  exact sub_eq_zero.mp this

/-! ## The `K_U = 0` formula and diagonal support -/

/-- At a diagonal valid point the spike function vanishes: this is the
report's `K_U = 0`. -/
lemma Ft_eq_zero_of_diagonal {mu : C → C → F} {w : W2 F} {s : Fin 5}
    {P Q R : C} {z : Fin 5}
    (hdiag : ∀ T, T ≠ (z, s) → mu (z, s) T = 0)
    (hP : (z, s) ≠ P) (hQ : (z, s) ≠ Q) (hR : (z, s) ≠ R) :
    Ft mu w s P Q R z = 0 := by
  unfold Ft
  rw [hdiag P (Ne.symm hP), hdiag Q (Ne.symm hQ), hdiag R (Ne.symm hR),
    ite_eq_right hP, ite_eq_right hQ, ite_eq_right hR]
  simp

/-- If every row of the block `(mu, s)` except possibly `x0` is diagonal,
then `K_U = 0` for this node and the next level `alpha^s` is expressed
through `beta^(s+2)` by the spike formula (report §3). -/
lemma alpha_formula {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w)
    {s x0 : Fin 5} (hdiag : ∀ x, x ≠ x0 → ¬Dev mu s x)
    (P Q : C) (x : Fin 5) :
    w.1 P Q (x, s) =
      -(w.2 Q (x, s) (x, s + 2) * mu (x, s) P -
        w.2 P (x, s) (x, s + 2) * mu (x, s) Q +
        w.2 P Q (x, s + 2) * mu (x, s) (x, s)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  by_cases hPQ : P = Q
  · rw [← hPQ, h3, h4]
    simp
  by_cases hP : (x, s) = P
  · have e1 : w.1 P Q (x, s) = 0 := by rw [hP]; exact (h5 P Q).1
    rw [e1, hP, h2 Q P (x, s + 2), h4]
    ring
  by_cases hQ : (x, s) = Q
  · have e1 : w.1 P Q (x, s) = 0 := by rw [hQ]; exact (h5 P Q).2
    rw [e1, hQ, h2 P Q (x, s + 2), h4]
    ring
  obtain ⟨z, hz, hzP, hzQ, hzx⟩ := exists_z_ne s x0 P Q (x, s)
  have hzdiag : ∀ T, T ≠ (z, s) → mu (z, s) T = 0 := by
    intro T hT
    by_contra hne
    exact hdiag z hz ⟨T, hT, hne⟩
  have hconst := (h7 s P Q (x, s) hPQ (fun h => hP h.symm)
    (fun h => hQ h.symm)).1 x z
  rw [Ft_eq_zero_of_diagonal hzdiag hzP hzQ hzx] at hconst
  unfold Ft at hconst
  rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_left rfl] at hconst
  linear_combination hconst

/-- Diagonal block support: if every row of `(mu, s)` is diagonal, then
`alpha P Q (x, s)` vanishes unless the pair `{P, Q}` avoids both column
slices `(x, s)` and `(x, s + 2)` (report §3, diagonal blocks; §4). -/
lemma alpha_eq_zero_of_support {mu nu : C → C → F} {w : W2 F}
    (hw : IsKer2 mu nu w) {s x0 x : Fin 5} (hx : x ≠ x0)
    (hdiag : ∀ y, y ≠ x0 → ¬Dev mu s y)
    {P Q : C}
    (h : P = (x, s) ∨ Q = (x, s) ∨ P = (x, s + 2) ∨ Q = (x, s + 2)) :
    w.1 P Q (x, s) = 0 := by
  have hw0 := hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  rcases h with rfl | rfl | rfl | rfl
  · exact (h5 (x, s) Q).1
  · exact (h5 P (x, s)).2
  · -- `P = (x, s+2)`: use the formula with distinguished row `x` itself;
    -- all other rows are diagonal, and row `x` is diagonal too.
    have hform := alpha_formula hw0 (s := s) (x0 := x0)
      hdiag (x, s + 2) Q x
    have hmuQ : mu (x, s) Q = if Q = (x, s) then mu (x, s) (x, s) else 0 := by
      by_cases hQ : Q = (x, s)
      · rw [ite_eq_left hQ, hQ]
      · rw [ite_eq_right hQ]
        by_contra hne
        exact hdiag x hx ⟨Q, hQ, hne⟩
    have hmuP : mu (x, s) (x, s + 2) = 0 := by
      by_contra hne
      apply hdiag x hx
      refine ⟨(x, s + 2), ?_, hne⟩
      intro hcon
      have hcon2 := congrArg Prod.snd hcon
      have hall : ∀ s : Fin 5, s + 2 ≠ s := by decide
      exact hall s hcon2
    rw [hform, hmuP, hmuQ, (h6 (x, s + 2) Q).1]
    by_cases hQ : Q = (x, s)
    · rw [ite_eq_left hQ, hQ, h2 (x, s + 2) (x, s) (x, s + 2),
        (h6 (x, s) (x, s + 2)).2]
      simp
    · rw [ite_eq_right hQ]
      simp
  · have hform := alpha_formula hw0 (s := s) (x0 := x0) hdiag P (x, s + 2) x
    have hmuP : mu (x, s) P = if P = (x, s) then mu (x, s) (x, s) else 0 := by
      by_cases hP : P = (x, s)
      · rw [ite_eq_left hP, hP]
      · rw [ite_eq_right hP]
        by_contra hne
        exact hdiag x hx ⟨P, hP, hne⟩
    have hmuQ : mu (x, s) (x, s + 2) = 0 := by
      by_contra hne
      apply hdiag x hx
      refine ⟨(x, s + 2), ?_, hne⟩
      intro hcon
      have hcon2 := congrArg Prod.snd hcon
      have hall : ∀ s : Fin 5, s + 2 ≠ s := by decide
      exact hall s hcon2
    rw [hform, hmuQ, hmuP, (h6 P (x, s + 2)).2]
    by_cases hP : P = (x, s)
    · rw [ite_eq_left hP, hP, h2 (x, s + 2) (x, s) (x, s + 2),
        (h6 (x, s) (x, s + 2)).2]
      simp
    · rw [ite_eq_right hP]
      simp

/-- Diagonal block support, all rows diagonal. -/
lemma alpha_eq_zero_of_diagonal_block {mu nu : C → C → F} {w : W2 F}
    (hw : IsKer2 mu nu w) {s : Fin 5} (hdiag : ∀ x, ¬Dev mu s x)
    {P Q : C} {x : Fin 5}
    (h : P = (x, s) ∨ Q = (x, s) ∨ P = (x, s + 2) ∨ Q = (x, s + 2)) :
    w.1 P Q (x, s) = 0 := by
  obtain ⟨x0, hx0, -⟩ := exists_ne_ne_fin5 x x
  exact alpha_eq_zero_of_support hw (Ne.symm hx0) (fun y _ => hdiag y) h

/-- Diagonal block support, swapped (`nu` version). -/
lemma beta_eq_zero_of_diagonal_block {mu nu : C → C → F} {w : W2 F}
    (hw : IsKer2 mu nu w) {s : Fin 5} (hdiag : ∀ x, ¬Dev nu s x)
    {P Q : C} {x : Fin 5}
    (h : P = (x, s) ∨ Q = (x, s) ∨ P = (x, s + 2) ∨ Q = (x, s + 2)) :
    w.2 P Q (x, s) = 0 :=
  alpha_eq_zero_of_diagonal_block (isKer2_swap hw) hdiag h

/-- The `K_U = 0` formula, swapped (`nu` version). -/
lemma beta_formula {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w)
    {s x0 : Fin 5} (hdiag : ∀ x, x ≠ x0 → ¬Dev nu s x)
    (P Q : C) (x : Fin 5) :
    w.2 P Q (x, s) =
      -(w.1 Q (x, s) (x, s + 2) * nu (x, s) P -
        w.1 P (x, s) (x, s + 2) * nu (x, s) Q +
        w.1 P Q (x, s + 2) * nu (x, s) (x, s)) :=
  alpha_formula (isKer2_swap hw) hdiag P Q x

/-! ## Case 1: a block with two deviating rows (report §2) -/

set_option maxRecDepth 16384 in
lemma exists_xref (s x0 x1 : Fin 5) (R : C) :
    ∃ z : Fin 5, z ≠ x0 ∧ z ≠ x1 ∧ (z, s) ≠ R := by
  revert s x0 x1 R
  decide

lemma card_insert_three_le (a b c : C) :
    ({a, b, c} : Finset C).card ≤ 3 := by
  have h1 := Finset.card_insert_le a ({b, c} : Finset C)
  have h2 := Finset.card_insert_le b ({c} : Finset C)
  simp at h2
  omega

lemma card_insert_four_le (a b c d : C) :
    ({a, b, c, d} : Finset C).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset C)
  have h2 := Finset.card_insert_le b ({c, d} : Finset C)
  have h3 := Finset.card_insert_le c ({d} : Finset C)
  simp at h3
  omega

lemma finrank_le_972_of_two_dev {mu nu : C → C → F} {s x0 x1 : Fin 5}
    (hx : x0 ≠ x1) (h0 : Dev mu s x0) (h1 : Dev mu s x1) :
    Module.finrank F (K2 mu nu) ≤ 972 := by
  obtain ⟨R0, hR0ne, hR0⟩ := h0
  obtain ⟨R1, hR1ne, hR1⟩ := h1
  obtain ⟨xref0, hxr0x0, hxr0x1, hxr0R⟩ := exists_xref s x0 x1 R0
  obtain ⟨xref1, hxr1x0, hxr1x1, hxr1R⟩ := exists_xref s x0 x1 R1
  set A0 : Finset C := {R0, (x0, s), (x0, s + 2), (xref0, s)} with hA0
  set A1 : Finset C := {R1, (x1, s), (x1, s + 2), (xref1, s)} with hA1
  -- Pivot coordinates: block `x0` pairs avoiding `A0`, block `x1` pairs
  -- avoiding `A1`.
  let coordOf0 : {p : C × C // PairLT p.1 p.2 ∧ p.1 ∉ A0 ∧ p.2 ∉ A0} → Coord (s + 2) :=
    fun p => ⟨(p.1.1, p.1.2, x0), p.2.1,
      fun h => p.2.2.1 (by simp only [] at h; rw [← h]; simp [hA0]),
      fun h => p.2.2.2 (by simp only [] at h; rw [← h]; simp [hA0])⟩
  let coordOf1 : {p : C × C // PairLT p.1 p.2 ∧ p.1 ∉ A1 ∧ p.2 ∉ A1} → Coord (s + 2) :=
    fun p => ⟨(p.1.1, p.1.2, x1), p.2.1,
      fun h => p.2.2.1 (by simp only [] at h; rw [← h]; simp [hA1]),
      fun h => p.2.2.2 (by simp only [] at h; rw [← h]; simp [hA1])⟩
  set P0 : Finset (Coord (s + 2)) := Finset.univ.image coordOf0 with hP0
  set P1 : Finset (Coord (s + 2)) := Finset.univ.image coordOf1 with hP1
  set Pset : Finset (Coord (s + 2)) := P0 ∪ P1 with hPset
  have hinj0 : Function.Injective coordOf0 := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun c : Coord (s + 2) => c.1.1) h
    · exact congrArg (fun c : Coord (s + 2) => c.1.2.1) h
  have hinj1 : Function.Injective coordOf1 := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun c : Coord (s + 2) => c.1.1) h
    · exact congrArg (fun c : Coord (s + 2) => c.1.2.1) h
  have hcardP0 : 204 ≤ P0.card := by
    rw [hP0, Finset.card_image_of_injective _ hinj0, Finset.card_univ]
    have h := card_pairs_avoiding_ge A0
    have hA : A0.card ≤ 4 := by rw [hA0]; exact card_insert_four_le _ _ _ _
    omega
  have hcardP1 : 204 ≤ P1.card := by
    rw [hP1, Finset.card_image_of_injective _ hinj1, Finset.card_univ]
    have h := card_pairs_avoiding_ge A1
    have hA : A1.card ≤ 4 := by rw [hA1]; exact card_insert_four_le _ _ _ _
    omega
  have hdisj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]
    intro c hc0 hc1
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hc0
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hc1
    apply hx
    have e1 : c.1.2.2 = x0 := by rw [← hp]
    have e2 : c.1.2.2 = x1 := by rw [← hq]
    rw [← e1, e2]
  have hcardP : 408 ≤ Pset.card := by
    rw [hPset, Finset.card_union_of_disjoint hdisj]
    omega
  -- Determination of pivot coordinates.
  have hdet : ∀ w : K2 mu nu, (∀ c ∉ Pset, projB (s + 2) w c = 0) →
      ∀ c ∈ Pset, projB (s + 2) w c = 0 := by
    intro w hnon
    obtain ⟨hanti1, hanti2, hdiag1, hdiag2, hdiagA, hdiagB, hconst⟩ := w.2
    have hcoord_not_mem : ∀ c : Coord (s + 2),
        (c.1.2.2 ≠ x0 ∧ c.1.2.2 ≠ x1) ∨
        (c.1.2.2 = x0 ∧ (c.1.1 = R0 ∨ c.1.2.1 = R0)) ∨
        (c.1.2.2 = x1 ∧ (c.1.1 = R1 ∨ c.1.2.1 = R1)) → c ∉ Pset := by
      intro c hc hmem
      rcases Finset.mem_union.mp hmem with hm | hm
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
        have hcx : c.1.2.2 = x0 := by rw [← hp]
        have hc1 : c.1.1 = p.1.1 := by rw [← hp]
        have hc2 : c.1.2.1 = p.1.2 := by rw [← hp]
        rcases hc with ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨h, -⟩
        · exact h hcx
        · exact p.2.2.1 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (hc1.symm.trans h))
        · exact p.2.2.2 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (hc2.symm.trans h))
        · exact hx (hcx.symm.trans h)
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
        have hcx : c.1.2.2 = x1 := by rw [← hp]
        have hc1 : c.1.1 = p.1.1 := by rw [← hp]
        have hc2 : c.1.2.1 = p.1.2 := by rw [← hp]
        rcases hc with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h | h⟩
        · exact h hcx
        · exact hx (h.symm.trans hcx)
        · exact p.2.2.1 (by simp only [hA1, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (hc1.symm.trans h))
        · exact p.2.2.2 (by simp only [hA1, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (hc2.symm.trans h))
    have hBzero : ∀ (M N : C) (x : Fin 5), M ≠ N →
        (x ≠ x0 ∧ x ≠ x1) ∨ (x = x0 ∧ (M = R0 ∨ N = R0)) ∨
        (x = x1 ∧ (M = R1 ∨ N = R1)) →
        w.1.2 M N (x, s + 2) = 0 := by
      intro M N x hMN hxcase
      by_cases huM : (x, s + 2) = M
      · rw [← huM]; exact (hdiagB (x, s + 2) N).1
      by_cases huN : (x, s + 2) = N
      · rw [← huN]; exact (hdiagB M (x, s + 2)).2
      rcases pairLT_trichotomy M N with hlt | heq | hgt
      · have hc := hnon ⟨(M, N, x), hlt, huM, huN⟩ (hcoord_not_mem _ (by
          rcases hxcase with h | ⟨h, hM | hN⟩ | ⟨h, hM | hN⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h, Or.inl hM⟩)
          · exact Or.inr (Or.inl ⟨h, Or.inr hN⟩)
          · exact Or.inr (Or.inr ⟨h, Or.inl hM⟩)
          · exact Or.inr (Or.inr ⟨h, Or.inr hN⟩)))
        simpa [projB] using hc
      · exact absurd heq hMN
      · have hc := hnon ⟨(N, M, x), hgt, huN, huM⟩ (hcoord_not_mem _ (by
          rcases hxcase with h | ⟨h, hM | hN⟩ | ⟨h, hM | hN⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h, Or.inr hM⟩)
          · exact Or.inr (Or.inl ⟨h, Or.inl hN⟩)
          · exact Or.inr (Or.inr ⟨h, Or.inr hM⟩)
          · exact Or.inr (Or.inr ⟨h, Or.inl hN⟩)))
        have hNM : w.1.2 N M (x, s + 2) = 0 := by simpa [projB] using hc
        rw [hanti2 M N (x, s + 2), hNM, neg_zero]
    -- One deviating row: its pivot coordinates vanish.
    have hpivot : ∀ (xi xref : Fin 5) (Ri P Q : C),
        (xi = x0 ∧ Ri = R0 ∨ xi = x1 ∧ Ri = R1) →
        xref ≠ x0 → xref ≠ x1 → (xref, s) ≠ Ri → Ri ≠ (xi, s) →
        mu (xi, s) Ri ≠ 0 → PairLT P Q →
        P ∉ ({Ri, (xi, s), (xi, s + 2), (xref, s)} : Finset C) →
        Q ∉ ({Ri, (xi, s), (xi, s + 2), (xref, s)} : Finset C) →
        w.1.2 P Q (xi, s + 2) = 0 := by
      intro xi xref Ri P Q hrow hxr0 hxr1 hxrR hRi hmu hPQ hP hQ
      have hPne : P ≠ Ri ∧ P ≠ (xi, s) ∧ P ≠ (xref, s) := by
        refine ⟨fun h => hP (by simp [h]), fun h => hP (by simp [h]),
          fun h => hP (by simp [h])⟩
      have hQne : Q ≠ Ri ∧ Q ≠ (xi, s) ∧ Q ≠ (xref, s) := by
        refine ⟨fun h => hQ (by simp [h]), fun h => hQ (by simp [h]),
          fun h => hQ (by simp [h])⟩
      have hcase : ∀ M N : C, M = Ri ∨ N = Ri → M ≠ N →
          w.1.2 M N (xi, s + 2) = 0 := by
        intro M N hMN hne
        apply hBzero M N xi hne
        rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, hMN⟩)
        · exact Or.inr (Or.inr ⟨rfl, hMN⟩)
      have hFxi : Ft mu w.1 s Ri P Q xi
          = w.1.2 P Q (xi, s + 2) * mu (xi, s) Ri := by
        unfold Ft
        rw [hcase Ri Q (Or.inl rfl) (fun h => hQne.1 h.symm),
          hcase Ri P (Or.inl rfl) (fun h => hPne.1 h.symm),
          ite_eq_right (fun h => hRi h.symm), ite_eq_right (fun h => hPne.2.1 h.symm),
          ite_eq_right (fun h => hQne.2.1 h.symm)]
        ring
      have hFxref : Ft mu w.1 s Ri P Q xref = 0 := by
        unfold Ft
        rw [hBzero P Q xref (pairLT_ne hPQ) (Or.inl ⟨hxr0, hxr1⟩),
          hBzero Ri Q xref (fun h => hQne.1 h.symm) (Or.inl ⟨hxr0, hxr1⟩),
          hBzero Ri P xref (fun h => hPne.1 h.symm) (Or.inl ⟨hxr0, hxr1⟩),
          ite_eq_right hxrR, ite_eq_right (fun h => hPne.2.2 h.symm),
          ite_eq_right (fun h => hQne.2.2 h.symm)]
        simp
      have hconst' := (hconst s Ri P Q (fun h => hPne.1 h.symm)
        (fun h => hQne.1 h.symm) (pairLT_ne hPQ)).1 xi xref
      rw [hFxi, hFxref] at hconst'
      rcases mul_eq_zero.mp hconst' with h | h
      · exact h
      · exact absurd h hmu
    intro c hc
    rcases Finset.mem_union.mp hc with hm | hm
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
      rw [← hp]
      show projB (s + 2) w (coordOf0 p) = 0
      simp only [projB, coordOf0]
      exact hpivot x0 xref0 R0 p.1.1 p.1.2 (Or.inl ⟨rfl, rfl⟩)
        hxr0x0 hxr0x1 hxr0R hR0ne hR0 p.2.1 p.2.2.1 p.2.2.2
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
      rw [← hp]
      show projB (s + 2) w (coordOf1 p) = 0
      simp only [projB, coordOf1]
      exact hpivot x1 xref1 R1 p.1.1 p.1.2 (Or.inr ⟨rfl, rfl⟩)
        hxr1x0 hxr1x1 hxr1R hR1ne hR1 p.2.1 p.2.2.1 p.2.2.2
  have hle := finrank_le_card_sub_of_determine
    (projB (mu := mu) (nu := nu) (s + 2))
    (projB_injective (mu := mu) (nu := nu) (s + 2)) Pset hdet
  rw [card_coord] at hle
  omega

/-! ## Case 2: a block with exactly one deviating row (report §3) -/

/-- Extension of a block function to all pairs, antisymmetrically and by
zero on pairs containing the level slice `(x, l)`. -/
def Bext {x l : Fin 5} (v : BlockCoord x l → F) (M N : C) : F :=
  if h : PairLT M N ∧ (x, l) ≠ M ∧ (x, l) ≠ N then v ⟨(M, N), h⟩
  else if h : PairLT N M ∧ (x, l) ≠ M ∧ (x, l) ≠ N then
    -v ⟨(N, M), h.1, h.2.2, h.2.1⟩
  else 0

lemma Bext_add {x l : Fin 5} (v v' : BlockCoord x l → F) (M N : C) :
    Bext (v + v') M N = Bext v M N + Bext v' M N := by
  unfold Bext
  split_ifs <;> simp only [Pi.add_apply, add_zero]; ring

lemma Bext_smul {x l : Fin 5} (r : F) (v : BlockCoord x l → F) (M N : C) :
    Bext (r • v) M N = r * Bext v M N := by
  unfold Bext
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul, mul_zero]; ring

lemma Bext_of_lt {x l : Fin 5} (v : BlockCoord x l → F) {M N : C}
    (h : PairLT M N ∧ (x, l) ≠ M ∧ (x, l) ≠ N) :
    Bext v M N = v ⟨(M, N), h⟩ := by
  unfold Bext
  rw [dite_eq_left h]

/-- The extension of the `beta` block of a kernel element is the `beta`
level itself. -/
lemma Bext_blockB {mu nu : C → C → F} {w : W2 F} (hw : IsKer2 mu nu w)
    (x l : Fin 5) (M N : C) :
    Bext (fun p : BlockCoord x l => w.2 p.1.1 p.1.2 (x, l)) M N
      = w.2 M N (x, l) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  unfold Bext
  by_cases hMN : M = N
  · subst hMN
    rw [dite_eq_right (by simp [PairLT]), dite_eq_right (by simp [PairLT]), h4]
  by_cases huM : (x, l) = M
  · rw [dite_eq_right (by simp [huM]), dite_eq_right (by simp [huM]), ← huM]
    exact ((h6 (x, l) N).1).symm
  by_cases huN : (x, l) = N
  · rw [dite_eq_right (by simp [huN]), dite_eq_right (by simp [huN]), ← huN]
    exact ((h6 M (x, l)).2).symm
  rcases pairLT_trichotomy M N with hlt | heq | hgt
  · rw [dite_eq_left ⟨hlt, huM, huN⟩]
  · exact absurd heq hMN
  · rw [dite_eq_right (by simp [pairLT_asymm hgt]), dite_eq_left ⟨hgt, huM, huN⟩, h2 M N (x, l)]

/-- The kernel `ker L` of the selected equations `F_U(x0) = 0` for
`U = {R0, P, Q}` with the pair `{P, Q}` avoiding `{R0, (x0,s), (x0,s+2)}`
(report §3). -/
def Lker (mu : C → C → F) (s x0 : Fin 5) (R0 : C) :
    Submodule F (BlockCoord x0 (s + 2) → F) where
  carrier := {v | ∀ P Q : C, PairLT P Q →
    P ∉ ({R0, (x0, s), (x0, s + 2)} : Finset C) →
    Q ∉ ({R0, (x0, s), (x0, s + 2)} : Finset C) →
    Bext v P Q * mu (x0, s) R0 - Bext v R0 Q * mu (x0, s) P +
      Bext v R0 P * mu (x0, s) Q = 0}
  add_mem' := by
    intro a b ha hb P Q hPQ hP hQ
    rw [Bext_add, Bext_add, Bext_add]
    linear_combination ha P Q hPQ hP hQ + hb P Q hPQ hP hQ
  smul_mem' := by
    intro r a ha P Q hPQ hP hQ
    rw [Bext_smul, Bext_smul, Bext_smul]
    linear_combination r * ha P Q hPQ hP hQ
  zero_mem' := by
    intro P Q hPQ hP hQ
    simp [Bext]

lemma finrank_Lker_le_48 {mu : C → C → F} {s x0 : Fin 5} {R0 : C}
    (hR0 : mu (x0, s) R0 ≠ 0) :
    Module.finrank F (Lker mu s x0 R0) ≤ 48 := by
  set A0 : Finset C := {R0, (x0, s), (x0, s + 2)} with hA0
  let coordOf : {p : C × C // PairLT p.1 p.2 ∧ p.1 ∉ A0 ∧ p.2 ∉ A0} →
      BlockCoord x0 (s + 2) :=
    fun p => ⟨(p.1.1, p.1.2), p.2.1,
      fun h => p.2.2.1 (by simp only [] at h; rw [← h]; simp [hA0]),
      fun h => p.2.2.2 (by simp only [] at h; rw [← h]; simp [hA0])⟩
  set Pset : Finset (BlockCoord x0 (s + 2)) := Finset.univ.image coordOf with hPset
  have hinj : Function.Injective coordOf := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun c : BlockCoord x0 (s + 2) => c.1.1) h
    · exact congrArg (fun c : BlockCoord x0 (s + 2) => c.1.2) h
  have hcardP : 228 ≤ Pset.card := by
    rw [hPset, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have h := card_pairs_avoiding_ge A0
    have hA : A0.card ≤ 3 := by
      rw [hA0]; exact card_insert_three_le _ _ _
    omega
  have hdet : ∀ v : Lker mu s x0 R0,
      (∀ c ∉ Pset, (Submodule.subtype (Lker mu s x0 R0)) v c = 0) →
      ∀ c ∈ Pset, (Submodule.subtype (Lker mu s x0 R0)) v c = 0 := by
    intro v hnon c hc
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hc
    rw [← hp]
    have hBext_zero : ∀ M N : C, M = R0 ∨ N = R0 → M ≠ N → Bext v.1 M N = 0 := by
      intro M N hMN hne
      by_cases huM : (x0, s + 2) = M
      · unfold Bext
        rw [dite_eq_right (by simp [huM]), dite_eq_right (by simp [huM])]
      by_cases huN : (x0, s + 2) = N
      · unfold Bext
        rw [dite_eq_right (by simp [huN]), dite_eq_right (by simp [huN])]
      rcases pairLT_trichotomy M N with hlt | heq | hgt
      · rw [Bext_of_lt v.1 ⟨hlt, huM, huN⟩]
        apply hnon
        intro hmem
        obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
        have h1 : (⟨(M, N), hlt, huM, huN⟩ : BlockCoord x0 (s + 2)).1.1 = q.1.1 := by
          rw [← hq]
        have h2 : (⟨(M, N), hlt, huM, huN⟩ : BlockCoord x0 (s + 2)).1.2 = q.1.2 := by
          rw [← hq]
        rcases hMN with rfl | rfl
        · exact q.2.2.1 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl h1.symm)
        · exact q.2.2.2 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl h2.symm)
      · exact absurd heq hne
      · unfold Bext
        rw [dite_eq_right (by simp [pairLT_asymm hgt]), dite_eq_left ⟨hgt, huM, huN⟩]
        have hcoord : v.1 ⟨(N, M), hgt, huN, huM⟩ = 0 := by
          apply hnon
          intro hmem
          obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
          have h1 : (⟨(N, M), hgt, huN, huM⟩ : BlockCoord x0 (s + 2)).1.1 = q.1.1 := by
            rw [← hq]
          have h2 : (⟨(N, M), hgt, huN, huM⟩ : BlockCoord x0 (s + 2)).1.2 = q.1.2 := by
            rw [← hq]
          rcases hMN with rfl | rfl
          · exact q.2.2.2 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl h2.symm)
          · exact q.2.2.1 (by simp only [hA0, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl h1.symm)
        rw [hcoord, neg_zero]
    have heq := v.2 p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2
    rw [hBext_zero R0 p.1.2 (Or.inl rfl) (fun h => p.2.2.2 (by simp [hA0, ← h])),
      hBext_zero R0 p.1.1 (Or.inl rfl) (fun h => p.2.2.1 (by simp [hA0, ← h]))]
      at heq
    have hBext_pivot : Bext v.1 p.1.1 p.1.2 = v.1 (coordOf p) := by
      rw [Bext_of_lt v.1 ⟨p.2.1,
        fun h => p.2.2.1 (by rw [← h]; simp [hA0]),
        fun h => p.2.2.2 (by rw [← h]; simp [hA0])⟩]
    rw [hBext_pivot] at heq
    simp only [Submodule.coe_subtype]
    rcases mul_eq_zero.mp (by linear_combination heq : v.1 (coordOf p) * mu (x0, s) R0 = 0)
      with h | h
    · exact h
    · exact absurd h hR0
  have hle := finrank_le_card_sub_of_determine
    (Submodule.subtype (Lker mu s x0 R0))
    (Submodule.subtype_injective _) Pset hdet
  rw [card_blockCoord] at hle
  omega

/-- Block decomposition of the `alpha^s` level. -/
def blockAlphaMap {mu nu : C → C → F} (s : Fin 5) :
    K2 mu nu →ₗ[F] (∀ x, BlockCoord x s → F) where
  toFun w x p := w.1.1 p.1.1 p.1.2 (x, s)
  map_add' w w' := by funext x p; simp
  map_smul' r w := by funext x p; simp

/-- The `beta` block at the deviating row lands in `ker L`. -/
def toLkerMap {mu nu : C → C → F} {s x0 : Fin 5} {R0 : C}
    (hdiag : ∀ x, x ≠ x0 → ¬Dev mu s x) (hR0ne : R0 ≠ (x0, s)) :
    K2 mu nu →ₗ[F] Lker mu s x0 R0 where
  toFun w := ⟨fun p => w.1.2 p.1.1 p.1.2 (x0, s + 2), by
    intro P Q hPQ hP hQ
    have hPne : P ≠ R0 ∧ P ≠ (x0, s) := by
      exact ⟨fun h => hP (by simp [h]), fun h => hP (by simp [h])⟩
    have hQne : Q ≠ R0 ∧ Q ≠ (x0, s) := by
      exact ⟨fun h => hQ (by simp [h]), fun h => hQ (by simp [h])⟩
    obtain ⟨z, hz, hzR, hzP, hzQ⟩ := exists_z_ne s x0 R0 P Q
    have hzdiag : ∀ T, T ≠ (z, s) → mu (z, s) T = 0 := by
      intro T hT
      by_contra hne
      exact hdiag z hz ⟨T, hT, hne⟩
    have hconst := (w.2.2.2.2.2.2.2 s R0 P Q (fun h => hPne.1 h.symm)
      (fun h => hQne.1 h.symm) (pairLT_ne hPQ)).1 x0 z
    rw [Ft_eq_zero_of_diagonal hzdiag hzR hzP hzQ] at hconst
    unfold Ft at hconst
    rw [ite_eq_right (fun h => hR0ne h.symm), ite_eq_right (fun h => hPne.2 h.symm),
      ite_eq_right (fun h => hQne.2 h.symm)] at hconst
    rw [Bext_blockB w.2, Bext_blockB w.2, Bext_blockB w.2]
    linear_combination hconst⟩
  map_add' w w' := by
    apply Subtype.ext
    funext p
    simp
  map_smul' r w := by
    apply Subtype.ext
    funext p
    simp

/-- The `alpha` block at the deviating row as a function of `ker L`. -/
def fromLkerMap (mu : C → C → F) (s x0 : Fin 5) (R0 : C) :
    Lker mu s x0 R0 →ₗ[F] (BlockCoord x0 s → F) where
  toFun v p := -(Bext v.1 p.1.2 (x0, s) * mu (x0, s) p.1.1 -
    Bext v.1 p.1.1 (x0, s) * mu (x0, s) p.1.2 +
    Bext v.1 p.1.1 p.1.2 * mu (x0, s) (x0, s))
  map_add' v v' := by
    funext p
    simp only [Pi.add_apply, Submodule.coe_add, Bext_add]
    ring
  map_smul' r v := by
    funext p
    simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, Bext_smul,
      RingHom.id_apply]
    ring

set_option maxRecDepth 16384 in
lemma finrank_le_1060_of_one_dev {mu nu : C → C → F} {s x0 : Fin 5}
    (hdev : Dev mu s x0) (hdiag : ∀ x, x ≠ x0 → ¬Dev mu s x) :
    Module.finrank F (K2 mu nu) ≤ 1060 := by
  obtain ⟨R0, hR0ne, hR0⟩ := hdev
  have hΨ : Function.Injective (blockAlphaMap (mu := mu) (nu := nu) s) := by
    intro w w' h
    apply projA_injective s
    funext c
    have hc := congrFun (congrFun h c.1.2.2)
      ⟨(c.1.1, c.1.2.1), c.2.1, c.2.2.1, c.2.2.2⟩
    simpa [blockAlphaMap, projA] using hc
  have hbound : ∀ x, Module.finrank F
      (LinearMap.range ((LinearMap.proj x).comp (blockAlphaMap (mu := mu) (nu := nu) s))) ≤
      (if x = x0 then 48 else 253) := by
    intro x
    by_cases hx : x = x0
    · rw [hx, ite_eq_left rfl]
      have hcomp : (LinearMap.proj x0).comp (blockAlphaMap (mu := mu) (nu := nu) s)
          = (fromLkerMap mu s x0 R0).comp (toLkerMap hdiag hR0ne) := by
        apply LinearMap.ext
        intro w
        funext p
        have hform := alpha_formula w.2 (s := s) (x0 := x0) hdiag
          p.1.1 p.1.2 x0
        show w.1.1 p.1.1 p.1.2 (x0, s) = _
        rw [hform]
        show _ = fromLkerMap mu s x0 R0 (toLkerMap hdiag hR0ne w) p
        unfold fromLkerMap toLkerMap
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Bext_blockB w.2]
      rw [hcomp]
      refine le_trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)) ?_
      have hnull := LinearMap.finrank_range_add_finrank_ker
        (fromLkerMap mu s x0 R0)
      have hL := finrank_Lker_le_48 (mu := mu) (s := s) (x0 := x0) (R0 := R0) hR0
      omega
    · rw [ite_eq_right hx]
      have hle := finrank_range_le_card_support
        ((LinearMap.proj x).comp (blockAlphaMap (mu := mu) (nu := nu) s))
        (fun p : BlockCoord x s => (x, s) ≠ p.1.1 ∧ (x, s) ≠ p.1.2 ∧
          (x, s + 2) ≠ p.1.1 ∧ (x, s + 2) ≠ p.1.2)
        (by
          intro w p hp
          simp only [not_and_or, not_not] at hp
          show w.1.1 p.1.1 p.1.2 (x, s) = 0
          apply alpha_eq_zero_of_support w.2 hx hdiag
          rcases hp with h | h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inl h.symm))
          · exact Or.inr (Or.inr (Or.inr h.symm)))
      refine le_trans hle (le_of_eq ?_)
      have hall : ∀ (x s : Fin 5),
          Fintype.card {i : BlockCoord x s // (x, s) ≠ i.1.1 ∧ (x, s) ≠ i.1.2 ∧
            (x, s + 2) ≠ i.1.1 ∧ (x, s + 2) ≠ i.1.2} = 253 := by decide
      exact hall x s
  have hle := finrank_le_sum_range (blockAlphaMap (mu := mu) (nu := nu) s) hΨ
    (fun x => if x = x0 then 48 else 253) hbound
  refine le_trans hle (le_of_eq ?_)
  have hall : ∀ x0 : Fin 5, (∑ x, if x = x0 then 48 else 253) = 1060 := by
    decide
  exact hall x0

/-! ## Case 3: every block diagonal (report §4) -/

set_option maxRecDepth 16384 in
lemma finrank_le_1050_of_diagonal {mu nu : C → C → F}
    (hmu0 : ∀ x, ¬Dev mu 0 x) (hmu1 : ∀ x, ¬Dev mu 1 x)
    (hnu3 : ∀ x, ¬Dev nu 3 x) :
    Module.finrank F (K2 mu nu) ≤ 1050 := by
  have hle := finrank_range_le_card_support (projA (mu := mu) (nu := nu) 1)
    (fun c : Coord 1 => (c.1.2.2, 0) ≠ c.1.1 ∧ (c.1.2.2, 0) ≠ c.1.2.1 ∧
      (c.1.2.2, 2) ≠ c.1.1 ∧ (c.1.2.2, 2) ≠ c.1.2.1 ∧
      (c.1.2.2, 3) ≠ c.1.1 ∧ (c.1.2.2, 3) ≠ c.1.2.1)
    (by
      intro w c hc
      simp only [not_and_or, not_not] at hc
      obtain ⟨hanti1, hanti2, hdiag1, hdiag2, hdiagA, hdiagB, hconst⟩ := w.2
      set P := c.1.1 with hP
      set Q := c.1.2.1 with hQ
      set x := c.1.2.2 with hx
      have hP1 : P ≠ (x, 1) := fun h => c.2.2.1 (by rw [← hP, ← hx]; exact h.symm)
      have hQ1 : Q ≠ (x, 1) := fun h => c.2.2.2 (by rw [← hQ, ← hx]; exact h.symm)
      show w.1.1 P Q (x, 1) = 0
      -- Step 1: `alpha^1` through `beta^3` (mu block `s = 1` diagonal).
      have hstep1 : w.1.1 P Q (x, 1)
          = -(w.1.2 P Q (x, 3) * mu (x, 1) (x, 1)) := by
        have hform := alpha_formula w.2 (s := 1) (x0 := x)
          (fun y _ => hmu1 y) P Q x
        have hmuP : mu (x, 1) P = 0 := by
          by_contra hne
          exact hmu1 x ⟨P, hP1, hne⟩
        have hmuQ : mu (x, 1) Q = 0 := by
          by_contra hne
          exact hmu1 x ⟨Q, hQ1, hne⟩
        rw [hform, hmuP, hmuQ]
        simp
      -- Step 2: `beta^3` through `alpha^0` (nu block `s = 3` diagonal),
      -- unless the pair already contains `(x, 3)`.
      have hB : w.1.2 P Q (x, 3) = 0 := by
        by_cases h3 : P = (x, 3) ∨ Q = (x, 3)
        · apply beta_eq_zero_of_diagonal_block w.2 hnu3
          rcases h3 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · push Not at h3
          have hstep2 : w.1.2 P Q (x, 3)
              = -(w.1.1 P Q (x, 0) * nu (x, 3) (x, 3)) := by
            have hform := beta_formula w.2 (s := 3) (x0 := x)
              (fun y _ => hnu3 y) P Q x
            have hnuP : nu (x, 3) P = 0 := by
              by_contra hne
              exact hnu3 x ⟨P, h3.1, hne⟩
            have hnuQ : nu (x, 3) Q = 0 := by
              by_contra hne
              exact hnu3 x ⟨Q, h3.2, hne⟩
            have e : (3 : Fin 5) + 2 = 0 := by decide
            rw [hform, hnuP, hnuQ, e]
            simp
          rw [hstep2]
          have hA0 : w.1.1 P Q (x, 0) = 0 := by
            apply alpha_eq_zero_of_diagonal_block w.2 hmu0
            rcases hc with h | h | h | h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr (Or.inl h.symm))
            · exact Or.inr (Or.inr (Or.inr h.symm))
            · exact absurd h.symm h3.1
            · exact absurd h.symm h3.2
          rw [hA0]
          simp
      rw [hstep1, hB]
      simp)
  have hfinrank : Module.finrank F (K2 mu nu)
      = Module.finrank F (LinearMap.range (projA (mu := mu) (nu := nu) 1)) :=
    (LinearMap.finrank_range_of_inj (projA_injective 1)).symm
  rw [hfinrank]
  refine le_trans hle (le_of_eq ?_)
  decide

/-! ## Main core bound -/

/-- **Core lemma.** For every field `F` and all parameters `mu, nu`, the
p=2 restricted Koszul-Z kernel has dimension at most `1060 ≤ 1103`. -/
theorem finrank_K2_le_1060 (mu nu : C → C → F) :
    Module.finrank F (K2 mu nu) ≤ 1060 := by
  by_cases h2 : (∃ s x0 x1, x0 ≠ x1 ∧ Dev mu s x0 ∧ Dev mu s x1) ∨
      (∃ s x0 x1, x0 ≠ x1 ∧ Dev nu s x0 ∧ Dev nu s x1)
  · rcases h2 with ⟨s, x0, x1, hx, ha, hb⟩ | ⟨s, x0, x1, hx, ha, hb⟩
    · have := finrank_le_972_of_two_dev (mu := mu) (nu := nu) hx ha hb
      omega
    · rw [finrank_K2_swap]
      have := finrank_le_972_of_two_dev (mu := nu) (nu := mu) hx ha hb
      omega
  by_cases h1 : (∃ s x0, Dev mu s x0 ∧ ∀ x, x ≠ x0 → ¬Dev mu s x) ∨
      (∃ s x0, Dev nu s x0 ∧ ∀ x, x ≠ x0 → ¬Dev nu s x)
  · rcases h1 with ⟨s, x0, ha, hb⟩ | ⟨s, x0, ha, hb⟩
    · exact finrank_le_1060_of_one_dev ha hb
    · rw [finrank_K2_swap]
      exact finrank_le_1060_of_one_dev (mu := nu) (nu := mu) ha hb
  · -- Every block is diagonal.
    have hall_mu : ∀ s x, ¬Dev mu s x := by
      intro s x hdev
      by_cases hex : ∃ y, y ≠ x ∧ Dev mu s y
      · obtain ⟨y, hy, hdy⟩ := hex
        exact h2 (Or.inl ⟨s, x, y, fun h => hy h.symm, hdev, hdy⟩)
      · push Not at hex
        exact h1 (Or.inl ⟨s, x, hdev, fun y hy => hex y hy⟩)
    have hall_nu : ∀ s x, ¬Dev nu s x := by
      intro s x hdev
      by_cases hex : ∃ y, y ≠ x ∧ Dev nu s y
      · obtain ⟨y, hy, hdy⟩ := hex
        exact h2 (Or.inr ⟨s, x, y, fun h => hy h.symm, hdev, hdy⟩)
      · push Not at hex
        exact h1 (Or.inr ⟨s, x, hdev, fun y hy => hex y hy⟩)
    have := finrank_le_1050_of_diagonal (fun x => hall_mu 0 x)
      (fun x => hall_mu 1 x) (fun x => hall_nu 3 x)
    omega

end Keccak197Core

#print axioms Keccak197Core.finrank_K2_le_1060

namespace Keccak197Bridge

open Keccak197Core

variable {F : Type*} [Field F]

/-- `X75`: `delta ∈ {0,1,2}` times slice `C`. -/
abbrev XIdx : Type := Fin 3 × C

/-- `Y95`: sector `s` times non-base allowed cell `(ay,by)`,
`by ≠ ay+1`; the basis vector `e_(ay,by) - e_(0,0)`. -/
abbrev YIdx : Type :=
  {y : Fin 5 × Fin 5 × Fin 5 // y.2.2 ≠ y.2.1 + 1 ∧ ¬(y.2.1 = 0 ∧ y.2.2 = 0)}

theorem card_XIdx : Fintype.card XIdx = 75 := by decide

theorem card_YIdx : Fintype.card YIdx = 95 := by decide

theorem card_C : Fintype.card C = 25 := by decide

/-- Cell entry of the residual family, before the `phi` contraction
`e_(ay,by) - e_(0,0)`.  `delta=1` cell entries are constant in the cell
and are killed by the contraction, hence `0` here; the arbitrary
`lambda` perturbation is added at the `T3` level. -/
def cell (mu nu : C → C → F) (delta : Fin 3) (Cq : C)
    (s ay byv : Fin 5) (Q : C) : F :=
  if delta = 0 then
    (if Cq = Q ∧ s = Q.2 ∧ ay = Q.1 + 1 then 1 else 0) +
      (if Cq = (byv - 2, s + 2) then nu (byv - 2, s) Q else 0)
  else if delta = 2 then
    (if Cq = Q ∧ s = Q.2 ∧ byv = Q.1 + 2 then 1 else 0) +
      (if Cq = (ay - 1, s + 2) then mu (ay - 1, s) Q else 0)
  else 0

/-- The residual tensor `T3(mu,nu,lambda) : X75 × Y95 × Z25 → F`. -/
def T3 (mu nu : C → C → F) (lam : C → YIdx → C → F)
    (x : XIdx) (y : YIdx) (Q : C) : F :=
  cell mu nu x.1 x.2 y.1.1 y.1.2.1 y.1.2.2 Q -
    cell mu nu x.1 x.2 y.1.1 0 0 Q +
    (if x.1 = 1 then lam x.2 y Q else 0)

/-- CP rank at most `r`, as an explicit decomposition. -/
def CPRankLE (mu nu : C → C → F) (lam : C → YIdx → C → F) (r : ℕ) : Prop :=
  ∃ a : Fin r → XIdx → F, ∃ b : Fin r → YIdx → F, ∃ c : Fin r → C → F,
    ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q

/-- Restricted p=2 row index: `(M, N, T, delta)`, `M < N`, `T ∉ {M, N}`,
`delta ∈ {0,2}` encoded by `Bool` (`false` = `delta 0`/`alpha`,
`true` = `delta 2`/`beta`).  There are `300 * 23 * 2 = 13800` rows. -/
abbrev Row2Idx : Type :=
  {r : C × C × C × Bool // PairLT r.1 r.2.1 ∧ r.2.2.1 ≠ r.1 ∧ r.2.2.1 ≠ r.2.1}

set_option maxRecDepth 16384 in
lemma card_pairLT : Fintype.card {p : C × C // PairLT p.1 p.2} = 300 := by
  decide

def row2Equiv : Row2Idx ≃
    Bool × (Σ p : {p : C × C // PairLT p.1 p.2},
      {T : C // T ≠ p.1.1 ∧ T ≠ p.1.2}) where
  toFun r := (r.1.2.2.2, ⟨⟨(r.1.1, r.1.2.1), r.2.1⟩, ⟨r.1.2.2.1, r.2.2⟩⟩)
  invFun q := ⟨(q.2.1.1.1, q.2.1.1.2, q.2.2.1, q.1),
    q.2.1.2, q.2.2.2.1, q.2.2.2.2⟩
  left_inv r := Subtype.ext rfl
  right_inv q := rfl

lemma card_row2Idx : Fintype.card Row2Idx = 13800 := by
  rw [Fintype.card_congr row2Equiv, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_sigma]
  have hcard : ∀ p : {p : C × C // PairLT p.1 p.2},
      Fintype.card {T : C // T ≠ p.1.1 ∧ T ≠ p.1.2} = 23 := by
    intro p
    have hall : ∀ a b : C, a ≠ b →
        Fintype.card {T : C // T ≠ a ∧ T ≠ b} = 23 := by
      intro a b hab
      have hcompl : Fintype.card {T : C // ¬(T ≠ a ∧ T ≠ b)}
          = Fintype.card ({a, b} : Finset C) := by
        apply Fintype.card_congr
        refine ⟨fun T => ⟨T.1, by
          by_contra hmem
          apply T.2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
          exact ⟨fun h => hmem.1 h, fun h => hmem.2 h⟩⟩,
          fun T => ⟨T.1, by
            intro h
            have hmem := T.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with heq | heq
            · exact h.1 heq
            · exact h.2 heq⟩, fun T => Subtype.ext rfl,
          fun T => Subtype.ext rfl⟩
      have h := Fintype.card_subtype_compl (fun T : C => T ≠ a ∧ T ≠ b)
      have hpair : ({a, b} : Finset C).card = 2 := Finset.card_pair hab
      have hC : Fintype.card C = 25 := by decide
      rw [Fintype.card_coe, hpair] at hcompl
      rw [hcompl] at h
      omega
    exact hall p.1.1 p.1.2 (pairLT_ne p.2)
  rw [Finset.sum_congr rfl (fun p _ => hcard p), Finset.sum_const,
    Finset.card_univ, card_pairLT]
  norm_num

/-- Extension of a restricted row vector to all pairs, antisymmetrically
and by zero when the third index lies in the pair. -/
def PairExt (w : Row2Idx → F) (delta : Bool) (M N T : C) : F :=
  if h : PairLT M N ∧ T ≠ M ∧ T ≠ N then w ⟨(M, N, T, delta), h⟩
  else if h : PairLT N M ∧ T ≠ M ∧ T ≠ N then
    -w ⟨(N, M, T, delta), h.1, h.2.2, h.2.1⟩
  else 0

/-- `alpha_{M,N,T}` of a restricted row vector. -/
def Aof (w : Row2Idx → F) (M N T : C) : F := PairExt w false M N T

/-- `beta_{M,N,T}` of a restricted row vector. -/
def Bof (w : Row2Idx → F) (M N T : C) : F := PairExt w true M N T

lemma PairExt_add (w w' : Row2Idx → F) (delta : Bool) (M N T : C) :
    PairExt (w + w') delta M N T = PairExt w delta M N T + PairExt w' delta M N T := by
  unfold PairExt
  split_ifs <;> simp only [Pi.add_apply, add_zero]; ring

lemma PairExt_smul (r : F) (w : Row2Idx → F) (delta : Bool) (M N T : C) :
    PairExt (r • w) delta M N T = r * PairExt w delta M N T := by
  unfold PairExt
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul, mul_zero]; ring

lemma PairExt_antisym (w : Row2Idx → F) (delta : Bool) (M N T : C) :
    PairExt w delta M N T = -PairExt w delta N M T := by
  by_cases h1 : PairLT M N ∧ T ≠ M ∧ T ≠ N
  · unfold PairExt
    rw [dite_eq_left h1, dite_eq_right (fun h => pairLT_asymm h1.1 h.1),
      dite_eq_left ⟨h1.1, h1.2.2, h1.2.1⟩]
    simp
  by_cases h2 : PairLT N M ∧ T ≠ M ∧ T ≠ N
  · unfold PairExt
    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left ⟨h2.1, h2.2.2, h2.2.1⟩]
  · unfold PairExt
    rw [dite_eq_right h1, dite_eq_right h2,
      dite_eq_right (fun h => h2 ⟨h.1, h.2.2, h.2.1⟩),
      dite_eq_right (fun h => h1 ⟨h.1, h.2.2, h.2.1⟩)]
    simp

lemma PairExt_diag (w : Row2Idx → F) (delta : Bool) (M T : C) :
    PairExt w delta M M T = 0 := by
  unfold PairExt
  rw [dite_eq_right (by simp [PairLT]), dite_eq_right (by simp [PairLT])]

lemma PairExt_diag_third (w : Row2Idx → F) (delta : Bool) (M N : C) :
    PairExt w delta M N M = 0 ∧ PairExt w delta M N N = 0 := by
  constructor <;> unfold PairExt <;>
    rw [dite_eq_right (by simp), dite_eq_right (by simp)]

/-- A restricted row vector as an ambient pair `(alpha, beta)`. -/
def toW2 (w : Row2Idx → F) : W2 F := (Aof w, Bof w)

lemma toW2_add (w w' : Row2Idx → F) : toW2 (w + w') = toW2 w + toW2 w' := by
  apply Prod.ext <;> funext M N T
  · simp [toW2, Aof, PairExt_add]
  · simp [toW2, Bof, PairExt_add]

lemma toW2_smul (r : F) (w : Row2Idx → F) : toW2 (r • w) = r • toW2 w := by
  apply Prod.ext <;> funext M N T
  · simp [toW2, Aof, PairExt_smul, smul_eq_mul]
  · simp [toW2, Bof, PairExt_smul, smul_eq_mul]

lemma toW2_injective : Function.Injective (toW2 (F := F)) := by
  intro w w' h
  funext ⟨⟨M, N, T, delta⟩, hlt, hTM, hTN⟩
  cases delta
  · have h1 := congrFun (congrArg Prod.fst h) M
    have h2 := congrFun h1 N
    have h3 := congrFun h2 T
    simpa [toW2, Aof, PairExt, hlt, hTM, hTN] using h3
  · have h1 := congrFun (congrArg Prod.snd h) M
    have h2 := congrFun h1 N
    have h3 := congrFun h2 T
    simpa [toW2, Bof, PairExt, hlt, hTM, hTN] using h3

/-- `A_t(M,N) = Σ_T alpha_{M,N,T} a_t(0,T) + beta_{M,N,T} a_t(2,T)`. -/
def Acoef2 {r : ℕ} (a : Fin r → XIdx → F) (w : Row2Idx → F)
    (t : Fin r) (M N : C) : F :=
  ∑ T, (Aof w M N T * a t (0, T) + Bof w M N T * a t (2, T))

lemma Acoef2_add {r : ℕ} (a : Fin r → XIdx → F) (w w' : Row2Idx → F)
    (t : Fin r) (M N : C) :
    Acoef2 a (w + w') t M N = Acoef2 a w t M N + Acoef2 a w' t M N := by
  unfold Acoef2 Aof Bof
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  rw [PairExt_add, PairExt_add]
  ring

lemma Acoef2_smul {r : ℕ} (a : Fin r → XIdx → F) (s : F) (w : Row2Idx → F)
    (t : Fin r) (M N : C) :
    Acoef2 a (s • w) t M N = s * Acoef2 a w t M N := by
  unfold Acoef2 Aof Bof
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [PairExt_smul, PairExt_smul]
  ring

lemma Acoef2_antisym {r : ℕ} (a : Fin r → XIdx → F) (w : Row2Idx → F)
    (t : Fin r) (M N : C) :
    Acoef2 a w t M N = -Acoef2 a w t N M := by
  unfold Acoef2 Aof Bof
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro T _
  rw [PairExt_antisym w false M N T, PairExt_antisym w true M N T]
  ring

/-- The bracket `A_t(Q,R) c_t(P) - A_t(P,R) c_t(Q) + A_t(P,Q) c_t(R)`. -/
def Br {r : ℕ} (a : Fin r → XIdx → F) (c : Fin r → C → F) (w : Row2Idx → F)
    (t : Fin r) (P Q R : C) : F :=
  Acoef2 a w t Q R * c t P - Acoef2 a w t P R * c t Q +
    Acoef2 a w t P Q * c t R

lemma Br_swap12 {r : ℕ} (a : Fin r → XIdx → F) (c : Fin r → C → F)
    (w : Row2Idx → F) (t : Fin r) (P Q R : C) :
    Br a c w t Q P R = -Br a c w t P Q R := by
  unfold Br
  rw [Acoef2_antisym a w t P R, Acoef2_antisym a w t Q R,
    Acoef2_antisym a w t Q P]
  ring

lemma Br_swap23 {r : ℕ} (a : Fin r → XIdx → F) (c : Fin r → C → F)
    (w : Row2Idx → F) (t : Fin r) (P Q R : C) :
    Br a c w t P R Q = -Br a c w t P Q R := by
  unfold Br
  rw [Acoef2_antisym a w t R Q, Acoef2_antisym a w t P Q,
    Acoef2_antisym a w t P R]
  ring

/-- The Theta map: 276 coordinates per term, pairs avoiding `p0 t`. -/
def theta2 {r : ℕ} (a : Fin r → XIdx → F) (c : Fin r → C → F)
    (p0 : Fin r → C) :
    (Row2Idx → F) →ₗ[F]
      ((Σ t : Fin r, {p : C × C // PairLT p.1 p.2 ∧ p.1 ≠ p0 t ∧ p.2 ≠ p0 t}) → F) where
  toFun w coord :=
    c coord.1 (p0 coord.1) * Acoef2 a w coord.1 coord.2.1.1 coord.2.1.2 -
      c coord.1 coord.2.1.1 * Acoef2 a w coord.1 (p0 coord.1) coord.2.1.2 +
      c coord.1 coord.2.1.2 * Acoef2 a w coord.1 (p0 coord.1) coord.2.1.1
  map_add' w w' := by
    funext ⟨t, ⟨p, hp⟩⟩
    show c t (p0 t) * Acoef2 a (w + w') t p.1 p.2 -
        c t p.1 * Acoef2 a (w + w') t (p0 t) p.2 +
        c t p.2 * Acoef2 a (w + w') t (p0 t) p.1 = _
    rw [Acoef2_add, Acoef2_add, Acoef2_add]
    simp only [Pi.add_apply]
    ring
  map_smul' s w := by
    funext ⟨t, ⟨p, hp⟩⟩
    show c t (p0 t) * Acoef2 a (s • w) t p.1 p.2 -
        c t p.1 * Acoef2 a (s • w) t (p0 t) p.2 +
        c t p.2 * Acoef2 a (s • w) t (p0 t) p.1 = _
    rw [Acoef2_smul, Acoef2_smul, Acoef2_smul]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `Theta(w) = 0` forces every term's bracket to vanish on distinct
triples. -/
lemma bracket_eq_zero_of_ker {r : ℕ} {a : Fin r → XIdx → F}
    {c : Fin r → C → F} {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    {w : Row2Idx → F} (hw : w ∈ LinearMap.ker (theta2 a c p0))
    (t : Fin r) {P Q R : C} (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    Br a c w t P Q R = 0 := by
  rcases hp0 t with hc0 | hcz
  · have hcoord : ∀ Q R : C, Q ≠ p0 t → R ≠ p0 t → Q ≠ R →
        Br a c w t (p0 t) Q R = 0 := by
      intro Q R hQ hR hQR
      rcases pairLT_trichotomy Q R with hlt | heq | hgt
      · have h := congrFun (LinearMap.mem_ker.mp hw)
          ⟨t, ⟨(Q, R), hlt, hQ, hR⟩⟩
        simp only [theta2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
        unfold Br
        linear_combination h
      · exact absurd heq hQR
      · have h := congrFun (LinearMap.mem_ker.mp hw)
          ⟨t, ⟨(R, Q), hgt, hR, hQ⟩⟩
        simp only [theta2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
        have hBr : Br a c w t (p0 t) R Q = 0 := by
          unfold Br
          linear_combination h
        rw [Br_swap23] at hBr
        exact neg_eq_zero.mp hBr
    by_cases hP : P = p0 t
    · subst hP
      exact hcoord Q R (fun h => hPQ h.symm) (fun h => hPR h.symm) hQR
    by_cases hQ : Q = p0 t
    · subst hQ
      have e := Br_swap12 a c w t P (p0 t) R
      have hc := hcoord P R (fun h => hPQ h) (fun h => hQR h.symm)
        (fun h => hPR h)
      linear_combination e - hc
    by_cases hR : R = p0 t
    · subst hR
      have e1 := Br_swap23 a c w t P Q (p0 t)
      have e2 := Br_swap12 a c w t P (p0 t) Q
      have hc := hcoord P Q (fun h => hPR h) (fun h => hQR h) hPQ
      linear_combination hc + e1 - e2
    · have h1 := hcoord Q R hQ hR hQR
      have h2 := hcoord P R hP hR hPR
      have h3 := hcoord P Q hP hQ hPQ
      have hmul : c t (p0 t) * Br a c w t P Q R = 0 := by
        unfold Br at h1 h2 h3 ⊢
        linear_combination c t P * h1 - c t Q * h2 + c t R * h3
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hc0
      · exact h
  · unfold Br
    rw [hcz P, hcz Q, hcz R]
    simp

/-- `H_{M,N}(R,phi)`: contraction of the restricted rows at the pair
`(M,N)` with the `R`-slice of `T3` at `phi`. -/
def H2 (mu nu : C → C → F) (lam : C → YIdx → C → F) (w : Row2Idx → F)
    (M N R : C) (y : YIdx) : F :=
  ∑ T, (Aof w M N T * T3 mu nu lam (0, T) y R +
    Bof w M N T * T3 mu nu lam (2, T) y R)

/-- `U2_x(M,N,R) = beta_{M,N,(x,s+2)} mu_(x,s),R + [R=(x,s)] alpha_{M,N,R}`. -/
def U2 (mu : C → C → F) (w : Row2Idx → F) (s : Fin 5) (M N R : C)
    (x : Fin 5) : F :=
  Bof w M N (x, s + 2) * mu (x, s) R + (if R = (x, s) then Aof w M N R else 0)

/-- `V2_x(M,N,R) = alpha_{M,N,(x,s+2)} nu_(x,s),R + [R=(x,s)] beta_{M,N,R}`. -/
def V2 (nu : C → C → F) (w : Row2Idx → F) (s : Fin 5) (M N R : C)
    (x : Fin 5) : F :=
  Aof w M N (x, s + 2) * nu (x, s) R + (if R = (x, s) then Bof w M N R else 0)

lemma fin5_add_one_sub_one (x : Fin 5) : x + 1 - 1 = x := by
  revert x; decide

lemma fin5_add_two_sub_two (x : Fin 5) : x + 2 - 2 = x := by
  revert x; decide

lemma sum_mul_ite_eq (f : C → F) (b : C) (v : F) :
    (∑ i, f i * (if i = b then v else 0)) = f b * v := by
  simp [mul_ite, Finset.sum_ite_eq']

lemma sum_spike (f : C → F) (Q : C) (cond : Prop) [Decidable cond] :
    (∑ i, f i * (if i = Q ∧ cond then (1 : F) else 0)) =
      if cond then f Q else 0 := by
  by_cases h : cond <;> simp [h, mul_ite, Finset.sum_ite_eq']

/-- The cell-level identity: contracting the restricted rows at the pair
`(M,N)` with one cell `(ay,by)` of sector `s` gives
`U2_{ay-1}(M,N,R) + V2_{by-2}(M,N,R)`. -/
lemma cellSum2 (mu nu : C → C → F) (w : Row2Idx → F) (M N R : C)
    (s ay byv : Fin 5) :
    (∑ T, (Aof w M N T * cell mu nu 0 T s ay byv R +
        Bof w M N T * cell mu nu 2 T s ay byv R)) =
      U2 mu w s M N R (ay - 1) + V2 nu w s M N R (byv - 2) := by
  have hsplit :
      (∑ T, (Aof w M N T * cell mu nu 0 T s ay byv R +
          Bof w M N T * cell mu nu 2 T s ay byv R)) =
        (∑ T, Aof w M N T *
            (if T = R ∧ (s = R.2 ∧ ay = R.1 + 1) then (1 : F) else 0)) +
        (∑ T, Aof w M N T *
            (if T = (byv - 2, s + 2) then nu (byv - 2, s) R else 0)) +
        (∑ T, Bof w M N T *
            (if T = R ∧ (s = R.2 ∧ byv = R.1 + 2) then (1 : F) else 0)) +
        (∑ T, Bof w M N T *
            (if T = (ay - 1, s + 2) then mu (ay - 1, s) R else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    unfold cell
    simp only [show ¬((0 : Fin 3) = 2) by decide,
      show ¬((2 : Fin 3) = 0) by decide, ite_true, ite_false]
    ring
  rw [hsplit, sum_spike, sum_mul_ite_eq, sum_spike, sum_mul_ite_eq]
  have hU : (R = (ay - 1, s)) ↔ (s = R.2 ∧ ay = R.1 + 1) := by
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine ⟨h2.symm, ?_⟩
      calc ay = ay - 1 + 1 := (by decide : ∀ ay : Fin 5, ay = ay - 1 + 1) ay
        _ = R.1 + 1 := congrArg (· + 1) h1.symm
    · rintro ⟨h2, h1⟩
      apply Prod.ext
      · show R.1 = ay - 1
        rw [h1, fin5_add_one_sub_one]
      · exact h2.symm
  have hV : (R = (byv - 2, s)) ↔ (s = R.2 ∧ byv = R.1 + 2) := by
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine ⟨h2.symm, ?_⟩
      calc byv = byv - 2 + 2 := (by decide : ∀ byv : Fin 5, byv = byv - 2 + 2) byv
        _ = R.1 + 2 := congrArg (· + 2) h1.symm
    · rintro ⟨h2, h1⟩
      apply Prod.ext
      · show R.1 = byv - 2
        rw [h1, fin5_add_two_sub_two]
      · exact h2.symm
  unfold U2 V2
  simp only [← hU, ← hV]
  ring

/-- `H2` in closed form: the `phi` contraction is the difference of the
cell values at `(ay,by)` and at the base cell `(0,0)`. -/
lemma H2_eq (mu nu : C → C → F) (lam : C → YIdx → C → F) (w : Row2Idx → F)
    (M N R : C) (y : YIdx) :
    H2 mu nu lam w M N R y =
      (U2 mu w y.1.1 M N R (y.1.2.1 - 1) +
        V2 nu w y.1.1 M N R (y.1.2.2 - 2)) -
      (U2 mu w y.1.1 M N R (0 - 1) +
        V2 nu w y.1.1 M N R (0 - 2)) := by
  have hH : H2 mu nu lam w M N R y =
      (∑ T, (Aof w M N T * cell mu nu 0 T y.1.1 y.1.2.1 y.1.2.2 R +
          Bof w M N T * cell mu nu 2 T y.1.1 y.1.2.1 y.1.2.2 R)) -
      (∑ T, (Aof w M N T * cell mu nu 0 T y.1.1 0 0 R +
          Bof w M N T * cell mu nu 2 T y.1.1 0 0 R)) := by
    unfold H2
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    unfold T3
    dsimp only
    simp only [show ¬((0 : Fin 3) = 1) by decide, show ¬((2 : Fin 3) = 1) by decide,
      ite_false, add_zero]
    ring
  rw [hH, cellSum2, cellSum2]

/-- Under a CP decomposition, `H2_{M,N}(R,phi) = Σ_t A_t(M,N) b_t(phi) c_t(R)`. -/
lemma H2_decomp {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q)
    (w : Row2Idx → F) (M N R : C) (y : YIdx) :
    H2 mu nu lam w M N R y = ∑ t, Acoef2 a w t M N * b t y * c t R := by
  unfold H2
  have h1 : ∀ T : C,
      Aof w M N T * T3 mu nu lam (0, T) y R +
          Bof w M N T * T3 mu nu lam (2, T) y R =
        ∑ t, (Aof w M N T * (a t (0, T) * b t y * c t R) +
          Bof w M N T * (a t (2, T) * b t y * c t R)) := by
    intro T
    rw [hT (0, T) y R, hT (2, T) y R, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun T _ => h1 T), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold Acoef2
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T _
  ring

/-- The spike function `Ft` as the alternating sum of `U2`. -/
lemma Ft_eq_U2_alt (mu : C → C → F) (w : Row2Idx → F) (s : Fin 5)
    (P Q R : C) (x : Fin 5) :
    Ft mu (toW2 w) s P Q R x =
      U2 mu w s Q R P x - U2 mu w s P R Q x + U2 mu w s P Q R x := by
  have hd1 : ∀ (d : Bool) (M N : C), PairExt w d M N M = 0 :=
    fun d M N => (PairExt_diag_third w d M N).1
  have hd2 : ∀ (d : Bool) (M N : C), PairExt w d M N N = 0 :=
    fun d M N => (PairExt_diag_third w d M N).2
  unfold Ft U2 toW2 Aof Bof
  by_cases hP : (x, s) = P <;> by_cases hQ : (x, s) = Q <;>
    by_cases hR : (x, s) = R <;>
    simp only [hP, hQ, hR, ↓reduceIte] <;>
    split_ifs <;> subst_vars <;> simp_all [PairExt_diag, hd1, hd2] <;> ring

/-- The spike function `Gt` as the alternating sum of `V2`. -/
lemma Gt_eq_V2_alt (nu : C → C → F) (w : Row2Idx → F) (s : Fin 5)
    (P Q R : C) (x : Fin 5) :
    Gt nu (toW2 w) s P Q R x =
      V2 nu w s Q R P x - V2 nu w s P R Q x + V2 nu w s P Q R x := by
  have hd1 : ∀ (d : Bool) (M N : C), PairExt w d M N M = 0 :=
    fun d M N => (PairExt_diag_third w d M N).1
  have hd2 : ∀ (d : Bool) (M N : C), PairExt w d M N N = 0 :=
    fun d M N => (PairExt_diag_third w d M N).2
  unfold Gt V2 toW2 Aof Bof
  by_cases hP : (x, s) = P <;> by_cases hQ : (x, s) = Q <;>
    by_cases hR : (x, s) = R <;>
    simp only [hP, hQ, hR, ↓reduceIte] <;>
    split_ifs <;> subst_vars <;> simp_all [PairExt_diag, hd1, hd2] <;> ring

/-- `ker Theta ⊆ K2 mu nu`: the Koszul equations plus the `H2` closed
form give constancy of the spike functions. -/
lemma isKer2_of_ker {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q)
    {w : Row2Idx → F} (hw : w ∈ LinearMap.ker (theta2 a c p0)) :
    IsKer2 mu nu (toW2 w) := by
  refine ⟨fun P Q T => ?_, fun P Q T => ?_, fun P T => ?_, fun P T => ?_,
    fun P Q => ⟨?_, ?_⟩, fun P Q => ⟨?_, ?_⟩, fun s P Q R hPQ hPR hQR => ?_⟩
  · exact PairExt_antisym w false P Q T
  · exact PairExt_antisym w true P Q T
  · exact PairExt_diag w false P T
  · exact PairExt_diag w true P T
  · exact (PairExt_diag_third w false P Q).1
  · exact (PairExt_diag_third w false P Q).2
  · exact (PairExt_diag_third w true P Q).1
  · exact (PairExt_diag_third w true P Q).2
  · -- Koszul equation in sector `s`, from the bracket vanishing.
    have hkos : ∀ y : YIdx,
        H2 mu nu lam w Q R P y - H2 mu nu lam w P R Q y +
          H2 mu nu lam w P Q R y = 0 := by
      intro y
      rw [H2_decomp hT, H2_decomp hT, H2_decomp hT,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro t _
      have hbr := bracket_eq_zero_of_ker hp0 hw t hPQ hPR hQR
      unfold Br at hbr
      linear_combination b t y * hbr
    have heq : ∀ ay byv : Fin 5, byv ≠ ay + 1 →
        (Ft mu (toW2 w) s P Q R (ay - 1) + Gt nu (toW2 w) s P Q R (byv - 2)) =
        (Ft mu (toW2 w) s P Q R (0 - 1) + Gt nu (toW2 w) s P Q R (0 - 2)) := by
      intro ay byv hby
      by_cases hbase : ay = 0 ∧ byv = 0
      · rw [hbase.1, hbase.2]
      · have hk := hkos ⟨(s, ay, byv), hby, hbase⟩
        rw [H2_eq, H2_eq, H2_eq] at hk
        dsimp only at hk
        rw [Ft_eq_U2_alt, Gt_eq_V2_alt, Ft_eq_U2_alt, Gt_eq_V2_alt]
        linear_combination hk
    have hfconst : ∀ x x' : Fin 5,
        Ft mu (toW2 w) s P Q R x = Ft mu (toW2 w) s P Q R x' := by
      intro x x'
      obtain ⟨x'', hx''x, hx''x'⟩ := exists_ne_ne_fin5 x x'
      have hcond : ∀ u : Fin 5, x'' ≠ u → x'' + 2 ≠ (u + 1) + 1 := by
        intro u hu
        have hall : ∀ (u x'' : Fin 5), x'' ≠ u → x'' + 2 ≠ (u + 1) + 1 := by
          decide
        exact hall u x'' hu
      have h1 := heq (x + 1) (x'' + 2) (hcond x hx''x)
      have h2 := heq (x' + 1) (x'' + 2) (hcond x' hx''x')
      rw [fin5_add_one_sub_one, fin5_add_two_sub_two] at h1
      rw [fin5_add_one_sub_one, fin5_add_two_sub_two] at h2
      linear_combination h1 - h2
    have hgconst : ∀ x x' : Fin 5,
        Gt nu (toW2 w) s P Q R x = Gt nu (toW2 w) s P Q R x' := by
      intro x x'
      obtain ⟨z, hzx, hzx'⟩ := exists_ne_ne_fin5 x x'
      have hcond : ∀ u : Fin 5, z ≠ u → u + 2 ≠ (z + 1) + 1 := by
        intro u hu
        have hall : ∀ (u z : Fin 5), z ≠ u → u + 2 ≠ (z + 1) + 1 := by
          decide
        exact hall u z hu
      have h1 := heq (z + 1) (x + 2) (hcond x hzx)
      have h2 := heq (z + 1) (x' + 2) (hcond x' hzx')
      rw [fin5_add_one_sub_one, fin5_add_two_sub_two] at h1
      rw [fin5_add_one_sub_one, fin5_add_two_sub_two] at h2
      linear_combination h1 - h2
    exact ⟨hfconst, hgconst⟩

/-- The inclusion `ker Theta → K2 mu nu`, injective via `toW2`. -/
def kerToK2 {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q) :
    (LinearMap.ker (theta2 a c p0)) →ₗ[F] K2 mu nu where
  toFun w := ⟨toW2 w.1, isKer2_of_ker hp0 hT w.2⟩
  map_add' w w' := by
    apply Subtype.ext
    show toW2 (w.1 + w'.1) = toW2 w.1 + toW2 w'.1
    exact toW2_add w.1 w'.1
  map_smul' s w := by
    apply Subtype.ext
    show toW2 (s • w.1) = s • toW2 w.1
    exact toW2_smul s w.1

lemma kerToK2_injective {r : ℕ} {mu nu : C → C → F} {lam : C → YIdx → C → F}
    {a : Fin r → XIdx → F} {b : Fin r → YIdx → F} {c : Fin r → C → F}
    {p0 : Fin r → C}
    (hp0 : ∀ t, c t (p0 t) ≠ 0 ∨ ∀ P, c t P = 0)
    (hT : ∀ x y Q, T3 mu nu lam x y Q = ∑ t, a t x * b t y * c t Q) :
    Function.Injective (kerToK2 hp0 hT) := by
  intro w w' h
  apply Subtype.ext
  apply toW2_injective
  have h2 := congrArg Subtype.val h
  exact h2

set_option maxRecDepth 16384 in
/-- **Bridge theorem.** For every field `F` and all parameters
`mu, nu, lambda`, the residual tensor `T3(mu,nu,lambda)` has CP rank
at least 47: any decomposition with `r` terms has `47 ≤ r`. -/
theorem cp_ge_47 (mu nu : C → C → F) (lam : C → YIdx → C → F)
    {r : ℕ} (h : CPRankLE mu nu lam r) : 47 ≤ r := by
  obtain ⟨a, b, c, hT⟩ := h
  have hchoice : ∀ t : Fin r, ∃ p : C, c t p ≠ 0 ∨ ∀ P, c t P = 0 := by
    intro t
    by_cases hex : ∃ p, c t p ≠ 0
    · obtain ⟨p, hp⟩ := hex
      exact ⟨p, Or.inl hp⟩
    · push Not at hex
      exact ⟨(0, 0), Or.inr hex⟩
  choose p0 hp0 using hchoice
  have hker : Module.finrank F (LinearMap.ker (theta2 a c p0)) ≤ 1060 :=
    le_trans
      (LinearMap.finrank_le_finrank_of_injective (f := kerToK2 hp0 hT)
        (kerToK2_injective hp0 hT))
      (finrank_K2_le_1060 mu nu)
  have hdom : Module.finrank F (Row2Idx → F) = 13800 := by
    rw [Module.finrank_fintype_fun_eq_card, card_row2Idx]
  have hcod : Module.finrank F
      ((Σ t : Fin r, {p : C × C // PairLT p.1 p.2 ∧ p.1 ≠ p0 t ∧ p.2 ≠ p0 t}) → F)
      = 276 * r := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    have hcard : ∀ t : Fin r,
        Fintype.card {p : C × C // PairLT p.1 p.2 ∧ p.1 ≠ p0 t ∧ p.2 ≠ p0 t}
          = 276 := by
      intro t
      have hall : ∀ q : C,
          Fintype.card {p : C × C // PairLT p.1 p.2 ∧ p.1 ≠ q ∧ p.2 ≠ q}
            = 276 := by
        intro q
        revert q
        decide
      exact hall (p0 t)
    simp [hcard, Finset.sum_const, Finset.card_univ, mul_comm]
  have hrange : Module.finrank F (LinearMap.range (theta2 a c p0)) ≤ 276 * r :=
    le_trans (Submodule.finrank_le (LinearMap.range (theta2 a c p0))) (le_of_eq hcod)
  have hnull := LinearMap.finrank_range_add_finrank_ker (theta2 a c p0)
  omega

end Keccak197Bridge

#print axioms Keccak197Bridge.cp_ge_47
