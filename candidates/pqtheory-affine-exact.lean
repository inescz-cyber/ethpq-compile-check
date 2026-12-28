import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Interleaved
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.EqualDegree
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.FoldingRound

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace B_fc3bb44d73180ae6e7e39ab5a0bce8868fc9ef0ec37b5fd12d93d75ab45ca0a2

/-!
# Exact Reed–Solomon affine and equal-degree combiner errors below the line condition, at every loss `s ≥ 1`

SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

Root `AffineExact.rs_affine_combiner_error_exact`.

ArkLib's `ReedSolomon/MutualCorrelatedAgreement/AffineCombiner` formalizes the affine combiner
`f + (α + βX) g` of [CWYZ26]: `affineMcaError domain d A s` is the worst-case fraction of challenges
`(α, β) ∈ F²` with a candidate of degree `≤ d` agreeing on `≥ A` of the `n` domain points that no witness
pair (`deg F₀ ≤ d`, `deg G₀ < d`) explains with at most `s` lost agreements;
`interleavedAffineMcaError domain t d A s` is the version with `t` rows and shared loss, which is the error
of the deployed leanVM WHIR affine fold at loss one (`ProofSystem/Whir/FoldingRound/Affine.lean`).
Upstream bounds it from above by Theorem 1.1 (`4/(ηq) + 2¹⁴n²/(ρ³η¹⁰q²)`) and from below only at loss
zero (Proposition 6.2). Writing `e = n − A`, this file proves, for `s ≥ 1` and `2n + d + 2 ≤ 3A`:

1. every row tuple has at most `max(q, C(2e + 1, 2))` exceptional challenges;
2–3. if also `s + d < n`, `A ≤ n` and `C(2e + 1, 2) ≤ q`, both errors are exactly `1/q` (any `t ≥ 1`);
4–5. if moreover `n + d + 1 + 2s ≤ 2A`, the equal-degree combiner `g + (α + βX)(f + θg)` of [CWYZ26, Theorem 5.1]
   has error exactly `(2q − 1)/q²`, with `t ≥ 1` rows (`interleavedEqualDegreeMcaError`, the WHIR
   equal-degree fold) and with one row (`equalDegreeMcaError`).

Proof of 1. If all exceptional challenges share `β`, there are at most `q`. Otherwise take two, `c₁, c₂`,
with `β₁ ≠ β₂`, and let `r₀` be the root of `L₂ − L₁`. For every exceptional `c` and row, the candidates
satisfy `(P_c − P₁)(L₂ − L₁) = (L_c − L₁)(P₂ − P₁)` as polynomials (degree `≤ d + 1`, equal on the
`≥ 3A − 2n ≥ d + 2` common agreements). If some row has `(P₂ − P₁)(r₀) ≠ 0`, evaluating at `r₀` gives
`L_c(r₀) = L₁(r₀)` for every `c`: at most `q` challenges. Otherwise `G = (P₂ − P₁)/(L₂ − L₁)` has degree
`< d`, every candidate is `P_c = F + L_c G` with `F = P₁ − L₁G`, and `(F, G)` is an admissible witness that
loses exactly the points of `T_c` outside `Z = {(f, g) = (F, G)}`; so each exceptional `c` has two such
private points, each pinning the value `L_c(xᵢ) = vᵢ`. Two values determine `L_c`, so `c ↦` (two private
points) is injective into the 2-subsets of `Zᶜ`, and `|Zᶜ| ≤ 2e + 1` since `Z` contains `T₁ ∩ T₂` up to `r₀`.
Lower bound: `f = 0`, `g = (xᵈ, 0, …, 0)`: every `(α, 0)` is exceptional with candidate `α Xᵈ`.
Proof of 4. Upstream `isInterleavedAffineExceptional_or_exists`: an equal-degree exceptional `(θ, α, β)` is
affine exceptional for `(g, f + θg)` or `θ` is bad (a pair with `deg G₀ = d` agreeing on `≥ A − s` points
fixes `θ`). Two such pairs share `≥ 2(A − s) − n ≥ d + 1` points, so there is at most one bad `θ`; it carries
`≤ q²` challenges and every other `θ` at most `q` by 1: `≤ q² + (q − 1)q`. Lower bound: `f = 0`, `g = xᵈ`,
every challenge with `θβ = 0` (candidate `(1 + θα) Xᵈ`, other rows zero), `2q² − q` of them.
-/

open Polynomial Finset ReedSolomon

namespace AffineExact

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F] [DecidableEq F]

theorem eq_of_agree' {D : ℕ} (domain : ι ↪ F) {P Q : F[X]} (hP : P.degree ≤ D)
    (hQ : Q.degree ≤ D) (J : Finset ι) (hJ : D + 1 ≤ #J)
    (h : ∀ i ∈ J, P.eval (domain i) = Q.eval (domain i)) : P = Q := by
  classical
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (J.map domain)
  · rw [Finset.card_map]
    calc (P - Q).degree ≤ max P.degree Q.degree := degree_sub_le _ _
      _ ≤ D := max_le hP hQ
      _ < #J := by exact_mod_cast (by omega : D < #J)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    exact h i hi

theorem card_inter_ge' [DecidableEq ι] (X Y : Finset ι) :
    #X + #Y ≤ #(X ∩ Y) + Fintype.card ι := by
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 := Finset.card_le_univ (X ∪ Y)
  omega

theorem degree_affineMultiplier_le (a b : F) : (affineMultiplier a b).degree ≤ 1 := by
  unfold affineMultiplier
  refine (degree_add_le _ _).trans (max_le (degree_C_le.trans zero_le_one) ?_)
  exact degree_C_mul_X_le b

theorem degree_mul_aff_le {p : F[X]} {d : ℕ} (hp : p.degree ≤ d) (a b : F) :
    (p * affineMultiplier a b).degree ≤ ((d + 1 : ℕ) : WithBot ℕ) := by
  calc (p * affineMultiplier a b).degree ≤ p.degree + (affineMultiplier a b).degree :=
        degree_mul_le _ _
    _ ≤ (d : WithBot ℕ) + 1 := add_le_add hp (degree_affineMultiplier_le a b)
    _ = ((d + 1 : ℕ) : WithBot ℕ) := by norm_cast

theorem eval_affineMultiplier' (a b x : F) : (affineMultiplier a b).eval x = a + b * x := by
  simp [affineMultiplier]

/-- A nonzero polynomial of degree at most `d` vanishes at no more than `d` domain points. -/
theorem card_roots_domain_le (domain : ι ↪ F) {p : F[X]} (hp : p ≠ 0) {d : ℕ}
    (hd : p.natDegree ≤ d) :
    #(univ.filter fun i : ι => p.eval (domain i) = 0) ≤ d := by
  classical
  set S := univ.filter fun i : ι => p.eval (domain i) = 0
  have hsub : S.map domain ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact (Finset.mem_filter.mp hi).2
  calc #S = #(S.map domain) := (Finset.card_map _).symm
    _ ≤ #p.roots.toFinset := Finset.card_le_card hsub
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ d := hd

open Classical in
/-- Lower bound: `q` exceptional challenges `(α, 0)` for the pair `f = 0`, `g = (x^d, 0, …)`. -/
theorem le_interleavedAffineMcaError_one_div [Fintype F] (domain : ι ↪ F) {t d A s : ℕ}
    (ht : 1 ≤ t) (hsd : s + d < Fintype.card ι) (hAn : A ≤ Fintype.card ι) :
    ENNReal.ofReal (1 / (Fintype.card F : ℝ)) ≤ interleavedAffineMcaError domain t d A s := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  let fT : Fin (t + 1) → ι → F := fun _ => 0
  let gT : Fin (t + 1) → ι → F := fun r => if r = 0 then fun i => (domain i) ^ d else 0
  let Pα : F → Fin (t + 1) → F[X] := fun α r => if r = 0 then C α * X ^ d else 0
  have hexc : ∀ α : F, IsInterleavedAffineExceptional domain fT gT d A s α 0 (Pα α) := by
    intro α
    have hset : interleavedAgreementSet domain fT gT α 0 (Pα α) = univ := by
      ext i
      simp only [mem_interleavedAgreementSet, Finset.mem_univ, iff_true]
      intro r
      by_cases hr : r = 0
      · simp [Pα, fT, gT, hr]
      · simp [Pα, fT, gT, hr]
    refine ⟨fun r => ?_, ?_, ?_⟩
    · by_cases hr : r = 0
      · simp only [Pα, hr, if_true]
        exact (degree_C_mul_X_pow_le d α)
      · simp [Pα, hr]
    · rw [hset, card_univ]; exact hAn
    · rintro F₀ G₀ - hG ⟨-, hloss⟩
      have hG0 := hG 0
      have hne : (X ^ d - G₀ 0 : F[X]) ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        rw [← h, degree_X_pow] at hG0
        exact lt_irrefl _ hG0
      have hnat : (X ^ d - G₀ 0 : F[X]).natDegree ≤ d := by
        refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact natDegree_le_of_degree_le hG0.le
      have hroots := card_roots_domain_le domain hne hnat
      have hsub : (univ.filter fun i : ι => ¬ (X ^ d - G₀ 0 : F[X]).eval (domain i) = 0) ⊆
          interleavedAgreementLoss domain fT gT α 0 (Pα α) F₀ G₀ := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_sub, eval_pow, eval_X,
          sub_eq_zero] at hi
        simp only [interleavedAgreementLoss, Finset.mem_filter, hset, Finset.mem_univ, true_and]
        exact ⟨0, Or.inr (by simpa [gT] using Ne.symm hi)⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
        (fun i => (X ^ d - G₀ 0 : F[X]).eval (domain i) = 0)
      rw [card_univ] at h2
      omega
  have hcount : Fintype.card F ≤
      #{c : F × F | ∃ P, IsInterleavedAffineExceptional domain fT gT d A s c.1 c.2 P} := by
    have hinj : Function.Injective fun α : F => ((α, 0) : F × F) := fun a b h => by
      simpa using congrArg Prod.fst h
    rw [← card_univ, ← Finset.card_image_of_injective univ hinj]
    refine Finset.card_le_card fun c hc => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Pα α, hexc α⟩
  refine le_trans ?_ (le_interleavedAffineMcaError domain d A s fT gT)
  apply ENNReal.ofReal_le_ofReal
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hq (by positivity)]
  have : (Fintype.card F : ℝ) ≤
      (#{c : F × F | ∃ P, IsInterleavedAffineExceptional domain fT gT d A s c.1 c.2 P} : ℝ) := by
    exact_mod_cast hcount
  nlinarith

theorem degree_mul_le_succ {p q : F[X]} {d : ℕ} (hp : p.degree ≤ d) (hq : q.degree ≤ 1) :
    (p * q).degree ≤ ((d + 1 : ℕ) : WithBot ℕ) := by
  calc (p * q).degree ≤ p.degree + q.degree := degree_mul_le _ _
    _ ≤ (d : WithBot ℕ) + 1 := add_le_add hp hq
    _ = ((d + 1 : ℕ) : WithBot ℕ) := by norm_cast

/-- Challenges pinned at two private points of `M` inject into the 2-subsets of `M`. -/
theorem card_le_choose_of_pinned (domain : ι ↪ F) (E : Finset (F × F)) (M : Finset ι)
    (v : ι → F) (pr : F × F → Finset ι) (hprM : ∀ c ∈ E, pr c ⊆ M)
    (hpr2 : ∀ c ∈ E, 2 ≤ #(pr c)) (hv : ∀ c ∈ E, ∀ i ∈ pr c, c.1 + c.2 * domain i = v i) :
    #E ≤ (#M).choose 2 := by
  classical
  have h2 : ∀ c ∈ E, ∃ S ⊆ pr c, #S = 2 := fun c hc => Finset.exists_subset_card_eq (hpr2 c hc)
  choose! S hSsub hScard using h2
  have hSM : ∀ c ∈ E, S c ∈ M.powersetCard 2 := fun c hc =>
    Finset.mem_powersetCard.mpr ⟨(hSsub c hc).trans (hprM c hc), hScard c hc⟩
  have hinj : Set.InjOn S E := by
    intro c hc c' hc' hSS
    obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp (hScard c hc)
    have hi : i ∈ S c := by rw [hSij]; simp
    have hj : j ∈ S c := by rw [hSij]; simp
    have hi' : i ∈ S c' := by rw [← hSS]; exact hi
    have hj' : j ∈ S c' := by rw [← hSS]; exact hj
    have e1 := hv c hc i (hSsub c hc hi)
    have e2 := hv c' hc' i (hSsub c' hc' hi')
    have e3 := hv c hc j (hSsub c hc hj)
    have e4 := hv c' hc' j (hSsub c' hc' hj')
    have hx : domain i - domain j ≠ 0 := sub_ne_zero.mpr (fun h => hij (domain.injective h))
    have hb : c.2 = c'.2 := by
      have : (c.2 - c'.2) * (domain i - domain j) = 0 := by linear_combination e1 - e2 - e3 + e4
      rcases mul_eq_zero.mp this with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hx
    have ha : c.1 = c'.1 := by rw [hb] at e1; linear_combination e1 - e2
    exact Prod.ext ha hb
  rw [← Finset.card_powersetCard]
  exact Finset.card_le_card_of_injOn S (fun c hc => hSM c hc) hinj

/-- Degrees in the divisible case: `G = (P₂ − P₁)/(L₂ − L₁)` has degree `< d` and
`P₁ − L₁ G` degree `≤ d`. -/
theorem degrees_of_div {d : ℕ} {P₁ P₂ L₁ D G : F[X]} (hP₁ : P₁.degree ≤ d)
    (hP21 : (P₂ - P₁).degree ≤ d) (hL₁ : L₁.degree ≤ 1) (hD : D ≠ 0) (hDnat : D.natDegree = 1)
    (hG : P₂ - P₁ = D * G) : G.degree < d ∧ (P₁ - L₁ * G).degree ≤ d := by
  have hGnat : G ≠ 0 → G.natDegree + 1 ≤ d := by
    intro hGr
    have h1 : (D * G).natDegree ≤ d := by rw [← hG]; exact natDegree_le_of_degree_le hP21
    rw [natDegree_mul hD hGr, hDnat] at h1
    omega
  refine ⟨?_, ?_⟩
  · by_cases hGr : G = 0
    · rw [hGr, degree_zero]; exact WithBot.bot_lt_coe d
    · have := hGnat hGr
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast (by omega : G.natDegree < d))
  · refine (degree_sub_le _ _).trans (max_le hP₁ ?_)
    by_cases hGr : G = 0
    · rw [hGr, mul_zero, degree_zero]; exact bot_le
    · have h1 := hGnat hGr
      have h2 : L₁.natDegree ≤ 1 := natDegree_le_of_degree_le hL₁
      refine degree_le_of_natDegree_le ((natDegree_mul_le).trans ?_)
      omega

/-- On a common agreement point off the root `r₀`, the divisible pair is the received pair. -/
theorem point_core {a₁ b₁ a₂ b₂ δ r₀ x fv gv : F} {P₁ P₂ G : F[X]}
    (e1 : P₁.eval x = fv + (a₁ + b₁ * x) * gv) (e2 : P₂.eval x = fv + (a₂ + b₂ * x) * gv)
    (hdiv : P₂.eval x - P₁.eval x = δ * (x - r₀) * G.eval x)
    (hδr : δ * r₀ = -(a₂ - a₁)) (hδ : δ = b₂ - b₁) (hδ0 : δ ≠ 0) (hx : x ≠ r₀) :
    G.eval x = gv ∧ P₁.eval x - (a₁ + b₁ * x) * G.eval x = fv := by
  have hfac : δ * (x - r₀) ≠ 0 := mul_ne_zero hδ0 (sub_ne_zero.mpr hx)
  have hgG : G.eval x = gv := by
    have : δ * (x - r₀) * (G.eval x - gv) = 0 := by
      rw [e1, e2] at hdiv
      subst hδ
      linear_combination -hdiv + gv * hδr
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hfac
    · exact sub_eq_zero.mp h
  refine ⟨hgG, ?_⟩
  rw [e1, hgG]; ring

open Classical in
/-- Case I of the dichotomy: the second candidate difference vanishes at the root `r₀` in every row. -/
theorem caseI_count [Fintype F] (domain : ι ↪ F) {t : ℕ} (f g : Fin t → ι → F) {d A s : ℕ}
    (hs : 1 ≤ s) (E : Finset (F × F)) (Pf : F × F → Fin t → F[X])
    (hPf : ∀ c ∈ E, IsInterleavedAffineExceptional domain f g d A s c.1 c.2 (Pf c))
    (c₁ c₂ : F × F) (h₁ : c₁ ∈ E) (h₂ : c₂ ∈ E) (δβ r₀ : F) (hδβ : δβ = c₂.2 - c₁.2)
    (hδ : δβ ≠ 0) (hmul : δβ * r₀ = -(c₂.1 - c₁.1))
    (hL21 : affineMultiplier c₂.1 c₂.2 - affineMultiplier c₁.1 c₁.2 = C δβ * (X - C r₀))
    (hid : ∀ c ∈ E, ∀ r, (Pf c r - Pf c₁ r) *
        (affineMultiplier c₂.1 c₂.2 - affineMultiplier c₁.1 c₁.2) =
      (affineMultiplier c.1 c.2 - affineMultiplier c₁.1 c₁.2) * (Pf c₂ r - Pf c₁ r))
    (hII : ∀ r, (Pf c₂ r - Pf c₁ r).eval r₀ = 0) :
    #E ≤ (2 * (Fintype.card ι - A) + 1).choose 2 := by
  classical
  set n := Fintype.card ι with hn
  let L : F × F → F[X] := fun c => affineMultiplier c.1 c.2
  have hLeval : ∀ c x, (L c).eval x = c.1 + c.2 * x := fun c x => eval_affineMultiplier' _ _ _
  let T : F × F → Finset ι := fun c => interleavedAgreementSet domain f g c.1 c.2 (Pf c)
  have hT : ∀ c, ∀ i ∈ T c, ∀ r,
      (Pf c r).eval (domain i) = f r i + (c.1 + c.2 * domain i) * g r i := by
    intro c i hi r
    exact (mem_interleavedAgreementSet domain f g c.1 c.2 (Pf c) i).mp hi r
  have hTcard : ∀ c ∈ E, A ≤ #(T c) := fun c hc => (hPf c hc).2.1
  have hdegL : ∀ c, (L c).degree ≤ 1 := fun c => degree_affineMultiplier_le _ _
  have hdegP : ∀ c ∈ E, ∀ r, (Pf c r).degree ≤ d := fun c hc r => (hPf c hc).1 r
  have hdegPsub : ∀ c ∈ E, ∀ c' ∈ E, ∀ r, (Pf c r - Pf c' r).degree ≤ d := fun c hc c' hc' r =>
    (degree_sub_le _ _).trans (max_le (hdegP c hc r) (hdegP c' hc' r))
  choose Q hQ using fun r => (dvd_iff_isRoot.mpr (hII r) : X - C r₀ ∣ Pf c₂ r - Pf c₁ r)
  let G : Fin t → F[X] := fun r => C δβ⁻¹ * Q r
  have hG21 : ∀ r, Pf c₂ r - Pf c₁ r = (L c₂ - L c₁) * G r := by
    intro r
    rw [hQ r, hL21]
    simp only [G]
    rw [show C δβ * (X - C r₀) * (C δβ⁻¹ * Q r) = (C (δβ * δβ⁻¹)) * ((X - C r₀) * Q r) by
      rw [C_mul]; ring, mul_inv_cancel₀ hδ, C_1, one_mul]
  have hLne : L c₂ - L c₁ ≠ 0 := by
    rw [hL21]; exact mul_ne_zero (C_ne_zero.mpr hδ) (X_sub_C_ne_zero r₀)
  have hnatL : (L c₂ - L c₁).natDegree = 1 := by
    rw [hL21, natDegree_C_mul hδ, natDegree_X_sub_C]
  let Fr : Fin t → F[X] := fun r => Pf c₁ r - L c₁ * G r
  have hdegs : ∀ r, (G r).degree < d ∧ (Fr r).degree ≤ d := fun r =>
    degrees_of_div (hdegP c₁ h₁ r) (hdegPsub c₂ h₂ c₁ h₁ r) (hdegL c₁) hLne hnatL (hG21 r)
  have hPc : ∀ c ∈ E, ∀ r, Pf c r = Fr r + L c * G r := by
    intro c hc r
    have h := hid c hc r
    rw [hG21 r] at h
    have h' : (Pf c r - Pf c₁ r) * (L c₂ - L c₁) = ((L c - L c₁) * G r) * (L c₂ - L c₁) := by
      rw [h]; ring
    have h'' := mul_right_cancel₀ hLne h'
    simp only [Fr]
    linear_combination h''
  let Z : Finset ι := univ.filter fun i =>
    ∀ r, (Fr r).eval (domain i) = f r i ∧ (G r).eval (domain i) = g r i
  let pr : F × F → Finset ι := fun c => (T c).filter fun i => i ∉ Z
  have hpriv : ∀ c ∈ E, s + 1 ≤ #(pr c) := by
    intro c hc
    by_contra hlt
    push_neg at hlt
    apply (hPf c hc).2.2 Fr G (fun r => (hdegs r).2) (fun r => (hdegs r).1)
    refine ⟨fun r => hPc c hc r, ?_⟩
    have : interleavedAgreementLoss domain f g c.1 c.2 (Pf c) Fr G = pr c := by
      ext i
      simp only [interleavedAgreementLoss, pr, Z, T, Finset.mem_filter, Finset.mem_univ,
        true_and, ne_eq, not_forall, not_and_or]
    rw [this]
    omega
  let v : ι → F := fun i =>
    if h : ∃ r, (G r).eval (domain i) ≠ g r i then
      ((Fr h.choose).eval (domain i) - f h.choose i) / (g h.choose i - (G h.choose).eval (domain i))
    else 0
  have hv : ∀ c ∈ E, ∀ i ∈ pr c, c.1 + c.2 * domain i = v i := by
    intro c hc i hi
    simp only [pr, Finset.mem_filter] at hi
    have heq : ∀ r, (Fr r).eval (domain i) + (c.1 + c.2 * domain i) * (G r).eval (domain i) =
        f r i + (c.1 + c.2 * domain i) * g r i := by
      intro r
      have := hT c i hi.1 r
      rw [hPc c hc r, eval_add, eval_mul, hLeval] at this
      exact this
    have hex : ∃ r, (G r).eval (domain i) ≠ g r i := by
      by_contra hno
      push_neg at hno
      apply hi.2
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r
      refine ⟨?_, hno r⟩
      have := heq r
      rw [hno r] at this
      linear_combination this
    simp only [v, dif_pos hex]
    have hne : g hex.choose i - (G hex.choose).eval (domain i) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm hex.choose_spec)
    rw [eq_div_iff hne]
    linear_combination -(heq hex.choose)
  let M : Finset ι := univ.filter fun i => i ∉ Z
  have hcardE : #E ≤ (#M).choose 2 :=
    card_le_choose_of_pinned domain E M v pr
      (fun c _ i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun c hc => by have := hpriv c hc; omega) hv
  let W : Finset ι := (T c₁ ∩ T c₂).filter fun i => domain i ≠ r₀
  have hWZ : W ⊆ Z := by
    intro i hi
    simp only [W, Finset.mem_filter, Finset.mem_inter] at hi
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
    intro r
    have hdiv := congrArg (Polynomial.eval (domain i)) (hG21 r)
    rw [eval_sub, eval_mul, hL21] at hdiv
    simp only [eval_mul, eval_C, eval_sub, eval_X] at hdiv
    have hcore := point_core (hT c₁ i hi.1.1 r) (hT c₂ i hi.1.2 r) hdiv hmul hδβ hδ hi.2
    refine ⟨?_, hcore.1⟩
    simp only [Fr, eval_sub, eval_mul, hLeval]
    exact hcore.2
  have hWcard : #(T c₁ ∩ T c₂) ≤ #W + 1 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := T c₁ ∩ T c₂)
      (fun i => domain i ≠ r₀)
    have hone : #((T c₁ ∩ T c₂).filter fun i => ¬ domain i ≠ r₀) ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, not_not] at ha hb
      exact domain.injective (ha.2.trans hb.2.symm)
    simp only [W] at *
    omega
  have hZM : #Z + #M = n := by
    simpa [M] using Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun i => i ∈ Z) |>.trans (by simp [Z, n])
  have k1 := card_inter_ge' (T c₁) (T c₂)
  have := hTcard c₁ h₁
  have := hTcard c₂ h₂
  have hWZc := Finset.card_le_card hWZ
  have hM : #M ≤ 2 * (n - A) + 1 := by omega
  exact hcardE.trans (Nat.choose_le_choose 2 hM)


open Classical in
/-- The dichotomy count: at most `q` exceptional challenges, or at most `C(2e + 1, 2)`. -/
theorem card_exc_le [Fintype F] (domain : ι ↪ F) {t : ℕ} (f g : Fin t → ι → F) {d A s : ℕ}
    (hs : 1 ≤ s) (h3 : 2 * Fintype.card ι + d + 2 ≤ 3 * A) :
    #(univ.filter fun c : F × F => ∃ P, IsInterleavedAffineExceptional domain f g d A s c.1 c.2 P)
        ≤ Fintype.card F ∨
    #(univ.filter fun c : F × F => ∃ P, IsInterleavedAffineExceptional domain f g d A s c.1 c.2 P)
        ≤ (2 * (Fintype.card ι - A) + 1).choose 2 := by
  classical
  set E := univ.filter fun c : F × F =>
    ∃ P, IsInterleavedAffineExceptional domain f g d A s c.1 c.2 P with hE
  have hc : ∀ c ∈ E, ∃ P, IsInterleavedAffineExceptional domain f g d A s c.1 c.2 P :=
    fun c hc => (Finset.mem_filter.mp hc).2
  choose! Pf hPf using hc
  set n := Fintype.card ι with hn
  let L : F × F → F[X] := fun c => affineMultiplier c.1 c.2
  have hLeval : ∀ c x, (L c).eval x = c.1 + c.2 * x := fun c x => eval_affineMultiplier' _ _ _
  let T : F × F → Finset ι := fun c => interleavedAgreementSet domain f g c.1 c.2 (Pf c)
  have hT : ∀ c, ∀ i ∈ T c, ∀ r,
      (Pf c r).eval (domain i) = f r i + (c.1 + c.2 * domain i) * g r i := by
    intro c i hi r
    exact (mem_interleavedAgreementSet domain f g c.1 c.2 (Pf c) i).mp hi r
  have hTcard : ∀ c ∈ E, A ≤ #(T c) := fun c hc => (hPf c hc).2.1
  by_cases hpair : ∃ c₁ ∈ E, ∃ c₂ ∈ E, c₁.2 ≠ c₂.2
  swap
  · left
    push_neg at hpair
    rcases E.eq_empty_or_nonempty with hE0 | ⟨c₀, hc₀⟩
    · rw [hE0]; simp
    · have hsub : E ⊆ univ.image fun a : F => ((a, c₀.2) : F × F) := by
        intro c hc
        exact Finset.mem_image.mpr ⟨c.1, Finset.mem_univ _, by rw [← hpair c hc c₀ hc₀]⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  obtain ⟨c₁, h₁, c₂, h₂, h12⟩ := hpair
  have hAn : A ≤ n := (hTcard c₁ h₁).trans (Finset.card_le_univ _)
  set δβ := c₂.2 - c₁.2 with hδβ
  have hδ : δβ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  set r₀ : F := -(c₂.1 - c₁.1) / δβ with hr₀
  have hmul : δβ * r₀ = -(c₂.1 - c₁.1) := by rw [hr₀]; field_simp
  have hL21 : L c₂ - L c₁ = C δβ * (X - C r₀) := by
    calc L c₂ - L c₁ = C (c₂.1 - c₁.1) + C δβ * X := by
          simp only [L, affineMultiplier, hδβ, C_sub]; ring
      _ = C δβ * (X - C r₀) := by rw [mul_sub, ← C_mul, hmul, C_neg]; ring
  have hdegL : ∀ c, (L c).degree ≤ 1 := fun c => degree_affineMultiplier_le _ _
  have hdegLsub : ∀ c c', (L c - L c').degree ≤ 1 := fun c c' =>
    (degree_sub_le _ _).trans (max_le (hdegL c) (hdegL c'))
  have hdegP : ∀ c ∈ E, ∀ r, (Pf c r).degree ≤ d := fun c hc r => (hPf c hc).1 r
  have hdegPsub : ∀ c ∈ E, ∀ c' ∈ E, ∀ r, (Pf c r - Pf c' r).degree ≤ d := fun c hc c' hc' r =>
    (degree_sub_le _ _).trans (max_le (hdegP c hc r) (hdegP c' hc' r))
  have hid : ∀ c ∈ E, ∀ r, (Pf c r - Pf c₁ r) * (L c₂ - L c₁) =
      (L c - L c₁) * (Pf c₂ r - Pf c₁ r) := by
    intro c hc r
    refine eq_of_agree' (D := d + 1) domain
      (degree_mul_le_succ (hdegPsub c hc c₁ h₁ r) (hdegLsub c₂ c₁))
      (by rw [mul_comm]; exact degree_mul_le_succ (hdegPsub c₂ h₂ c₁ h₁ r) (hdegLsub c c₁))
      (T c₁ ∩ T c₂ ∩ T c) ?_ ?_
    · have k1 := card_inter_ge' (T c₁) (T c₂)
      have k2 := card_inter_ge' (T c₁ ∩ T c₂) (T c)
      have := hTcard c₁ h₁
      have := hTcard c₂ h₂
      have := hTcard c hc
      omega
    · intro i hi
      simp only [Finset.mem_inter] at hi
      simp only [eval_mul, eval_sub, hLeval, hT c i hi.2 r, hT c₁ i hi.1.1 r, hT c₂ i hi.1.2 r]
      ring
  by_cases hII : ∃ r, (Pf c₂ r - Pf c₁ r).eval r₀ ≠ 0
  · left
    obtain ⟨r, hr⟩ := hII
    set v := c₁.1 + c₁.2 * r₀
    have hsub : E ⊆ univ.image fun b : F => ((v - b * r₀, b) : F × F) := by
      intro c hc
      have h := congrArg (Polynomial.eval r₀) (hid c hc r)
      have hz : (L c₂ - L c₁).eval r₀ = 0 := by rw [hL21]; simp
      rw [eval_mul, eval_mul, hz, mul_zero] at h
      have hz' : (L c - L c₁).eval r₀ = 0 := by
        rcases mul_eq_zero.mp h.symm with h' | h'
        · exact h'
        · exact absurd h' hr
      rw [eval_sub, hLeval, hLeval] at hz'
      refine Finset.mem_image.mpr ⟨c.2, Finset.mem_univ _, ?_⟩
      ext
      · simp only [v]; linear_combination -hz'
      · rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  right
  push_neg at hII
  exact caseI_count domain f g hs E Pf hPf c₁ c₂ h₁ h₂ δβ r₀ hδβ hδ hmul hL21 hid hII

theorem interleavedAffineMcaError_le_max [Fintype F] (domain : ι ↪ F) {t d A s : ℕ}
    (hs : 1 ≤ s) (h3 : 2 * Fintype.card ι + d + 2 ≤ 3 * A) :
    interleavedAffineMcaError domain t d A s ≤
      ENNReal.ofReal (((max (Fintype.card F) ((2 * (Fintype.card ι - A) + 1).choose 2) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ 2) := by
  classical
  unfold interleavedAffineMcaError
  refine iSup_le fun w => ENNReal.ofReal_le_ofReal ?_
  gcongr
  have h := card_exc_le domain w.1 w.2 hs h3
  have h' : #(univ.filter fun c : F × F =>
      ∃ P, IsInterleavedAffineExceptional domain w.1 w.2 d A s c.1 c.2 P) ≤
      max (Fintype.card F) ((2 * (Fintype.card ι - A) + 1).choose 2) := by
    rcases h with h | h
    · exact h.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  exact_mod_cast h'

theorem interleavedAffineMcaError_eq [Fintype F] (domain : ι ↪ F) {t d A s : ℕ} (ht : 1 ≤ t)
    (hs : 1 ≤ s) (hsd : s + d < Fintype.card ι) (hAn : A ≤ Fintype.card ι)
    (h3 : 2 * Fintype.card ι + d + 2 ≤ 3 * A)
    (hq : (2 * (Fintype.card ι - A) + 1).choose 2 ≤ Fintype.card F) :
    interleavedAffineMcaError domain t d A s = ENNReal.ofReal (1 / (Fintype.card F : ℝ)) := by
  refine le_antisymm ?_ (le_interleavedAffineMcaError_one_div domain ht hsd hAn)
  refine (interleavedAffineMcaError_le_max domain hs h3).trans (le_of_eq ?_)
  rw [max_eq_left hq]
  congr 1
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem two_sq_sub (m : ℕ) (hm : 1 ≤ m) : m ^ 2 + (m - 1) * m = 2 * m ^ 2 - m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring_nf; omega

open Classical in
/-- At most one bad interleaved equal-degree challenge when `2(A − s) − n ≥ d + 1`. -/
theorem card_bad_le_one [Fintype F] (domain : ι ↪ F) {t : ℕ} (f g : Fin t → ι → F) {d A s : ℕ}
    (h2 : Fintype.card ι + d + 1 + 2 * s ≤ 2 * A) :
    #(badInterleavedEqualDegreeChallenges domain f g d (A - s)) ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro θ hθ θ' hθ'
  rw [mem_badInterleavedEqualDegreeChallenges] at hθ hθ'
  obtain ⟨F₀, G₀, hF, hG, ⟨r₀, hr₀⟩, hc, hL⟩ := hθ
  obtain ⟨F₁, G₁, hF', hG', -, hc', hL'⟩ := hθ'
  set S := interleavedCommonAgreementSet domain f g F₀ G₀
  set S' := interleavedCommonAgreementSet domain f g F₁ G₁
  have hk := card_inter_ge' S S'
  have hJ : d + 1 ≤ #(S ∩ S') := by omega
  have hFF : ∀ r, F₀ r = F₁ r := fun r => eq_of_agree' domain (hF r) (hF' r) (S ∩ S') hJ
    fun i hi => by
      rw [Finset.mem_inter, mem_interleavedCommonAgreementSet,
        mem_interleavedCommonAgreementSet] at hi
      rw [(hi.1 r).1, (hi.2 r).1]
  have hGG : ∀ r, G₀ r = G₁ r := fun r => eq_of_agree' domain (hG r) (hG' r) (S ∩ S') hJ
    fun i hi => by
      rw [Finset.mem_inter, mem_interleavedCommonAgreementSet,
        mem_interleavedCommonAgreementSet] at hi
      rw [(hi.1 r).2, (hi.2 r).2]
  have hlead : (G₀ r₀).coeff d ≠ 0 := by
    rw [← natDegree_eq_of_degree_eq_some hr₀]
    exact leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hr₀
  have e := (hc r₀).trans (hc' r₀).symm
  rw [← hFF r₀, ← hGG r₀] at e
  exact mul_right_cancel₀ hlead (add_left_cancel e)

open Classical in
/-- Interleaved equal-degree count: at most `2q² − q` exceptional challenges. -/
theorem card_equalDegree_exc_le [Fintype F] (domain : ι ↪ F) {t : ℕ} (f g : Fin t → ι → F)
    {d A s : ℕ} (hs : 1 ≤ s) (h3 : 2 * Fintype.card ι + d + 2 ≤ 3 * A)
    (h2 : Fintype.card ι + d + 1 + 2 * s ≤ 2 * A)
    (hq : (2 * (Fintype.card ι - A) + 1).choose 2 ≤ Fintype.card F) :
    #(univ.filter fun c : F × F × F =>
        ∃ P, IsInterleavedEqualDegreeExceptional domain f g d A s c.1 c.2.1 c.2.2 P)
      ≤ 2 * Fintype.card F ^ 2 - Fintype.card F := by
  classical
  set q := Fintype.card F with hqdef
  set E := univ.filter fun c : F × F × F =>
    ∃ P, IsInterleavedEqualDegreeExceptional domain f g d A s c.1 c.2.1 c.2.2 P
  set B := badInterleavedEqualDegreeChallenges domain f g d (A - s)
  have hB := card_bad_le_one domain f g (s := s) h2
  have hsplit := Finset.card_filter_add_card_filter_not (s := E) (fun c => c.1 ∈ B)
  have hEB : #(E.filter fun c => c.1 ∈ B) ≤ #B * q ^ 2 := by
    calc #(E.filter fun c => c.1 ∈ B) ≤ #(B ×ˢ (univ : Finset (F × F))) := by
          apply Finset.card_le_card
          intro c hc
          exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hc).2, Finset.mem_univ _⟩
      _ = #B * q ^ 2 := by rw [Finset.card_product, card_univ, Fintype.card_prod]; ring
  have hEnB : #(E.filter fun c => c.1 ∉ B) ≤ (q - #B) * q := by
    have hmaps : ∀ c ∈ E.filter (fun c => c.1 ∉ B), c.1 ∈ univ \ B := fun c hc =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ θ ∈ univ \ B,
        #((E.filter fun c => c.1 ∉ B).filter fun c => c.1 = θ) ≤ q := by
      intro θ hθ
      have hθB : θ ∉ B := (Finset.mem_sdiff.mp hθ).2
      have hcnt := card_exc_le domain g (fun r i => f r i + θ * g r i) (d := d) (A := A)
        (s := s) hs h3
      have hcnt' : #(univ.filter fun c : F × F => ∃ P, IsInterleavedAffineExceptional domain g
          (fun r i => f r i + θ * g r i) d A s c.1 c.2 P) ≤ q := by
        rcases hcnt with h | h
        · exact h
        · exact h.trans hq
      refine le_trans ?_ hcnt'
      have hinj : Set.InjOn (fun c : F × F × F => ((c.2.1, c.2.2) : F × F))
          ((E.filter fun c => c.1 ∉ B).filter fun c => c.1 = θ) := by
        intro c hc c' hc' h
        simp only [Finset.mem_coe, Finset.mem_filter] at hc hc'
        have h1 : c.1 = c'.1 := hc.2.trans hc'.2.symm
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h1 (Prod.ext h.1 h.2)
      refine Finset.card_le_card_of_injOn _ (fun c hc => ?_) hinj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hc
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨⟨hcE, -⟩, hcθ⟩ := hc
      obtain ⟨P, hP⟩ := (Finset.mem_filter.mp hcE).2
      rcases hP.isInterleavedAffineExceptional_or_exists with h | h
      · rw [← hcθ]; exact ⟨P, h⟩
      · exfalso
        apply hθB
        rw [mem_badInterleavedEqualDegreeChallenges, ← hcθ]
        exact h
    calc ∑ θ ∈ univ \ B, #((E.filter fun c => c.1 ∉ B).filter fun c => c.1 = θ)
        ≤ ∑ _θ ∈ univ \ B, q := Finset.sum_le_sum hfib
      _ = (q - #B) * q := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          card_univ]
  have hq1 : 1 ≤ q := Fintype.card_pos
  have e := two_sq_sub q hq1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB with h0 | h1
  · rw [h0] at hEB hEnB
    have : q ≤ q ^ 2 := by nlinarith
    rw [Nat.sub_zero] at hEnB
    simp only [zero_mul] at hEB
    rw [sq] at this e ⊢
    omega
  · rw [h1] at hEB hEnB
    omega

open Classical in
/-- Interleaved equal-degree lower bound: `f = 0`, `g = (xᵈ, 0, …)`, every challenge with `θ β = 0`. -/
theorem le_equalDegreeMcaError_two [Fintype F] (domain : ι ↪ F) {t d A s : ℕ} (ht : 1 ≤ t)
    (hsd : s + d < Fintype.card ι) (hAn : A ≤ Fintype.card ι) :
    ENNReal.ofReal ((2 * (Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2) ≤
      interleavedEqualDegreeMcaError domain t d A s := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  set q := Fintype.card F with hqdef
  let fT : Fin (t + 1) → ι → F := fun _ => 0
  let gT : Fin (t + 1) → ι → F := fun r => if r = 0 then fun i => (domain i) ^ d else 0
  let Pc : F × F × F → Fin (t + 1) → F[X] := fun c r =>
    if r = 0 then C (1 + c.1 * c.2.1) * X ^ d else 0
  have hexc : ∀ c : F × F × F, (c.1 = 0 ∨ c.2.2 = 0) →
      IsInterleavedEqualDegreeExceptional domain fT gT d A s c.1 c.2.1 c.2.2 (Pc c) := by
    rintro ⟨θ, α, β⟩ hc
    have hθβ : θ * β = 0 := by
      rcases hc with h | h
      · simp only at h; rw [h, zero_mul]
      · simp only at h; rw [h, mul_zero]
    have hset : interleavedEqualDegreeAgreementSet domain fT gT θ α β (Pc (θ, α, β)) = univ := by
      ext i
      simp only [mem_interleavedEqualDegreeAgreementSet, Finset.mem_univ, iff_true]
      intro r
      by_cases hr : r = 0
      · simp only [Pc, fT, gT, hr, if_true, equalDegreeWord, eval_mul, eval_C, eval_pow, eval_X,
          Pi.zero_apply, zero_add]
        linear_combination (-(domain i) ^ (d + 1)) * hθβ
      · simp [Pc, fT, gT, hr, equalDegreeWord]
    refine ⟨fun r => ?_, by rw [hset, card_univ]; exact hAn, ?_⟩
    · by_cases hr : r = 0
      · simp only [Pc, hr, if_true]; exact degree_C_mul_X_pow_le d _
      · simp [Pc, hr]
    intro F₀ G₀ _ hG _
    have hG0 := hG 0
    have hne : (X ^ d - G₀ 0 : F[X]) ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h, degree_X_pow] at hG0
      exact lt_irrefl _ hG0
    have hnat : (X ^ d - G₀ 0 : F[X]).natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_le_of_degree_le hG0.le))
    have hroots := card_roots_domain_le domain hne hnat
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun i => (X ^ d - G₀ 0 : F[X]).eval (domain i) = 0)
    rw [card_univ] at h2
    refine lt_of_lt_of_le
      (b := #(univ.filter fun i : ι => ¬ (X ^ d - G₀ 0 : F[X]).eval (domain i) = 0)) (by omega)
      (Finset.card_le_card ?_)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_sub, eval_pow, eval_X,
      sub_eq_zero] at hi
    rw [mem_interleavedEqualDegreeAgreementLoss, hset]
    exact ⟨Finset.mem_univ _, 0, Or.inr (by simpa [gT] using Ne.symm hi)⟩
  have hcount : 2 * q ^ 2 - q ≤ #{c : F × F × F |
      ∃ P, IsInterleavedEqualDegreeExceptional domain fT gT d A s c.1 c.2.1 c.2.2 P} := by
    let S0 : Finset (F × F × F) := (univ : Finset (F × F)).image fun p => ((0 : F), p.1, p.2)
    let S1 : Finset (F × F × F) := ((univ.erase (0 : F)) ×ˢ (univ : Finset F)).image
      fun p => (p.1, p.2, (0 : F))
    have hS0 : #S0 = q ^ 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), card_univ,
        Fintype.card_prod]; ring
    have hS1 : #S1 = (q - 1) * q := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1),
        Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), card_univ]
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro c h0 h1
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨p', hp', hpp⟩ := Finset.mem_image.mp h1
      have := congrArg Prod.fst hpp
      simp only at this
      exact (Finset.mem_erase.mp (Finset.mem_product.mp hp').1).1 this
    have hsub : S0 ∪ S1 ⊆ univ.filter fun c : F × F × F =>
        ∃ P, IsInterleavedEqualDegreeExceptional domain fT gT d A s c.1 c.2.1 c.2.2 P := by
      intro c hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hexc c ?_⟩
      rcases Finset.mem_union.mp hc with h | h
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h; left; rfl
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h; right; rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hS0, hS1] at hc
    have e := two_sq_sub q Fintype.card_pos
    omega
  refine le_trans ?_ (le_interleavedEqualDegreeMcaError domain d A s fT gT)
  apply ENNReal.ofReal_le_ofReal
  have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have hc : ((2 * q ^ 2 - q : ℕ) : ℝ) ≤ (#{c : F × F × F |
      ∃ P, IsInterleavedEqualDegreeExceptional domain fT gT d A s c.1 c.2.1 c.2.2 P} : ℝ) := by
    exact_mod_cast hcount
  have hcast : ((2 * q ^ 2 - q : ℕ) : ℝ) = 2 * (q : ℝ) ^ 2 - q := by
    have hq1 : 1 ≤ q := Fintype.card_pos
    have : q ≤ 2 * q ^ 2 := by nlinarith
    push_cast [this]; ring
  rw [hcast] at hc
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem equalDegreeMcaError_eq [Fintype F] (domain : ι ↪ F) {t d A s : ℕ} (ht : 1 ≤ t)
    (hs : 1 ≤ s) (hsd : s + d < Fintype.card ι) (hAn : A ≤ Fintype.card ι)
    (h3 : 2 * Fintype.card ι + d + 2 ≤ 3 * A) (h2 : Fintype.card ι + d + 1 + 2 * s ≤ 2 * A)
    (hq : (2 * (Fintype.card ι - A) + 1).choose 2 ≤ Fintype.card F) :
    interleavedEqualDegreeMcaError domain t d A s =
      ENNReal.ofReal ((2 * (Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2) := by
  classical
  refine le_antisymm ?_ (le_equalDegreeMcaError_two domain ht hsd hAn)
  unfold interleavedEqualDegreeMcaError
  refine iSup_le fun w => ENNReal.ofReal_le_ofReal ?_
  have h := card_equalDegree_exc_le domain w.1 w.2 hs h3 h2 hq
  set q := Fintype.card F
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have hc : (#{c : F × F × F |
      ∃ P, IsInterleavedEqualDegreeExceptional domain w.1 w.2 d A s c.1 c.2.1 c.2.2 P} : ℝ) ≤
      ((2 * q ^ 2 - q : ℕ) : ℝ) := by exact_mod_cast h
  have hcast : ((2 * q ^ 2 - q : ℕ) : ℝ) = 2 * (q : ℝ) ^ 2 - q := by
    have hq1 : 1 ≤ q := Fintype.card_pos
    have : q ≤ 2 * q ^ 2 := by nlinarith
    push_cast [this]; ring
  rw [hcast] at hc
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Exact affine-combiner error below the line condition.**

For the Reed–Solomon affine combiner `f + (α + βX) g` of [CWYZ26] with agreement loss `s`
(`ReedSolomon.affineMcaError`) and its interleaved form with `t ≥ 1` rows and shared loss
(`ReedSolomon.interleavedAffineMcaError`, the error of the deployed leanVM WHIR affine fold at loss
one), on a domain of `n` points, output degree `d`, agreement threshold `A = n − e`, and field size `q`:

1. whenever `s ≥ 1` and `2n + d + 2 ≤ 3A` (`3e + d + 2 ≤ n`), every row tuple has at most
   `max(q, C(2e + 1, 2))` exceptional challenges, so the error is at most `max(q, C(2e+1, 2))/q²`;
2. if moreover `s + d < n`, `A ≤ n` and `C(2e + 1, 2) ≤ q`, the interleaved error is exactly `1/q`
   for every `t ≥ 1`;
3. under the same hypotheses the one-row error `affineMcaError` is exactly `1/q`;
4. if moreover `n + d + 1 + 2s ≤ 2A`, the equal-degree combiner `g + (α + βX)(f + θg)` of [CWYZ26,
   Theorem 5.1] with `t ≥ 1` rows (`ReedSolomon.interleavedEqualDegreeMcaError`, the WHIR equal-degree fold)
   has error exactly `(2q − 1)/q²`;
5. under the same hypotheses the one-row error `equalDegreeMcaError` is exactly `(2q − 1)/q²`. -/
theorem rs_affine_combiner_error_exact {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] (domain : ι ↪ F) :
    (∀ t d A s : ℕ, 1 ≤ s → 2 * Fintype.card ι + d + 2 ≤ 3 * A →
      ReedSolomon.interleavedAffineMcaError domain t d A s ≤
        ENNReal.ofReal
          (((max (Fintype.card F) ((2 * (Fintype.card ι - A) + 1).choose 2) : ℕ) : ℝ) /
            (Fintype.card F : ℝ) ^ 2)) ∧
    (∀ t d A s : ℕ, 1 ≤ t → 1 ≤ s → s + d < Fintype.card ι → A ≤ Fintype.card ι →
      2 * Fintype.card ι + d + 2 ≤ 3 * A →
      (2 * (Fintype.card ι - A) + 1).choose 2 ≤ Fintype.card F →
      ReedSolomon.interleavedAffineMcaError domain t d A s =
        ENNReal.ofReal (1 / (Fintype.card F : ℝ))) ∧
    (∀ d A s : ℕ, 1 ≤ s → s + d < Fintype.card ι → A ≤ Fintype.card ι →
      2 * Fintype.card ι + d + 2 ≤ 3 * A →
      (2 * (Fintype.card ι - A) + 1).choose 2 ≤ Fintype.card F →
      ReedSolomon.affineMcaError domain d A s = ENNReal.ofReal (1 / (Fintype.card F : ℝ))) ∧
    (∀ t d A s : ℕ, 1 ≤ t → 1 ≤ s → s + d < Fintype.card ι → A ≤ Fintype.card ι →
      2 * Fintype.card ι + d + 2 ≤ 3 * A → Fintype.card ι + d + 1 + 2 * s ≤ 2 * A →
      (2 * (Fintype.card ι - A) + 1).choose 2 ≤ Fintype.card F →
      ReedSolomon.interleavedEqualDegreeMcaError domain t d A s =
        ENNReal.ofReal ((2 * (Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2)) ∧
    (∀ d A s : ℕ, 1 ≤ s → s + d < Fintype.card ι → A ≤ Fintype.card ι →
      2 * Fintype.card ι + d + 2 ≤ 3 * A → Fintype.card ι + d + 1 + 2 * s ≤ 2 * A →
      (2 * (Fintype.card ι - A) + 1).choose 2 ≤ Fintype.card F →
      ReedSolomon.equalDegreeMcaError domain d A s =
        ENNReal.ofReal ((2 * (Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2)) :=
  ⟨fun _ _ _ _ hs h3 => interleavedAffineMcaError_le_max domain hs h3,
    fun _ _ _ _ ht hs hsd hAn h3 hq => interleavedAffineMcaError_eq domain ht hs hsd hAn h3 hq,
    fun _ _ _ hs hsd hAn h3 hq => by
      rw [← interleavedAffineMcaError_one]
      exact interleavedAffineMcaError_eq domain le_rfl hs hsd hAn h3 hq,
    fun _ _ _ _ ht hs hsd hAn h3 h2 hq => equalDegreeMcaError_eq domain ht hs hsd hAn h3 h2 hq,
    fun _ _ _ hs hsd hAn h3 h2 hq => by
      rw [← interleavedEqualDegreeMcaError_one]
      exact equalDegreeMcaError_eq domain le_rfl hs hsd hAn h3 h2 hq⟩

end AffineExact

end B_fc3bb44d73180ae6e7e39ab5a0bce8868fc9ef0ec37b5fd12d93d75ab45ca0a2


set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# Affine MCA error exact at loss 1: `max(q, C(e + 2, 2)) / q^2`

SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

Root `Contribution.result`. Writing `n = Fintype.card ι`, `q = Fintype.card F`
and `e = n - A`, under `A ≤ n` and the line condition `2n + d + 2 ≤ 3A`:

1. for every number `t` of rows, `interleavedAffineMcaError domain t d A 1`
   is at most `max(q, C(e + 2, 2)) / q^2`;
2. if moreover `1 + d < n`, `affineMcaError domain d A 1` equals
   `max(q, C(e + 2, 2)) / q^2` exactly.

No hypothesis `C(2e + 1, 2) ≤ q` is needed; when `C(e + 2, 2) ≤ q` this
recovers the value `1/q` of credited pq-theory #3284
(`rs-affine-combiner-error-exact-line-condition`), whose limitation states
that for `q < C(2e + 1, 2)` only the bound `max(q, C(2e + 1, 2))/q^2` is
proved and the choose term's sharpness is not treated. This record sharpens
the choose term to `C(e + 2, 2)` and proves it exact at loss one.

Dependency: #3284 is declared as a bundle dependency and its internal
lemmas are used through the injected prefix
`B_fc3bb44d73180ae6e7e39ab5a0bce8868fc9ef0ec37b5fd12d93d75ab45ca0a2.AffineExact`
(the pattern of credited #4213): `eq_of_agree'`, `card_inter_ge'`,
`degree_affineMultiplier_le`, `eval_affineMultiplier'`,
`degree_mul_le_succ`, `degrees_of_div`, `card_roots_domain_le` and the
`q`-term lower bound `le_interleavedAffineMcaError_one_div`. The dichotomy
and Case I of #3284 are copy-modified here (attributed): in Case I the
central witness `(F, G)` loses the private points `pr c = T c \ Z`, and
besides `|pr c| ≥ 2` one also has `|pr c| ≥ |T c| - |Z| ≥ r - e` for
`r = |Zᶜ|`. Pair-counting all 2-subsets of `pr c`
(`mul_choose_two_le_of_pinned`, generalising #3284's
`card_le_choose_of_pinned`) gives `#E * C(t, 2) ≤ C(r, 2)` for
`t = max(2, r - e)`, hence `#E ≤ C(e + 2, 2)` by
`choose_add_le_mul_choose`; the old bound `r ≤ 2e + 1` is not needed.

Lower bound for the choose term (`choose_le_affineMcaError`, new): for
`S` a set of `e + 2` domain points, `f = -x^2` and `g = 1` on `S`, zero
elsewhere, the candidate `P = 0` is exceptional exactly for the
`C(e + 2, 2)` lines through two points `(x, x^2)`, `x ∈ S`: agreement is
`n - e = A`, and any witness `G₀` of degree `< d` vanishing off `S` up to
the single allowed loss is zero by the root bound, so the two points of
`S` on the line are both lost. Together with #3284's `q` construction
(`f = 0`, `g = x^d`, challenges `(α, 0)`, needing `1 + d < n`) this gives
the exact value. The upper bound is proved for every loss `s ≥ 1` (the
private-point count only improves); exactness is at `s = 1`, since the
parabola candidates have loss exactly two.
-/

open Polynomial Finset ReedSolomon
open B_fc3bb44d73180ae6e7e39ab5a0bce8868fc9ef0ec37b5fd12d93d75ab45ca0a2.AffineExact

namespace Contribution

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F] [DecidableEq F]

/-- Pair-counting: challenges pinned at all points of `pr c`, with
`|pr c| ≥ tt` and `pr c ⊆ M`, satisfy `#E * C(tt, 2) ≤ C(#M, 2)`, since
every 2-subset of `M` lies in `pr c` for at most one `c` (two pinned
values determine the line). Generalises `card_le_choose_of_pinned` of
#3284, which used a single chosen 2-subset per challenge. -/
theorem mul_choose_two_le_of_pinned (domain : ι ↪ F) (E : Finset (F × F)) (M : Finset ι)
    (v : ι → F) (pr : F × F → Finset ι) (tt : ℕ) (hprM : ∀ c ∈ E, pr c ⊆ M)
    (hprt : ∀ c ∈ E, tt ≤ #(pr c))
    (hv : ∀ c ∈ E, ∀ i ∈ pr c, c.1 + c.2 * domain i = v i) :
    #E * tt.choose 2 ≤ (#M).choose 2 := by
  classical
  have hsum : #E * tt.choose 2 ≤ ∑ c ∈ E, (#(pr c)).choose 2 := by
    calc #E * tt.choose 2 = ∑ _c ∈ E, tt.choose 2 := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ E, (#(pr c)).choose 2 :=
          Finset.sum_le_sum fun c hc => Nat.choose_le_choose 2 (hprt c hc)
  have hsigma : #(E.sigma fun c => (pr c).powersetCard 2) =
      ∑ c ∈ E, (#(pr c)).choose 2 := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun c _ => by rw [Finset.card_powersetCard]
  have hinj : Set.InjOn (fun x : Sigma fun _ : F × F => Finset ι => x.2)
      (E.sigma fun c => (pr c).powersetCard 2) := by
    intro x hx y hy hxy
    obtain ⟨c, S⟩ := x
    obtain ⟨c', S'⟩ := y
    rw [Finset.mem_coe, Finset.mem_sigma] at hx hy
    simp only [Finset.mem_powersetCard] at hx hy
    simp only [] at hxy
    obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp hx.2.2
    have hi : i ∈ S := by rw [hSij]; simp
    have hj : j ∈ S := by rw [hSij]; simp
    have hi' : i ∈ S' := hxy ▸ hi
    have hj' : j ∈ S' := hxy ▸ hj
    have e1 := hv c hx.1 i (hx.2.1 hi)
    have e2 := hv c' hy.1 i (hy.2.1 hi')
    have e3 := hv c hx.1 j (hx.2.1 hj)
    have e4 := hv c' hy.1 j (hy.2.1 hj')
    have hxne : domain i - domain j ≠ 0 :=
      sub_ne_zero.mpr (fun h => hij (domain.injective h))
    have hb : c.2 = c'.2 := by
      have h : (c.2 - c'.2) * (domain i - domain j) = 0 := by
        linear_combination e1 - e2 - e3 + e4
      rcases mul_eq_zero.mp h with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hxne
    have ha : c.1 = c'.1 := by rw [hb] at e1; linear_combination e1 - e2
    exact Sigma.ext (Prod.ext ha hb) (heq_of_eq hxy)
  have hmaps : ∀ x ∈ E.sigma fun c => (pr c).powersetCard 2,
      x.2 ∈ M.powersetCard 2 := by
    intro x hx
    obtain ⟨c, S⟩ := x
    rw [Finset.mem_sigma] at hx
    simp only [Finset.mem_powersetCard] at hx ⊢
    exact ⟨hx.2.1.trans (hprM c hx.1), hx.2.2⟩
  calc #E * tt.choose 2 ≤ ∑ c ∈ E, (#(pr c)).choose 2 := hsum
    _ = #(E.sigma fun c => (pr c).powersetCard 2) := hsigma.symm
    _ ≤ #(M.powersetCard 2) := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (#M).choose 2 := by rw [Finset.card_powersetCard]

/-- The numerical inequality behind the sharpening, for `tt ≥ 2`:
`C(e + tt, 2) ≤ C(e + 2, 2) * C(tt, 2)`. Induction on `e`; the step needs
`e + tt ≤ (e + 2) * C(tt, 2)`, which follows from `C(tt, 2) ≥ tt - 1`. -/
theorem choose_add_le_mul_choose (e tt : ℕ) (htt : 2 ≤ tt) :
    (e + tt).choose 2 ≤ (e + 2).choose 2 * tt.choose 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, tt = u + 2 := ⟨tt - 2, by omega⟩
  induction e with
  | zero => simp
  | succ e ih =>
    have hC : u + 1 ≤ (u + 2).choose 2 := by
      have h := Nat.choose_succ_succ (u + 1) 1
      simp only [Nat.choose_one_right] at h
      have h' : (u + 2).choose 2 = (u + 1) + (u + 1).choose 2 := h
      omega
    have h1 := Nat.choose_succ_succ (e + (u + 2)) 1
    have h2 := Nat.choose_succ_succ (e + 2) 1
    simp only [Nat.choose_one_right] at h1 h2
    have h1' : ((e + (u + 2)) + 1).choose 2 =
        (e + (u + 2)) + (e + (u + 2)).choose 2 := h1
    have h2' : ((e + 2) + 1).choose 2 = (e + 2) + (e + 2).choose 2 := h2
    have hmul : (e + 2) * (u + 1) ≤ (e + 2) * (u + 2).choose 2 :=
      Nat.mul_le_mul_left _ hC
    have hexp : (e + 2) * (u + 1) = e * u + e + 2 * u + 2 := by ring
    rw [show e + 1 + (u + 2) = (e + (u + 2)) + 1 by ring,
      show e + 1 + 2 = (e + 2) + 1 by ring, h1', h2', add_mul]
    omega

open Classical in
/-- Case I of the dichotomy, copy-modified from #3284's `caseI_count`: the second
candidate difference vanishes at the root `r₀` in every row. The modification
records `r = #M` for `M = Zᶜ` and the private-point bound
`#(pr c) ≥ max(2, r - e)`, then pair-counts to `C(e + 2, 2)` instead of
using `r ≤ 2e + 1`. -/
theorem caseI_count_choose [Fintype F] (domain : ι ↪ F) {t : ℕ} (f g : Fin t → ι → F) {d A s : ℕ}
    (hs : 1 ≤ s) (E : Finset (F × F)) (Pf : F × F → Fin t → F[X])
    (hPf : ∀ c ∈ E, IsInterleavedAffineExceptional domain f g d A s c.1 c.2 (Pf c))
    (c₁ c₂ : F × F) (h₁ : c₁ ∈ E) (h₂ : c₂ ∈ E) (δβ r₀ : F) (hδβ : δβ = c₂.2 - c₁.2)
    (hδ : δβ ≠ 0) (hmul : δβ * r₀ = -(c₂.1 - c₁.1))
    (hL21 : affineMultiplier c₂.1 c₂.2 - affineMultiplier c₁.1 c₁.2 = C δβ * (X - C r₀))
    (hid : ∀ c ∈ E, ∀ r, (Pf c r - Pf c₁ r) *
        (affineMultiplier c₂.1 c₂.2 - affineMultiplier c₁.1 c₁.2) =
      (affineMultiplier c.1 c.2 - affineMultiplier c₁.1 c₁.2) * (Pf c₂ r - Pf c₁ r))
    (hII : ∀ r, (Pf c₂ r - Pf c₁ r).eval r₀ = 0) :
    #E ≤ (Fintype.card ι - A + 2).choose 2 := by
  classical
  set n := Fintype.card ι with hn
  let L : F × F → F[X] := fun c => affineMultiplier c.1 c.2
  have hLeval : ∀ c x, (L c).eval x = c.1 + c.2 * x := fun c x => eval_affineMultiplier' _ _ _
  let T : F × F → Finset ι := fun c => interleavedAgreementSet domain f g c.1 c.2 (Pf c)
  have hT : ∀ c, ∀ i ∈ T c, ∀ r,
      (Pf c r).eval (domain i) = f r i + (c.1 + c.2 * domain i) * g r i := by
    intro c i hi r
    exact (mem_interleavedAgreementSet domain f g c.1 c.2 (Pf c) i).mp hi r
  have hTcard : ∀ c ∈ E, A ≤ #(T c) := fun c hc => (hPf c hc).2.1
  have hdegL : ∀ c, (L c).degree ≤ 1 := fun c => B_fc3bb44d73180ae6e7e39ab5a0bce8868fc9ef0ec37b5fd12d93d75ab45ca0a2.AffineExact.degree_affineMultiplier_le _ _
  have hdegP : ∀ c ∈ E, ∀ r, (Pf c r).degree ≤ d := fun c hc r => (hPf c hc).1 r
  have hdegPsub : ∀ c ∈ E, ∀ c' ∈ E, ∀ r, (Pf c r - Pf c' r).degree ≤ d := fun c hc c' hc' r =>
    (degree_sub_le _ _).trans (max_le (hdegP c hc r) (hdegP c' hc' r))
  choose Q hQ using fun r => (dvd_iff_isRoot.mpr (hII r) : X - C r₀ ∣ Pf c₂ r - Pf c₁ r)
  let G : Fin t → F[X] := fun r => C δβ⁻¹ * Q r
  have hG21 : ∀ r, Pf c₂ r - Pf c₁ r = (L c₂ - L c₁) * G r := by
    intro r
    rw [hQ r, hL21]
    simp only [G]
    rw [show C δβ * (X - C r₀) * (C δβ⁻¹ * Q r) = (C (δβ * δβ⁻¹)) * ((X - C r₀) * Q r) by
      rw [C_mul]; ring, mul_inv_cancel₀ hδ, C_1, one_mul]
  have hLne : L c₂ - L c₁ ≠ 0 := by
    rw [hL21]; exact mul_ne_zero (C_ne_zero.mpr hδ) (X_sub_C_ne_zero r₀)
  have hnatL : (L c₂ - L c₁).natDegree = 1 := by
    rw [hL21, natDegree_C_mul hδ, natDegree_X_sub_C]
  let Fr : Fin t → F[X] := fun r => Pf c₁ r - L c₁ * G r
  have hdegs : ∀ r, (G r).degree < d ∧ (Fr r).degree ≤ d := fun r =>
    degrees_of_div (hdegP c₁ h₁ r) (hdegPsub c₂ h₂ c₁ h₁ r) (hdegL c₁) hLne hnatL (hG21 r)
  have hPc : ∀ c ∈ E, ∀ r, Pf c r = Fr r + L c * G r := by
    intro c hc r
    have h := hid c hc r
    rw [hG21 r] at h
    have h' : (Pf c r - Pf c₁ r) * (L c₂ - L c₁) = ((L c - L c₁) * G r) * (L c₂ - L c₁) := by
      rw [h]; ring
    have h'' := mul_right_cancel₀ hLne h'
    simp only [Fr]
    linear_combination h''
  let Z : Finset ι := univ.filter fun i =>
    ∀ r, (Fr r).eval (domain i) = f r i ∧ (G r).eval (domain i) = g r i
  let pr : F × F → Finset ι := fun c => (T c).filter fun i => i ∉ Z
  have hpriv : ∀ c ∈ E, s + 1 ≤ #(pr c) := by
    intro c hc
    by_contra hlt
    push Not at hlt
    apply (hPf c hc).2.2 Fr G (fun r => (hdegs r).2) (fun r => (hdegs r).1)
    refine ⟨fun r => hPc c hc r, ?_⟩
    have : interleavedAgreementLoss domain f g c.1 c.2 (Pf c) Fr G = pr c := by
      ext i
      simp only [interleavedAgreementLoss, pr, Z, T, Finset.mem_filter, Finset.mem_univ,
        true_and, ne_eq, not_forall, not_and_or]
    rw [this]
    omega
  let v : ι → F := fun i =>
    if h : ∃ r, (G r).eval (domain i) ≠ g r i then
      ((Fr h.choose).eval (domain i) - f h.choose i) / (g h.choose i - (G h.choose).eval (domain i))
    else 0
  have hv : ∀ c ∈ E, ∀ i ∈ pr c, c.1 + c.2 * domain i = v i := by
    intro c hc i hi
    simp only [pr, Finset.mem_filter] at hi
    have heq : ∀ r, (Fr r).eval (domain i) + (c.1 + c.2 * domain i) * (G r).eval (domain i) =
        f r i + (c.1 + c.2 * domain i) * g r i := by
      intro r
      have := hT c i hi.1 r
      rw [hPc c hc r, eval_add, eval_mul, hLeval] at this
      exact this
    have hex : ∃ r, (G r).eval (domain i) ≠ g r i := by
      by_contra hno
      push Not at hno
      apply hi.2
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r
      refine ⟨?_, hno r⟩
      have := heq r
      rw [hno r] at this
      linear_combination this
    simp only [v, hex, dite_true]
    have hne : g hex.choose i - (G hex.choose).eval (domain i) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm hex.choose_spec)
    rw [eq_div_iff hne]
    linear_combination -(heq hex.choose)
  let M : Finset ι := univ.filter fun i => i ∉ Z
  have hZM : #Z + #M = n := by
    simpa [M] using Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun i => i ∈ Z) |>.trans (by simp [Z, n])
  have hAn : A ≤ n :=
    (hTcard c₁ h₁).trans (by simpa [n] using Finset.card_le_univ (T c₁))
  set e := n - A with he
  set tt := max 2 (#M - e) with htt
  have hprcard : ∀ c ∈ E, tt ≤ #(pr c) := by
    intro c hc
    have hsub : T c ⊆ pr c ∪ Z := by
      intro i hi
      by_cases hiZ : i ∈ Z
      · exact Finset.mem_union_right _ hiZ
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hiZ⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hTc := hTcard c hc
    have hprivc := hpriv c hc
    omega
  have hpair := mul_choose_two_le_of_pinned domain E M v pr tt
    (fun c _ i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    hprcard hv
  have htt2 : 2 ≤ tt := le_max_left _ _
  have hchoosepos : 0 < tt.choose 2 := Nat.choose_pos htt2
  by_cases hr : #M ≤ e + 2
  · calc #E = #E * 1 := by ring
      _ ≤ #E * tt.choose 2 := Nat.mul_le_mul_left _ hchoosepos
      _ ≤ (#M).choose 2 := hpair
      _ ≤ (e + 2).choose 2 := Nat.choose_le_choose 2 hr
  · have htt_eq : tt = #M - e := max_eq_right (by omega)
    have hr_eq : #M = e + tt := by omega
    have hineq := choose_add_le_mul_choose e tt htt2
    rw [← hr_eq] at hineq
    exact Nat.le_of_mul_le_mul_right (hpair.trans hineq) hchoosepos

open Classical in
/-- The dichotomy count, copy-modified from #3284's `card_exc_le`: at most `q`
exceptional challenges, or at most `C(e + 2, 2)`. -/
theorem card_exc_le_choose [Fintype F] (domain : ι ↪ F) {t : ℕ} (f g : Fin t → ι → F) {d A s : ℕ}
    (hs : 1 ≤ s) (h3 : 2 * Fintype.card ι + d + 2 ≤ 3 * A) :
    #(univ.filter fun c : F × F => ∃ P, IsInterleavedAffineExceptional domain f g d A s c.1 c.2 P)
        ≤ Fintype.card F ∨
    #(univ.filter fun c : F × F => ∃ P, IsInterleavedAffineExceptional domain f g d A s c.1 c.2 P)
        ≤ (Fintype.card ι - A + 2).choose 2 := by
  classical
  set E := univ.filter fun c : F × F =>
    ∃ P, IsInterleavedAffineExceptional domain f g d A s c.1 c.2 P with hE
  have hc : ∀ c ∈ E, ∃ P, IsInterleavedAffineExceptional domain f g d A s c.1 c.2 P :=
    fun c hc => (Finset.mem_filter.mp hc).2
  choose! Pf hPf using hc
  set n := Fintype.card ι with hn
  let L : F × F → F[X] := fun c => affineMultiplier c.1 c.2
  have hLeval : ∀ c x, (L c).eval x = c.1 + c.2 * x := fun c x => eval_affineMultiplier' _ _ _
  let T : F × F → Finset ι := fun c => interleavedAgreementSet domain f g c.1 c.2 (Pf c)
  have hT : ∀ c, ∀ i ∈ T c, ∀ r,
      (Pf c r).eval (domain i) = f r i + (c.1 + c.2 * domain i) * g r i := by
    intro c i hi r
    exact (mem_interleavedAgreementSet domain f g c.1 c.2 (Pf c) i).mp hi r
  have hTcard : ∀ c ∈ E, A ≤ #(T c) := fun c hc => (hPf c hc).2.1
  by_cases hpair : ∃ c₁ ∈ E, ∃ c₂ ∈ E, c₁.2 ≠ c₂.2
  swap
  · left
    push Not at hpair
    rcases E.eq_empty_or_nonempty with hE0 | ⟨c₀, hc₀⟩
    · rw [hE0]; simp
    · have hsub : E ⊆ univ.image fun a : F => ((a, c₀.2) : F × F) := by
        intro c hc
        exact Finset.mem_image.mpr ⟨c.1, Finset.mem_univ _, by rw [← hpair c hc c₀ hc₀]⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  obtain ⟨c₁, h₁, c₂, h₂, h12⟩ := hpair
  have hAn : A ≤ n := (hTcard c₁ h₁).trans (Finset.card_le_univ _)
  set δβ := c₂.2 - c₁.2 with hδβ
  have hδ : δβ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  set r₀ : F := -(c₂.1 - c₁.1) / δβ with hr₀
  have hmul : δβ * r₀ = -(c₂.1 - c₁.1) := by rw [hr₀]; field_simp
  have hL21 : L c₂ - L c₁ = C δβ * (X - C r₀) := by
    calc L c₂ - L c₁ = C (c₂.1 - c₁.1) + C δβ * X := by
          simp only [L, affineMultiplier, hδβ, C_sub]; ring
      _ = C δβ * (X - C r₀) := by rw [mul_sub, ← C_mul, hmul, C_neg]; ring
  have hdegL : ∀ c, (L c).degree ≤ 1 := fun c => B_fc3bb44d73180ae6e7e39ab5a0bce8868fc9ef0ec37b5fd12d93d75ab45ca0a2.AffineExact.degree_affineMultiplier_le _ _
  have hdegLsub : ∀ c c', (L c - L c').degree ≤ 1 := fun c c' =>
    (degree_sub_le _ _).trans (max_le (hdegL c) (hdegL c'))
  have hdegP : ∀ c ∈ E, ∀ r, (Pf c r).degree ≤ d := fun c hc r => (hPf c hc).1 r
  have hdegPsub : ∀ c ∈ E, ∀ c' ∈ E, ∀ r, (Pf c r - Pf c' r).degree ≤ d := fun c hc c' hc' r =>
    (degree_sub_le _ _).trans (max_le (hdegP c hc r) (hdegP c' hc' r))
  have hid : ∀ c ∈ E, ∀ r, (Pf c r - Pf c₁ r) * (L c₂ - L c₁) =
      (L c - L c₁) * (Pf c₂ r - Pf c₁ r) := by
    intro c hc r
    refine eq_of_agree' (D := d + 1) domain
      (degree_mul_le_succ (hdegPsub c hc c₁ h₁ r) (hdegLsub c₂ c₁))
      (by rw [mul_comm]; exact degree_mul_le_succ (hdegPsub c₂ h₂ c₁ h₁ r) (hdegLsub c c₁))
      (T c₁ ∩ T c₂ ∩ T c) ?_ ?_
    · have k1 := card_inter_ge' (T c₁) (T c₂)
      have k2 := card_inter_ge' (T c₁ ∩ T c₂) (T c)
      have := hTcard c₁ h₁
      have := hTcard c₂ h₂
      have := hTcard c hc
      omega
    · intro i hi
      simp only [Finset.mem_inter] at hi
      simp only [eval_mul, eval_sub, hLeval, hT c i hi.2 r, hT c₁ i hi.1.1 r, hT c₂ i hi.1.2 r]
      ring
  by_cases hII : ∃ r, (Pf c₂ r - Pf c₁ r).eval r₀ ≠ 0
  · left
    obtain ⟨r, hr⟩ := hII
    set v := c₁.1 + c₁.2 * r₀
    have hsub : E ⊆ univ.image fun b : F => ((v - b * r₀, b) : F × F) := by
      intro c hc
      have h := congrArg (Polynomial.eval r₀) (hid c hc r)
      have hz : (L c₂ - L c₁).eval r₀ = 0 := by rw [hL21]; simp
      rw [eval_mul, eval_mul, hz, mul_zero] at h
      have hz' : (L c - L c₁).eval r₀ = 0 := by
        rcases mul_eq_zero.mp h.symm with h' | h'
        · exact h'
        · exact absurd h' hr
      rw [eval_sub, hLeval, hLeval] at hz'
      refine Finset.mem_image.mpr ⟨c.2, Finset.mem_univ _, ?_⟩
      ext
      · simp only [v]; linear_combination -hz'
      · rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  right
  push Not at hII
  exact caseI_count_choose domain f g hs E Pf hPf c₁ c₂ h₁ h₂ δβ r₀ hδβ hδ hmul hL21 hid hII

/-- Interleaved upper bound `max(q, C(e + 2, 2)) / q^2` at every loss `s ≥ 1`
(copy-modified from #3284's `interleavedAffineMcaError_le_max`). -/
theorem interleaved_le_max_choose [Fintype F] (domain : ι ↪ F) {t d A s : ℕ}
    (hs : 1 ≤ s) (h3 : 2 * Fintype.card ι + d + 2 ≤ 3 * A) :
    interleavedAffineMcaError domain t d A s ≤
      ENNReal.ofReal (((max (Fintype.card F) ((Fintype.card ι - A + 2).choose 2) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ 2) := by
  classical
  unfold interleavedAffineMcaError
  refine iSup_le fun w => ENNReal.ofReal_le_ofReal ?_
  gcongr
  have h := card_exc_le_choose domain w.1 w.2 hs h3
  have h' : #(univ.filter fun c : F × F =>
      ∃ P, IsInterleavedAffineExceptional domain w.1 w.2 d A s c.1 c.2 P) ≤
      max (Fintype.card F) ((Fintype.card ι - A + 2).choose 2) := by
    rcases h with h | h
    · exact h.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  exact_mod_cast h'

open Classical in
/-- Lower bound for the choose term: the parabola construction. For `S` a
set of `e + 2` domain points (`e = n - A ≥ 1`), `f = -x^2`, `g = 1` on
`S` and zero elsewhere, the candidate `P = 0` is exceptional for the
`C(e + 2, 2)` lines through two points `(x, x^2)` with `x ∈ S`. -/
theorem choose_le_affineMcaError [Fintype F] (domain : ι ↪ F) {d A : ℕ}
    (hAn : A ≤ Fintype.card ι) (h3 : 2 * Fintype.card ι + d + 2 ≤ 3 * A)
    (he : 1 ≤ Fintype.card ι - A) :
    ENNReal.ofReal (((Fintype.card ι - A + 2).choose 2 : ℝ) /
        (Fintype.card F : ℝ) ^ 2) ≤
      affineMcaError domain d A 1 := by
  classical
  set n := Fintype.card ι with hn
  set e := n - A with he'
  obtain ⟨S, hSuniv, hScard⟩ := Finset.exists_subset_card_eq (n := e + 2)
    (s := (univ : Finset ι)) (by rw [card_univ]; omega)
  let f : ι → F := fun i => if i ∈ S then -(domain i) ^ 2 else 0
  let g : ι → F := fun i => if i ∈ S then 1 else 0
  have hfS : ∀ k ∈ S, f k = -(domain k) ^ 2 := by intro k hk; simp [f, hk]
  have hfnS : ∀ k ∉ S, f k = 0 := by intro k hk; simp [f, hk]
  have hgS : ∀ k ∈ S, g k = 1 := by intro k hk; simp [g, hk]
  have hgnS : ∀ k ∉ S, g k = 0 := by intro k hk; simp [g, hk]
  have hne : Nonempty ι := by
    rw [← Fintype.card_pos_iff]; omega
  obtain ⟨i0⟩ := hne
  have hexists : ∀ U : Finset ι, ∃ i j : ι, U ∈ S.powersetCard 2 →
      i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ U = {i, j} := by
    intro U
    by_cases hU : U ∈ S.powersetCard 2
    · obtain ⟨hUS, hUcard⟩ := Finset.mem_powersetCard.mp hU
      obtain ⟨i, j, hij, hUij⟩ := Finset.card_eq_two.mp hUcard
      exact ⟨i, j, fun _ => ⟨hUS (by rw [hUij]; simp), hUS (by rw [hUij]; simp),
        hij, hUij⟩⟩
    · exact ⟨i0, i0, fun h => absurd h hU⟩
  haveI : Nonempty ι := ⟨i0⟩
  choose! iOf jOf hprop using hexists
  let cOf : Finset ι → F × F := fun U =>
    (-(domain (iOf U)) * domain (jOf U), domain (iOf U) + domain (jOf U))
  have hagree : ∀ U ∈ S.powersetCard 2, ∀ k,
      k ∉ S ∨ k = iOf U ∨ k = jOf U →
      k ∈ polynomialAgreementSet domain
        (combinedWord domain f g (affineMultiplier (cOf U).1 (cOf U).2)) 0 := by
    intro U hU k hk
    obtain ⟨hiS, hjS, -, -⟩ := hprop U hU
    rw [mem_polynomialAgreementSet]
    show (0 : F[X]).eval (domain k) =
      f k + (affineMultiplier (cOf U).1 (cOf U).2).eval (domain k) * g k
    rw [eval_affineMultiplier']
    simp only [eval_zero, cOf]
    rcases hk with hk | rfl | rfl
    · rw [hfnS k hk, hgnS k hk]; simp
    · rw [hfS _ hiS, hgS _ hiS]; ring
    · rw [hfS _ hjS, hgS _ hjS]; ring
  have hexc : ∀ U ∈ S.powersetCard 2,
      IsAffineExceptional domain f g d A 1 (cOf U).1 (cOf U).2 (0 : F[X]) := by
    intro U hU
    obtain ⟨hiS, hjS, hij, -⟩ := hprop U hU
    show (0 : F[X]).degree ≤ d ∧
        A ≤ #(polynomialAgreementSet domain
          (combinedWord domain f g (affineMultiplier (cOf U).1 (cOf U).2)) 0) ∧
        ∀ F0 G0 : F[X], F0.degree ≤ d → G0.degree < d →
          ¬ IsLossWitness domain f g 1
            (affineMultiplier (cOf U).1 (cOf U).2) 0 F0 G0
    refine ⟨by simp, ?_, ?_⟩
    · have hsub : (univ \ S) ∪ {iOf U, jOf U} ⊆ polynomialAgreementSet domain
          (combinedWord domain f g (affineMultiplier (cOf U).1 (cOf U).2)) 0 := by
        intro k hk
        rcases Finset.mem_union.mp hk with hk | hk
        · exact hagree U hU k (Or.inl (Finset.mem_sdiff.mp hk).2)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hagree U hU _ (Or.inr (Or.inl rfl))
          · exact hagree U hU _ (Or.inr (Or.inr rfl))
      have hdisj : Disjoint (univ \ S) {iOf U, jOf U} := by
        rw [Finset.disjoint_left]
        intro k hk hk2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk2
        rcases hk2 with rfl | rfl
        · exact (Finset.mem_sdiff.mp hk).2 hiS
        · exact (Finset.mem_sdiff.mp hk).2 hjS
      have hcard : #((univ \ S) ∪ {iOf U, jOf U}) = n - e := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff,
          Finset.inter_univ, card_univ, Finset.card_pair hij, hScard]
        omega
      calc A = n - e := by omega
        _ = #((univ \ S) ∪ {iOf U, jOf U}) := hcard.symm
        _ ≤ #(polynomialAgreementSet domain
            (combinedWord domain f g (affineMultiplier (cOf U).1 (cOf U).2)) 0) :=
          Finset.card_le_card hsub
    · intro F0 G0 _hFdeg hGdeg hw
      obtain ⟨hPeq, hloss⟩ := hw
      have hG0 : G0 = 0 := by
        by_contra hGne
        have hroots := card_roots_domain_le domain hGne
          (natDegree_le_of_degree_le hGdeg.le)
        have hsubR : (univ \ S) \ agreementLoss domain f g
            (affineMultiplier (cOf U).1 (cOf U).2) 0 F0 G0 ⊆
            univ.filter fun k => G0.eval (domain k) = 0 := by
          intro k hk
          obtain ⟨hkS, hkLoss⟩ := Finset.mem_sdiff.mp hk
          have hkS' : k ∉ S := (Finset.mem_sdiff.mp hkS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hkne
          apply hkLoss
          simp only [agreementLoss, Finset.mem_filter]
          exact ⟨hagree U hU k (Or.inl hkS'), Or.inr (by rw [hgnS k hkS']; exact hkne)⟩
        have hcardle : #(univ \ S) ≤
            #((univ \ S) \ agreementLoss domain f g
              (affineMultiplier (cOf U).1 (cOf U).2) 0 F0 G0) +
            #(agreementLoss domain f g
              (affineMultiplier (cOf U).1 (cOf U).2) 0 F0 G0) := by
          refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
          intro k hk
          by_cases hkL : k ∈ agreementLoss domain f g
              (affineMultiplier (cOf U).1 (cOf U).2) 0 F0 G0
          · exact Finset.mem_union_right _ hkL
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hk, hkL⟩)
        have hScard' : #(univ \ S) = n - (e + 2) := by
          rw [Finset.card_sdiff, Finset.inter_univ, card_univ, hScard]
        have hRcard := Finset.card_le_card hsubR
        omega
      have hmemL : ∀ k, k = iOf U ∨ k = jOf U →
          k ∈ agreementLoss domain f g
            (affineMultiplier (cOf U).1 (cOf U).2) 0 F0 G0 := by
        intro k hk
        have hkS : k ∈ S := by
          rcases hk with rfl | rfl
          · exact hiS
          · exact hjS
        simp only [agreementLoss, Finset.mem_filter]
        refine ⟨hagree U hU k (Or.inr hk), Or.inr ?_⟩
        rw [hG0, hgS k hkS]
        simp
      have hsubL : {iOf U, jOf U} ⊆ agreementLoss domain f g
          (affineMultiplier (cOf U).1 (cOf U).2) 0 F0 G0 := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        exact hmemL k hk
      have h2le := Finset.card_le_card hsubL
      rw [Finset.card_pair hij] at h2le
      omega
  have hinj : Set.InjOn cOf (S.powersetCard 2) := by
    intro U hU V hV hc
    rw [Finset.mem_coe] at hU hV
    obtain ⟨-, -, -, hUeq⟩ := hprop U hU
    obtain ⟨-, -, -, hVeq⟩ := hprop V hV
    have hα : (cOf U).1 = (cOf V).1 := congrArg Prod.fst hc
    have hβ : (cOf U).2 = (cOf V).2 := congrArg Prod.snd hc
    simp only [cOf] at hα hβ
    have hsub : U ⊆ V := by
      intro k hk
      rw [hUeq] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      have hroot : (domain k) ^ 2 =
          (domain (iOf U) + domain (jOf U)) * domain k +
            (-(domain (iOf U)) * domain (jOf U)) := by
        rcases hk with rfl | rfl <;> ring
      have hfac : (domain k - domain (iOf V)) * (domain k - domain (jOf V)) = 0 := by
        linear_combination hroot + domain k * hβ + hα
      rw [hVeq]
      rcases mul_eq_zero.mp hfac with h | h
      · have hki : k = iOf V := domain.injective (sub_eq_zero.mp h)
        simp [hki]
      · have hkj : k = jOf V := domain.injective (sub_eq_zero.mp h)
        simp [hkj]
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [(Finset.mem_powersetCard.mp hU).2, (Finset.mem_powersetCard.mp hV).2]
  have hcount : (e + 2).choose 2 ≤
      #{c : F × F | ∃ P, IsAffineExceptional domain f g d A 1 c.1 c.2 P} := by
    calc (e + 2).choose 2 = #(S.powersetCard 2) := by
          rw [Finset.card_powersetCard, hScard]
      _ ≤ #{c : F × F | ∃ P, IsAffineExceptional domain f g d A 1 c.1 c.2 P} :=
          Finset.card_le_card_of_injOn cOf
            (fun U hU => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, 0, hexc U hU⟩) hinj
  refine le_trans ?_ (le_affineMcaError domain d A 1 f g)
  apply ENNReal.ofReal_le_ofReal
  gcongr

/-- Exact affine combiner error at loss one below the line condition:
interleaved upper bound for every `t`, and the single-row exact value
`max(q, C(e + 2, 2)) / q^2` with `e = n - A`, no choose hypothesis. -/
theorem result {ι F : Type*} [Fintype ι] [Field F] [Fintype F] [DecidableEq F]
    (domain : ι ↪ F) :
    (∀ t d A : ℕ, A ≤ Fintype.card ι → 2 * Fintype.card ι + d + 2 ≤ 3 * A →
      ReedSolomon.interleavedAffineMcaError domain t d A 1 ≤
        ENNReal.ofReal
          (((max (Fintype.card F) ((Fintype.card ι - A + 2).choose 2) : ℕ) : ℝ) /
            (Fintype.card F : ℝ) ^ 2)) ∧
    (∀ d A : ℕ, 1 + d < Fintype.card ι → A ≤ Fintype.card ι →
      2 * Fintype.card ι + d + 2 ≤ 3 * A →
      ReedSolomon.affineMcaError domain d A 1 =
        ENNReal.ofReal
          (((max (Fintype.card F) ((Fintype.card ι - A + 2).choose 2) : ℕ) : ℝ) /
            (Fintype.card F : ℝ) ^ 2)) := by
  constructor
  · intro t d A _hAn h3
    exact interleaved_le_max_choose domain le_rfl h3
  · intro d A h1d hAn h3
    apply le_antisymm
    · have h := interleaved_le_max_choose (t := 1) (d := d) (A := A) (s := 1)
        domain le_rfl h3
      rwa [interleavedAffineMcaError_one] at h
    · by_cases hcase : (Fintype.card ι - A + 2).choose 2 ≤ Fintype.card F
      · rw [max_eq_left hcase]
        have hq := le_interleavedAffineMcaError_one_div (t := 1) (d := d)
          (A := A) (s := 1) domain le_rfl h1d hAn
        rw [interleavedAffineMcaError_one] at hq
        refine le_trans ?_ hq
        apply ENNReal.ofReal_le_ofReal
        apply le_of_eq
        have hq0 : (Fintype.card F : ℝ) ≠ 0 :=
          by exact_mod_cast Fintype.card_ne_zero
        rw [pow_two, ← div_div, div_self hq0]
      · push Not at hcase
        rw [max_eq_right hcase.le]
        refine choose_le_affineMcaError domain hAn h3 ?_
        by_contra he0
        push Not at he0
        have he00 : Fintype.card ι - A = 0 := by omega
        rw [he00] at hcase
        norm_num at hcase

end Contribution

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
#print axioms Contribution.result
