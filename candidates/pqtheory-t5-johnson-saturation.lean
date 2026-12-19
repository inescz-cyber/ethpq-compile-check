import ArkLib.Data.CodingTheory.ReedSolomon.Agreement

namespace Contribution

open Polynomial
open scoped Finset

/-- **Johnson pairwise-agreement saturation frontier for ArkLib Reed--Solomon
common agreement sets** (Summit T5, ArkLib pin 08dd9464).

Upstream `ReedSolomon.card_inter_commonPolynomialAgreementSet_le`
(`ArkLib/Data/CodingTheory/ReedSolomon/Agreement.lean`) proves only the
one-direction bound: two distinct degree-`≤ d` polynomial pairs share at most
`d` common agreement coordinates with received words `(f, g)`, and
`card_inter_interleavedCommonAgreementSet_le` is the interleaved analogue.
Neither bound is shown attainable, and the equality case is not classified.
This record closes that limitation exactly:

1. The bound `d` is best possible uniformly: for every `d ≤ |ι|` there are
   received words and distinct degree-`≤ d` pairs whose common agreement
   sets intersect in exactly `d` coordinates.
2. Saturation classification, first coordinate: if the intersection has
   exactly `d` coordinates and the first polynomials differ, then their
   difference is a nonzero constant multiple of the vanishing polynomial
   `∏ i ∈ I, (X - C (domain i))` of the intersection `I`, has natural degree
   exactly `d`, and `I` is exactly the full agreement set of the two first
   polynomials (no agreement coordinate is hidden by the received words).
3. The same classification for the second coordinate.
4. The interleaved bound is attainable at every `d ≤ |ι|` if and only if
   the row type `κ` is nonempty: with no rows the two tuples cannot be
   distinct, so the bound is vacuous; with a row it is sharp.
5. Interleaved saturation classification: if the interleaved intersection
   has exactly `d` coordinates and some row's first (resp. second)
   polynomials differ, that row's difference is a nonzero constant multiple
   of the vanishing polynomial of the interleaved intersection, of natural
   degree exactly `d`, and the row's full agreement set equals the
   interleaved intersection. -/
theorem result
    {F ι κ : Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (domain : ι ↪ F) :
    (∀ d : ℕ, d ≤ Fintype.card ι →
      ∃ f g : ι → F, ∃ F₀ G₀ F₁ G₁ : F[X],
        F₀.degree ≤ d ∧ G₀.degree ≤ d ∧ F₁.degree ≤ d ∧ G₁.degree ≤ d ∧
        (F₀, G₀) ≠ (F₁, G₁) ∧
        #(ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
          ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁) = d) ∧
    (∀ (d : ℕ) (f g : ι → F) (F₀ G₀ F₁ G₁ : F[X]),
      F₀.degree ≤ d → G₀.degree ≤ d → F₁.degree ≤ d → G₁.degree ≤ d →
      #(ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
        ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁) = d →
      F₀ ≠ F₁ →
      ∃ c : F, c ≠ 0 ∧
        F₀ - F₁ = C c * ∏ i ∈ (ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
          ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁),
            (X - C (domain i)) ∧
        (F₀ - F₁).natDegree = d ∧
        (Finset.univ.filter fun i => F₀.eval (domain i) = F₁.eval (domain i)) =
          (ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
            ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁)) ∧
    (∀ (d : ℕ) (f g : ι → F) (F₀ G₀ F₁ G₁ : F[X]),
      F₀.degree ≤ d → G₀.degree ≤ d → F₁.degree ≤ d → G₁.degree ≤ d →
      #(ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
        ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁) = d →
      G₀ ≠ G₁ →
      ∃ c : F, c ≠ 0 ∧
        G₀ - G₁ = C c * ∏ i ∈ (ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
          ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁),
            (X - C (domain i)) ∧
        (G₀ - G₁).natDegree = d ∧
        (Finset.univ.filter fun i => G₀.eval (domain i) = G₁.eval (domain i)) =
          (ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
            ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁)) ∧
    ((∀ d : ℕ, d ≤ Fintype.card ι →
      ∃ f g : κ → ι → F, ∃ F₀ G₀ F₁ G₁ : κ → F[X],
        (∀ r, (F₀ r).degree ≤ d) ∧ (∀ r, (G₀ r).degree ≤ d) ∧
        (∀ r, (F₁ r).degree ≤ d) ∧ (∀ r, (G₁ r).degree ≤ d) ∧
        (F₀, G₀) ≠ (F₁, G₁) ∧
        #(ReedSolomon.interleavedCommonAgreementSet domain f g F₀ G₀ ∩
          ReedSolomon.interleavedCommonAgreementSet domain f g F₁ G₁) = d) ↔
      Nonempty κ) ∧
    (∀ (d : ℕ) (f g : κ → ι → F) (F₀ G₀ F₁ G₁ : κ → F[X]) (r : κ),
      (∀ s, (F₀ s).degree ≤ d) → (∀ s, (G₀ s).degree ≤ d) →
      (∀ s, (F₁ s).degree ≤ d) → (∀ s, (G₁ s).degree ≤ d) →
      #(ReedSolomon.interleavedCommonAgreementSet domain f g F₀ G₀ ∩
        ReedSolomon.interleavedCommonAgreementSet domain f g F₁ G₁) = d →
      F₀ r ≠ F₁ r →
      ∃ c : F, c ≠ 0 ∧
        F₀ r - F₁ r =
          C c * ∏ i ∈ (ReedSolomon.interleavedCommonAgreementSet domain f g F₀ G₀ ∩
            ReedSolomon.interleavedCommonAgreementSet domain f g F₁ G₁),
              (X - C (domain i)) ∧
        (F₀ r - F₁ r).natDegree = d ∧
        (Finset.univ.filter fun i => (F₀ r).eval (domain i) = (F₁ r).eval (domain i)) =
          (ReedSolomon.interleavedCommonAgreementSet domain f g F₀ G₀ ∩
            ReedSolomon.interleavedCommonAgreementSet domain f g F₁ G₁)) ∧
    (∀ (d : ℕ) (f g : κ → ι → F) (F₀ G₀ F₁ G₁ : κ → F[X]) (r : κ),
      (∀ s, (F₀ s).degree ≤ d) → (∀ s, (G₀ s).degree ≤ d) →
      (∀ s, (F₁ s).degree ≤ d) → (∀ s, (G₁ s).degree ≤ d) →
      #(ReedSolomon.interleavedCommonAgreementSet domain f g F₀ G₀ ∩
        ReedSolomon.interleavedCommonAgreementSet domain f g F₁ G₁) = d →
      G₀ r ≠ G₁ r →
      ∃ c : F, c ≠ 0 ∧
        G₀ r - G₁ r =
          C c * ∏ i ∈ (ReedSolomon.interleavedCommonAgreementSet domain f g F₀ G₀ ∩
            ReedSolomon.interleavedCommonAgreementSet domain f g F₁ G₁),
              (X - C (domain i)) ∧
        (G₀ r - G₁ r).natDegree = d ∧
        (Finset.univ.filter fun i => (G₀ r).eval (domain i) = (G₁ r).eval (domain i)) =
          (ReedSolomon.interleavedCommonAgreementSet domain f g F₀ G₀ ∩
            ReedSolomon.interleavedCommonAgreementSet domain f g F₁ G₁)) := by
  classical
  -- Vanishing polynomial facts for a finset of coordinates.
  have hq_monic : ∀ S : Finset ι,
      (∏ i ∈ S, (X - C (domain i)) : F[X]).Monic := fun S =>
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hq_natDegree : ∀ S : Finset ι,
      (∏ i ∈ S, (X - C (domain i)) : F[X]).natDegree = #S := by
    intro S
    rw [natDegree_prod_of_monic (s := S) (f := fun i => X - C (domain i)) (fun i _ => monic_X_sub_C _)]
    simp
  have hq_eval : ∀ (S : Finset ι) (i : ι),
      (∏ j ∈ S, (X - C (domain j)) : F[X]).eval (domain i) = 0 ↔ i ∈ S := by
    intro S i
    rw [eval_prod]
    simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
    constructor
    · rintro ⟨j, hj, h⟩
      have : i = j := domain.injective h
      rwa [this]
    · intro hi
      exact ⟨i, hi, rfl⟩
  -- Factorization of a degree-≤ d polynomial vanishing on d coordinates.
  have hfactor : ∀ (d : ℕ) (p : F[X]) (S : Finset ι),
      p ≠ 0 → p.degree ≤ d → #S = d →
      (∀ i ∈ S, p.eval (domain i) = 0) →
      ∃ c : F, c ≠ 0 ∧ p = C c * ∏ i ∈ S, (X - C (domain i)) ∧
        p.natDegree = d := by
    intro d p S hp hdeg hS hroots
    set q : F[X] := ∏ i ∈ S, (X - C (domain i)) with hq
    have hqne : q ≠ 0 := (hq_monic S).ne_zero
    have hdvd : q ∣ p := by
      have hqeq : q = ((S.map domain).val.map fun a => X - C a).prod := by
        rw [hq, ← Finset.prod_map]
        rfl
      rw [hqeq, Multiset.prod_X_sub_C_dvd_iff_le_roots hp]
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a ∈ S.map domain
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
        have hcount : Multiset.count (domain i) (S.map domain).val = 1 :=
          Multiset.count_eq_one_of_mem (S.map domain).nodup (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
        rw [hcount]
        exact Multiset.count_pos.mpr ((mem_roots hp).mpr (hroots i hi))
      · have hcount : Multiset.count a (S.map domain).val = 0 :=
          Multiset.count_eq_zero_of_notMem ha
        rw [hcount]
        exact Nat.zero_le _
    obtain ⟨r, hr⟩ := hdvd
    have hrne : r ≠ 0 := fun h => hp (by rw [hr, h, mul_zero])
    have hnat_le : p.natDegree ≤ d := natDegree_le_iff_degree_le.mpr hdeg
    have hnat_q : q.natDegree = d := by rw [hq_natDegree, hS]
    have hnat : p.natDegree = q.natDegree + r.natDegree := by
      rw [hr, natDegree_mul hqne hrne]
    have hr0 : r.natDegree = 0 := by omega
    refine ⟨r.coeff 0, ?_, ?_, by omega⟩
    · intro hc
      apply hrne
      rw [eq_C_of_natDegree_eq_zero hr0, hc, map_zero]
    · have hrC : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero hr0
      rw [hr, hrC, mul_comm]
  -- Saturation classification, first coordinate (second follows by swapping).
  have heq_first : ∀ (d : ℕ) (f g : ι → F) (F₀ G₀ F₁ G₁ : F[X]),
      F₀.degree ≤ d → G₀.degree ≤ d → F₁.degree ≤ d → G₁.degree ≤ d →
      #(ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
        ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁) = d →
      F₀ ≠ F₁ →
      ∃ c : F, c ≠ 0 ∧
        F₀ - F₁ = C c * ∏ i ∈ (ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
          ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁),
            (X - C (domain i)) ∧
        (F₀ - F₁).natDegree = d ∧
        (Finset.univ.filter fun i => F₀.eval (domain i) = F₁.eval (domain i)) =
          (ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
            ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁) := by
    intro d f g F₀ G₀ F₁ G₁ hF₀ hG₀ hF₁ hG₁ hcard hne
    set I := ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
      ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁ with hI
    have hmem : ∀ i ∈ I, F₀.eval (domain i) = F₁.eval (domain i) := by
      intro i hi
      rw [hI, Finset.mem_inter] at hi
      rw [(ReedSolomon.mem_commonPolynomialAgreementSet domain f g F₀ G₀ i).mp hi.1 |>.1,
        (ReedSolomon.mem_commonPolynomialAgreementSet domain f g F₁ G₁ i).mp hi.2 |>.1]
    obtain ⟨c, hc, hfac, hnat⟩ := hfactor d (F₀ - F₁) I (sub_ne_zero.mpr hne)
      ((degree_sub_le _ _).trans (max_le hF₀ hF₁)) hcard
      (fun i hi => by rw [eval_sub, hmem i hi, sub_self])
    refine ⟨c, hc, hfac, hnat, ?_⟩
    -- The full first-coordinate agreement set has card ≤ d by the upstream
    -- bound applied to the pairs (F₀, 0), (F₁, 0) against (eval F₀, 0).
    have hbound := ReedSolomon.card_inter_commonPolynomialAgreementSet_le domain
      (fun i => F₀.eval (domain i)) (fun _ => 0) hF₀ (degree_le_of_natDegree_le (by rw [natDegree_zero]; exact Nat.zero_le d)) hF₁ (degree_le_of_natDegree_le (by rw [natDegree_zero]; exact Nat.zero_le d))
      (fun h => hne (Prod.mk.inj h).1)
    have hset : ReedSolomon.commonPolynomialAgreementSet domain
          (fun i => F₀.eval (domain i)) (fun _ => 0) F₀ 0 ∩
          ReedSolomon.commonPolynomialAgreementSet domain
            (fun i => F₀.eval (domain i)) (fun _ => 0) F₁ 0 =
        Finset.univ.filter fun i => F₀.eval (domain i) = F₁.eval (domain i) := by
      ext i
      simp only [Finset.mem_inter, ReedSolomon.mem_commonPolynomialAgreementSet,
        eval_zero, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, -⟩, h, -⟩; exact h.symm
      · intro h; exact ⟨⟨rfl, rfl⟩, h.symm, rfl⟩
    rw [hset] at hbound
    have hsubI : I ⊆ Finset.univ.filter fun i => F₀.eval (domain i) = F₁.eval (domain i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmem i hi
    exact (Finset.eq_of_subset_of_card_le hsubI (by rw [hcard]; exact hbound)).symm
  -- Second coordinate by swapping the two received words and pair components.
  have heq_second : ∀ (d : ℕ) (f g : ι → F) (F₀ G₀ F₁ G₁ : F[X]),
      F₀.degree ≤ d → G₀.degree ≤ d → F₁.degree ≤ d → G₁.degree ≤ d →
      #(ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
        ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁) = d →
      G₀ ≠ G₁ →
      ∃ c : F, c ≠ 0 ∧
        G₀ - G₁ = C c * ∏ i ∈ (ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
          ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁),
            (X - C (domain i)) ∧
        (G₀ - G₁).natDegree = d ∧
        (Finset.univ.filter fun i => G₀.eval (domain i) = G₁.eval (domain i)) =
          (ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
            ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁) := by
    intro d f g F₀ G₀ F₁ G₁ hF₀ hG₀ hF₁ hG₁ hcard hne
    have hswap : ReedSolomon.commonPolynomialAgreementSet domain g f G₀ F₀ ∩
          ReedSolomon.commonPolynomialAgreementSet domain g f G₁ F₁ =
        ReedSolomon.commonPolynomialAgreementSet domain f g F₀ G₀ ∩
          ReedSolomon.commonPolynomialAgreementSet domain f g F₁ G₁ := by
      ext i
      simp [and_comm]
    have h := heq_first d g f G₀ F₀ G₁ F₁ hG₀ hF₀ hG₁ hF₁ (by rw [hswap]; exact hcard) hne
    rwa [hswap] at h
  -- Sharpness construction data for a chosen coordinate set S of card d.
  have hsharp_data : ∀ (d : ℕ) (S : Finset ι), #S = d →
      (∏ i ∈ S, (X - C (domain i)) : F[X]).degree ≤ d ∧
      ReedSolomon.commonPolynomialAgreementSet domain (fun _ => 0) (fun _ => 0) 0 0 ∩
        ReedSolomon.commonPolynomialAgreementSet domain (fun _ => 0) (fun _ => 0)
          (∏ i ∈ S, (X - C (domain i))) 0 = S := by
    intro d S hS
    constructor
    · exact degree_le_of_natDegree_le (by rw [hq_natDegree, hS])
    · ext i
      simp only [Finset.mem_inter, ReedSolomon.mem_commonPolynomialAgreementSet,
        eval_zero]
      simp [hq_eval S i]
  refine ⟨?_, heq_first, heq_second, ?_, ?_, ?_⟩
  · -- (1) Pairwise sharpness.
    intro d hd
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := d)
      (by rwa [Finset.card_univ])
    obtain ⟨hdeg, hset⟩ := hsharp_data d S hS
    refine ⟨fun _ => 0, fun _ => 0, 0, 0, ∏ i ∈ S, (X - C (domain i)), 0,
      degree_le_of_natDegree_le (by rw [natDegree_zero]; exact Nat.zero_le d), degree_le_of_natDegree_le (by rw [natDegree_zero]; exact Nat.zero_le d), hdeg, degree_le_of_natDegree_le (by rw [natDegree_zero]; exact Nat.zero_le d), ?_, by rw [hset, hS]⟩
    intro h
    exact (hq_monic S).ne_zero (Prod.mk.inj h).1.symm
  · -- (4) Interleaved sharpness iff κ nonempty.
    constructor
    · intro h
      obtain ⟨f, g, F₀, G₀, F₁, G₁, -, -, -, -, hne, -⟩ := h 0 (Nat.zero_le _)
      by_contra hκ
      rw [not_nonempty_iff] at hκ
      apply hne
      have hF : F₀ = F₁ := funext fun r => (hκ.false r).elim
      have hG : G₀ = G₁ := funext fun r => (hκ.false r).elim
      rw [hF, hG]
    · rintro ⟨r₀⟩ d hd
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := d)
        (by rwa [Finset.card_univ])
      obtain ⟨hdeg, -⟩ := hsharp_data d S hS
      set q : F[X] := ∏ i ∈ S, (X - C (domain i)) with hq
      refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0,
        Function.update (fun _ => 0) r₀ q, fun _ => 0,
        fun _ => degree_le_of_natDegree_le (by rw [natDegree_zero]; exact Nat.zero_le d), fun _ => degree_le_of_natDegree_le (by rw [natDegree_zero]; exact Nat.zero_le d), ?_, fun _ => degree_le_of_natDegree_le (by rw [natDegree_zero]; exact Nat.zero_le d), ?_, ?_⟩
      · intro r
        by_cases hr : r = r₀
        · rw [hr, Function.update_self]; exact hdeg
        · rw [Function.update_of_ne hr]; exact degree_le_of_natDegree_le (by rw [natDegree_zero]; exact Nat.zero_le d)
      · intro h
        have h1 := congrFun (Prod.mk.inj h).1 r₀
        rw [Function.update_self] at h1
        exact (hq_monic S).ne_zero h1.symm
      · have hset : ReedSolomon.interleavedCommonAgreementSet domain
              (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) ∩
              ReedSolomon.interleavedCommonAgreementSet domain
                (fun _ _ => 0) (fun _ _ => 0)
                (Function.update (fun _ => 0) r₀ q) (fun _ => 0) = S := by
          ext i
          simp only [Finset.mem_inter, ReedSolomon.mem_interleavedCommonAgreementSet,
            eval_zero]
          constructor
          · intro h
            have hr := (h.2 r₀).1
            rw [Function.update_self] at hr
            exact (hq_eval S i).mp hr
          · intro hi
            refine ⟨fun _ => ⟨rfl, rfl⟩, fun r => ⟨?_, rfl⟩⟩
            by_cases hr : r = r₀
            · rw [hr, Function.update_self]
              exact (hq_eval S i).mpr hi
            · rw [Function.update_of_ne hr]; rfl
        rw [hset, hS]
  · -- (5) Interleaved saturation, first coordinate of a row.
    intro d f g F₀ G₀ F₁ G₁ r hF₀ hG₀ hF₁ hG₁ hcard hne
    set I := ReedSolomon.interleavedCommonAgreementSet domain f g F₀ G₀ ∩
      ReedSolomon.interleavedCommonAgreementSet domain f g F₁ G₁ with hI
    set J := ReedSolomon.commonPolynomialAgreementSet domain (f r) (g r) (F₀ r) (G₀ r) ∩
      ReedSolomon.commonPolynomialAgreementSet domain (f r) (g r) (F₁ r) (G₁ r) with hJ
    have hsub : I ⊆ J := by
      intro i hi
      rw [hI, Finset.mem_inter] at hi
      rw [hJ, Finset.mem_inter]
      constructor
      · rw [ReedSolomon.mem_commonPolynomialAgreementSet]
        exact (ReedSolomon.mem_interleavedCommonAgreementSet domain f g F₀ G₀ i).mp hi.1 r
      · rw [ReedSolomon.mem_commonPolynomialAgreementSet]
        exact (ReedSolomon.mem_interleavedCommonAgreementSet domain f g F₁ G₁ i).mp hi.2 r
    have hbound := ReedSolomon.card_inter_commonPolynomialAgreementSet_le domain
      (f r) (g r) (hF₀ r) (hG₀ r) (hF₁ r) (hG₁ r)
      (fun h => hne (Prod.mk.inj h).1)
    have hJI : J = I := (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hbound)).symm
    have hcardJ : #J = d := by rw [hJI]; exact hcard
    have h := heq_first d (f r) (g r) (F₀ r) (G₀ r) (F₁ r) (G₁ r)
      (hF₀ r) (hG₀ r) (hF₁ r) (hG₁ r) hcardJ hne
    rw [← hJ, hJI] at h
    exact h
  · -- (6) Interleaved saturation, second coordinate of a row.
    intro d f g F₀ G₀ F₁ G₁ r hF₀ hG₀ hF₁ hG₁ hcard hne
    set I := ReedSolomon.interleavedCommonAgreementSet domain f g F₀ G₀ ∩
      ReedSolomon.interleavedCommonAgreementSet domain f g F₁ G₁ with hI
    set J := ReedSolomon.commonPolynomialAgreementSet domain (f r) (g r) (F₀ r) (G₀ r) ∩
      ReedSolomon.commonPolynomialAgreementSet domain (f r) (g r) (F₁ r) (G₁ r) with hJ
    have hsub : I ⊆ J := by
      intro i hi
      rw [hI, Finset.mem_inter] at hi
      rw [hJ, Finset.mem_inter]
      constructor
      · rw [ReedSolomon.mem_commonPolynomialAgreementSet]
        exact (ReedSolomon.mem_interleavedCommonAgreementSet domain f g F₀ G₀ i).mp hi.1 r
      · rw [ReedSolomon.mem_commonPolynomialAgreementSet]
        exact (ReedSolomon.mem_interleavedCommonAgreementSet domain f g F₁ G₁ i).mp hi.2 r
    have hbound := ReedSolomon.card_inter_commonPolynomialAgreementSet_le domain
      (f r) (g r) (hF₀ r) (hG₀ r) (hF₁ r) (hG₁ r)
      (fun h => hne (Prod.mk.inj h).2)
    have hJI : J = I := (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hbound)).symm
    have hcardJ : #J = d := by rw [hJI]; exact hcard
    have h := heq_second d (f r) (g r) (F₀ r) (G₀ r) (F₁ r) (G₁ r)
      (hF₀ r) (hG₀ r) (hF₁ r) (hG₁ r) hcardJ hne
    rw [← hJ, hJI] at h
    exact h

#print axioms Contribution.result

end Contribution
