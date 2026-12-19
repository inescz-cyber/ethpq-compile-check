import CompPoly.Univariate.ReedSolomon.GaoCorrectness
import CompPoly.Univariate.ToPoly.Degree
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open CompPoly CompPoly.ReedSolomon Polynomial Finset

namespace Contribution

variable {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]



/-- The zero message encodes to the zero word. -/
private theorem enc_zero (D : Domain F) {k : ℕ} (hk1 : 1 ≤ k) (i : Fin D.n) :
    (encode D (0 : Vector F k)).get i = 0 := by
  have hmsg0 : messagePoly (0 : Vector F k) = 0 := by
    have hdeg : (0 : CPolynomial F).degree < k := by
      rw [CPolynomial.degree_toPoly]
      simp [hk1]
    have h := messagePoly_ofFn_coeff k (0 : CPolynomial F) hdeg
    rw [← h]
    congr 1
    apply Vector.ext
    intro j hj
    rw [Vector.getElem_ofFn, CPolynomial.coeff_zero]
    simp
  rw [encode_get, hmsg0]
  simp [CPolynomial.eval_toPoly]

/-- Distinct codewords are at distance at least `D.n - k + 1`
(minimum-distance lemma, as in merged PR #2304). -/
private theorem encode_dist_ge (D : Domain F) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ D.n) {msg msg' : Vector F k}
    (h : encode D msg ≠ encode D msg') :
    D.n - k + 1 ≤ hammingDist (encode D msg).get (encode D msg').get := by
  set g := ((messagePoly msg : CPolynomial F) : F[X]) -
    ((messagePoly msg' : CPolynomial F) : F[X]) with hg_def
  have hg_ne : g ≠ 0 := by
    intro hg
    apply h
    have hpoly : messagePoly msg = messagePoly msg' := by
      apply CPolynomial.toPolyLinearEquiv.injective
      rw [CPolynomial.toPolyLinearEquiv_apply, CPolynomial.toPolyLinearEquiv_apply]
      exact sub_eq_zero.mp hg
    apply Vector.ext
    intro j hj
    show (encode D msg).get ⟨j, hj⟩ = (encode D msg').get ⟨j, hj⟩
    rw [encode_get, encode_get, hpoly]
  have hg_deg : g.degree < k := by
    refine lt_of_le_of_lt (degree_sub_le _ _) ?_
    rw [max_lt_iff]
    constructor <;> rw [← CPolynomial.degree_toPoly] <;> exact messagePoly_degree_lt _
  have hg_nat : g.natDegree ≤ k - 1 := by
    have hlt : g.natDegree < k := (natDegree_lt_iff_degree_lt hg_ne).mpr hg_deg
    omega
  have hagree : (Finset.univ.filter
      (fun j : Fin D.n => (encode D msg).get j = (encode D msg').get j)).card ≤ k - 1 := by
    refine le_trans (Finset.card_le_card
      (t := Finset.univ.filter (fun j : Fin D.n => eval (D.val[j]) g = 0)) ?_)
      (le_trans ?_ hg_nat)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [encode_get, encode_get, CPolynomial.eval_toPoly, CPolynomial.eval_toPoly] at hj
      show eval (D.val[j]) g = 0
      rw [hg_def, eval_sub, hj, sub_self]
    · exact card_eval_zero_le_natDegree Finset.univ (fun j : Fin D.n => D.val[j])
        D.node_injective.injOn g hg_ne
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin D.n)))
    (p := fun j : Fin D.n => (encode D msg).get j ≠ (encode D msg').get j)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hneg : Finset.univ.filter
        (fun j : Fin D.n => ¬(encode D msg).get j ≠ (encode D msg').get j)
      = Finset.univ.filter
        (fun j : Fin D.n => (encode D msg).get j = (encode D msg').get j) := by
    ext j; simp
  rw [hneg] at hsum
  show D.n - k + 1 ≤ (Finset.univ.filter
    (fun j : Fin D.n => (encode D msg).get j ≠ (encode D msg').get j)).card
  omega

/-- Hamming distance to the zero codeword is the support size. -/
private theorem dist_zero_eq (D : Domain F) {k : ℕ} (hk1 : 1 ≤ k)
    (r : Vector F D.n) :
    hammingDist r.get (encode D (0 : Vector F k)).get
      = (Finset.univ.filter (fun i : Fin D.n => r.get i ≠ 0)).card := by
  show (Finset.univ.filter
    (fun i : Fin D.n => r.get i ≠ (encode D (0 : Vector F k)).get i)).card = _
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [enc_zero D hk1 i]

/-- Structure of a miscorrecting boundary word: if `r` is at distance
`t + 1` from zero and within `t = ⌊(n-k)/2⌋` of a codeword `c`, then the
redundancy is even, the distances are exact, `c` is minimum-weight, and
`r` agrees with `c` on the whole support of `r` (so `r` is `c` with
exactly `t` support positions zeroed). -/
private theorem boundary_structure (D : Domain F) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < D.n) (r : Vector F D.n) (msg : Vector F k)
    (hr : hammingDist r.get (encode D (0 : Vector F k)).get = (D.n - k) / 2 + 1)
    (hclose : hammingDist r.get (encode D msg).get ≤ (D.n - k) / 2) :
    Even (D.n - k) ∧
    hammingDist r.get (encode D msg).get = (D.n - k) / 2 ∧
    hammingDist (encode D (0 : Vector F k)).get (encode D msg).get = D.n - k + 1 ∧
    ∀ i : Fin D.n, r.get i ≠ 0 → (encode D msg).get i = r.get i := by
  set t := (D.n - k) / 2 with ht_def
  have ht2 : 2 * t ≤ D.n - k := Nat.mul_div_le _ _
  have ht2' : D.n - k ≤ 2 * t + 1 := by omega
  have hne : encode D msg ≠ encode D (0 : Vector F k) := by
    intro h
    rw [h] at hclose
    omega
  have hmin := encode_dist_ge D hk1 (le_of_lt hkn)
    (msg := (0 : Vector F k)) (msg' := msg) (fun h => hne h.symm)
  have htri := hammingDist_triangle (encode D (0 : Vector F k)).get r.get
    (encode D msg).get
  rw [hammingDist_comm (encode D (0 : Vector F k)).get r.get, hr] at htri
  have heven : D.n - k = 2 * t := by omega
  refine ⟨⟨t, by omega⟩, by omega, by omega, ?_⟩
  -- Support counting: A = supp r, B = supp c, E = {r ≠ c}; B ⊆ A ∪ E and
  -- the cards force A ∩ E = ∅.
  set A := Finset.univ.filter (fun i : Fin D.n => r.get i ≠ 0) with hA
  set B := Finset.univ.filter (fun i : Fin D.n => (encode D msg).get i ≠ 0) with hB
  set E := Finset.univ.filter
    (fun i : Fin D.n => r.get i ≠ (encode D msg).get i) with hE
  have hAcard : A.card = t + 1 := by
    rw [hA, ← dist_zero_eq D hk1 r, hr]
  have hBcard : B.card = D.n - k + 1 := by
    have h := dist_zero_eq D hk1 (encode D msg)
    rw [hammingDist_comm] at h
    rw [hB, ← h]
    omega
  have hEcard : E.card = t := by
    show (Finset.univ.filter
      (fun i : Fin D.n => r.get i ≠ (encode D msg).get i)).card = t
    have hdist_eq : hammingDist r.get (encode D msg).get = t := by omega
    exact hdist_eq
  have hBsub : B ⊆ A ∪ E := by
    intro i hi
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hri : r.get i = 0
    · apply Finset.mem_union_right
      simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hri]
      exact Ne.symm hi
    · apply Finset.mem_union_left
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hri
  have hunion := Finset.card_union_add_card_inter A E
  have hBunion : B.card ≤ (A ∪ E).card := Finset.card_le_card hBsub
  have hinter : (A ∩ E).card = 0 := by omega
  intro i hi
  by_contra hne_i
  have hiA : i ∈ A := by
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi
  have hiE : i ∈ E := by
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => hne_i h.symm
  have : i ∈ A ∩ E := Finset.mem_inter.mpr ⟨hiA, hiE⟩
  rw [Finset.card_eq_zero] at hinter
  rw [hinter] at this
  simp at this

/-- Nodal factor product over a zero set `Z`. -/
private noncomputable def nodeProd (D : Domain F) (Z : Finset (Fin D.n)) : F[X] :=
  ∏ j ∈ Z, (X - C (D.val[j]))

private theorem nodeProd_monic (D : Domain F) (Z : Finset (Fin D.n)) :
    (nodeProd D Z).Monic :=
  monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)

private theorem nodeProd_natDegree (D : Domain F) (Z : Finset (Fin D.n)) :
    (nodeProd D Z).natDegree = Z.card := by
  rw [nodeProd, natDegree_prod _ _ (fun j _ => X_sub_C_ne_zero _)]
  simp

private theorem nodeProd_eval (D : Domain F) (Z : Finset (Fin D.n)) (i : Fin D.n) :
    (nodeProd D Z).eval (D.val[i]) = ∏ j ∈ Z, (D.val[i] - D.val[j]) := by
  rw [nodeProd, eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp

private theorem nodeProd_eval_ne_zero (D : Domain F) {Z : Finset (Fin D.n)}
    {i : Fin D.n} (hi : i ∉ Z) :
    (nodeProd D Z).eval (D.val[i]) ≠ 0 := by
  rw [nodeProd_eval, Finset.prod_ne_zero_iff]
  intro j hj
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have hnode : D.val[i] ≠ D.val[j] :=
    fun h => hij (D.node_injective h)
  exact sub_ne_zero.mpr hnode

private theorem nodeProd_eval_eq_zero (D : Domain F) {Z : Finset (Fin D.n)}
    {i : Fin D.n} (hi : i ∈ Z) :
    (nodeProd D Z).eval (D.val[i]) = 0 := by
  rw [nodeProd_eval]
  apply Finset.prod_eq_zero hi
  simp

/-- Message whose codeword evaluates a given polynomial `f` of degree `< k`. -/
private noncomputable def msgOf (k : ℕ) (f : F[X]) : Vector F k :=
  Vector.ofFn (fun i : Fin k =>
    (CPolynomial.toPolyLinearEquiv.symm f).coeff i)

private theorem messagePoly_msgOf {k : ℕ} {f : F[X]} (hf : f.degree < k) :
    messagePoly (msgOf k f) = CPolynomial.toPolyLinearEquiv.symm f := by
  apply messagePoly_ofFn_coeff
  rw [CPolynomial.degree_toPoly]
  have h : (CPolynomial.toPolyLinearEquiv.symm f).toPoly = f := by
    rw [← CPolynomial.toPolyLinearEquiv_apply]
    exact LinearEquiv.apply_symm_apply _ _
  rw [h]
  exact hf

private theorem encode_msgOf (D : Domain F) {k : ℕ} {f : F[X]}
    (hf : f.degree < k) (i : Fin D.n) :
    (encode D (msgOf k f)).get i = f.eval (D.val[i]) := by
  rw [encode_get, messagePoly_msgOf hf, CPolynomial.eval_toPoly]
  congr 1
  rw [← CPolynomial.toPolyLinearEquiv_apply]
  exact LinearEquiv.apply_symm_apply _ _

/-- Boundary word built from a zero set `Z`, scalar `α`, kept set `S`:
`α • nodeProd D Z` on `S`, zero elsewhere. -/
private noncomputable def boundaryWord (D : Domain F) (Z : Finset (Fin D.n))
    (α : F) (S : Finset (Fin D.n)) : Vector F D.n :=
  Vector.ofFn (fun i : Fin D.n =>
    if i ∈ S then α * (nodeProd D Z).eval (D.val[i]) else 0)

private theorem boundaryWord_get (D : Domain F) (Z : Finset (Fin D.n))
    (α : F) (S : Finset (Fin D.n)) (i : Fin D.n) :
    (boundaryWord D Z α S).get i
      = if i ∈ S then α * (nodeProd D Z).eval (D.val[i]) else 0 :=
  Vector.getElem_ofFn _

/-- Factorization of a minimum-weight message polynomial over its zero set. -/
private theorem factor_of_zeros (D : Domain F) {k : ℕ} (msg : Vector F k)
    (Z : Finset (Fin D.n)) (hZcard : Z.card = k - 1)
    (hZ : ∀ i : Fin D.n, i ∈ Z ↔ (encode D msg).get i = 0)
    (hf_ne : ((messagePoly msg).toPoly : F[X]) ≠ 0) :
    ∃ α : F, α ≠ 0 ∧ (messagePoly msg).toPoly = C α * nodeProd D Z := by
  set f : F[X] := (messagePoly msg).toPoly with hf_def
  have hdvd : nodeProd D Z ∣ f := by
    rw [nodeProd]
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact pairwise_coprime_X_sub_C D.node_injective hij
    · intro i hi
      rw [dvd_iff_isRoot]
      show f.eval (D.val[i]) = 0
      have hci : (encode D msg).get i = 0 := (hZ i).mp hi
      rw [encode_get, CPolynomial.eval_toPoly] at hci
      exact hci
  obtain ⟨g, hg⟩ := hdvd
  have hg_ne : g ≠ 0 := by
    intro h
    apply hf_ne
    rw [hg, h, mul_zero]
  have hf_deg : f.degree < k := by
    rw [hf_def, ← CPolynomial.degree_toPoly]
    exact messagePoly_degree_lt msg
  have hf_nat : f.natDegree ≤ k - 1 := by
    have hlt : f.natDegree < k := (natDegree_lt_iff_degree_lt hf_ne).mpr hf_deg
    omega
  have hg_nat : g.natDegree = 0 := by
    have h := natDegree_mul (nodeProd_monic D Z).ne_zero hg_ne
    rw [← hg, nodeProd_natDegree, hZcard] at h
    omega
  refine ⟨g.coeff 0, ?_, ?_⟩
  · intro hα
    apply hg_ne
    rw [eq_C_of_natDegree_eq_zero hg_nat, hα, map_zero]
  · calc f = nodeProd D Z * g := hg
      _ = nodeProd D Z * C (g.coeff 0) := by
          congr 1
          exact eq_C_of_natDegree_eq_zero hg_nat
      _ = C (g.coeff 0) * nodeProd D Z := mul_comm _ _

/-- Facts about a parameterized boundary word in even redundancy. -/
private theorem param_facts (D : Domain F) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < D.n)
    {Z : Finset (Fin D.n)} {α : F} {S : Finset (Fin D.n)}
    (hα : α ≠ 0) (hZcard : Z.card = k - 1) (hSsub : S ⊆ Zᶜ)
    (hScard : S.card = (D.n - k) / 2 + 1) (hnk : D.n - k = 2 * ((D.n - k) / 2)) :
    ∃ msg : Vector F k,
      (∀ i : Fin D.n,
        (encode D msg).get i = α * (nodeProd D Z).eval (D.val[i])) ∧
      messagePoly msg = CPolynomial.toPolyLinearEquiv.symm (C α * nodeProd D Z) ∧
      hammingDist (boundaryWord D Z α S).get (encode D (0 : Vector F k)).get
        = (D.n - k) / 2 + 1 ∧
      hammingDist (boundaryWord D Z α S).get (encode D msg).get = (D.n - k) / 2 ∧
      ∀ i : Fin D.n, (boundaryWord D Z α S).get i ≠ 0 ↔ i ∈ S := by
  set t := (D.n - k) / 2 with ht_def
  have hZc_card : Zᶜ.card = D.n - k + 1 := by
    rw [Finset.card_compl, hZcard, Fintype.card_fin]
    omega
  set f : F[X] := C α * nodeProd D Z with hf_def
  have hf_deg : f.degree < k := by
    rw [hf_def, degree_C_mul hα]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [nodeProd_natDegree, hZcard]
    exact_mod_cast (by omega : k - 1 < k)
  refine ⟨msgOf k f, ?_, messagePoly_msgOf hf_deg, ?_, ?_, ?_⟩
  · intro i
    rw [encode_msgOf D hf_deg i, hf_def, eval_mul, eval_C]
  · rw [dist_zero_eq D hk1]
    have hsupp : Finset.univ.filter
        (fun i : Fin D.n => (boundaryWord D Z α S).get i ≠ 0) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [boundaryWord_get]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        constructor
        · intro _; exact hi
        · intro _
          apply mul_ne_zero hα
          apply nodeProd_eval_ne_zero
          intro hiZ
          have hmem := hSsub hi
          rw [Finset.mem_compl] at hmem
          exact hmem hiZ
      · rw [ite_eq_right hi]
        simp [hi]
    rw [hsupp, hScard]
  · show (Finset.univ.filter (fun i : Fin D.n =>
      (boundaryWord D Z α S).get i ≠ (encode D (msgOf k f)).get i)).card = t
    have henc : ∀ i : Fin D.n,
        (encode D (msgOf k f)).get i = α * (nodeProd D Z).eval (D.val[i]) := by
      intro i
      rw [encode_msgOf D hf_deg i, hf_def, eval_mul, eval_C]
    have hset : Finset.univ.filter (fun i : Fin D.n =>
        (boundaryWord D Z α S).get i ≠ (encode D (msgOf k f)).get i) = Zᶜ \ S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_compl]
      rw [boundaryWord_get, henc i]
      by_cases hiS : i ∈ S
      · rw [ite_eq_left hiS]
        simp [hiS]
      · rw [ite_eq_right hiS]
        by_cases hiZ : i ∈ Z
        · rw [nodeProd_eval_eq_zero D hiZ, mul_zero]
          simp [hiS, hiZ]
        · constructor
          · intro _
            exact ⟨hiZ, hiS⟩
          · intro _
            exact Ne.symm (mul_ne_zero hα (nodeProd_eval_ne_zero D hiZ))
    rw [hset, Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hZc_card, hScard]
    omega
  · intro i
    rw [boundaryWord_get]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      constructor
      · intro _; exact hi
      · intro _
        apply mul_ne_zero hα
        apply nodeProd_eval_ne_zero
        intro hiZ
        have hmem := hSsub hi
        rw [Finset.mem_compl] at hmem
        exact hmem hiZ
    · rw [ite_eq_right hi]
      simp [hi]

private instance fintypeVector [Fintype F] {n : ℕ} : Fintype (Vector F n) :=
  Fintype.ofEquiv (Fin n → F)
    { toFun := Vector.ofFn
      invFun := Vector.get
      left_inv := fun f => funext fun i => Vector.getElem_ofFn i.isLt
      right_inv := fun r => by
        apply Vector.ext
        intro i hi
        rw [Vector.getElem_ofFn hi]
        rfl }

private theorem card_filter_ne_zero [Fintype F] :
    (Finset.univ.filter (fun α : F => α ≠ 0)).card = Fintype.card F - 1 := by
  have h : Finset.univ.filter (fun α : F => α ≠ 0) = Finset.univ.erase 0 := by
    ext α
    simp [Finset.mem_erase]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

/-- Exact count of miscorrecting boundary words: words at distance
`⌊(n-k)/2⌋ + 1` from the zero codeword on which `Gao.decode` does not
return `none`. -/
private theorem miscorrect_count [Fintype F] (D : Domain F) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < D.n) :
    (Finset.univ.filter (fun r : Vector F D.n =>
      hammingDist r.get (encode D (0 : Vector F k)).get = (D.n - k) / 2 + 1 ∧
      Gao.decode k D r ≠ none)).card
    = if Even (D.n - k) then
        Nat.choose D.n (D.n - k + 1) * (Fintype.card F - 1) *
          Nat.choose (D.n - k + 1) ((D.n - k) / 2 + 1)
      else 0 := by
  set t := (D.n - k) / 2 with ht_def
  by_cases heven : Even (D.n - k)
  · rw [ite_eq_left heven]
    have hnk : D.n - k = 2 * t := by
      obtain ⟨s, hs⟩ := heven
      omega
    set P := ((Finset.univ : Finset (Fin D.n)).powersetCard (k - 1)).sigma
      (fun Z => (Finset.univ.filter (fun α : F => α ≠ 0)) ×ˢ
        (Zᶜ.powersetCard (t + 1))) with hP
    set M := Finset.univ.filter (fun r : Vector F D.n =>
      hammingDist r.get (encode D (0 : Vector F k)).get = t + 1 ∧
      Gao.decode k D r ≠ none) with hM
    have hmemP : ∀ p : Σ Z : Finset (Fin D.n), F × Finset (Fin D.n), p ∈ P →
        p.1.card = k - 1 ∧ p.2.1 ≠ 0 ∧ p.2.2 ⊆ p.1ᶜ ∧ p.2.2.card = t + 1 := by
      rintro ⟨Z, α, S⟩ hp
      simp only [hP, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨-, hZcard⟩, hα, hSsub, hScard⟩ := hp
      exact ⟨hZcard, hα, hSsub, hScard⟩
    have hcard : P.card = M.card := by
      apply Finset.card_bij (fun p _ => boundaryWord D p.1 p.2.1 p.2.2)
      · -- maps into M
        rintro ⟨Z, α, S⟩ hp
        obtain ⟨hZcard, hα, hSsub, hScard⟩ := hmemP ⟨Z, α, S⟩ hp
        obtain ⟨msg, -, -, hdist0, hdistc, -⟩ :=
          param_facts D hk1 hkn hα hZcard hSsub hScard hnk
        simp only [hM, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hdist0, ?_⟩
        have hdec : Gao.decode k D (boundaryWord D Z α S)
            = some (messagePoly msg) :=
          Gao.decode_eq_some k D _ hkn msg (by rw [hdistc]; omega)
        rw [hdec]
        exact Option.some_ne_none _
      · -- injective on P
        rintro ⟨Z₁, α₁, S₁⟩ hp₁ ⟨Z₂, α₂, S₂⟩ hp₂ heq
        obtain ⟨hZcard₁, hα₁, hSsub₁, hScard₁⟩ := hmemP ⟨Z₁, α₁, S₁⟩ hp₁
        obtain ⟨hZcard₂, hα₂, hSsub₂, hScard₂⟩ := hmemP ⟨Z₂, α₂, S₂⟩ hp₂
        obtain ⟨msg₁, henc₁, hpoly₁, -, hdist₁, hsupp₁⟩ :=
          param_facts D hk1 hkn hα₁ hZcard₁ hSsub₁ hScard₁ hnk
        obtain ⟨msg₂, henc₂, hpoly₂, -, hdist₂, hsupp₂⟩ :=
          param_facts D hk1 hkn hα₂ hZcard₂ hSsub₂ hScard₂ hnk
        have hS : S₁ = S₂ := by
          ext i
          rw [← hsupp₁ i, ← hsupp₂ i, heq]
        have hpoly : messagePoly msg₁ = messagePoly msg₂ := by
          apply Gao.decode_unique k D (boundaryWord D Z₁ α₁ S₁) hkn
          · rw [hdist₁]; omega
          · rw [heq, hdist₂]; omega
        have henc_eq : encode D msg₁ = encode D msg₂ := by
          apply Vector.ext
          intro i hi
          show (encode D msg₁).get ⟨i, hi⟩ = (encode D msg₂).get ⟨i, hi⟩
          rw [encode_get, encode_get, hpoly]
        have hZ : Z₁ = Z₂ := by
          ext i
          have hiff₁ : i ∈ Z₁ ↔ (encode D msg₁).get i = 0 := by
            rw [henc₁ i]
            constructor
            · intro hi
              rw [nodeProd_eval_eq_zero D hi, mul_zero]
            · intro h0
              by_contra hi
              exact mul_ne_zero hα₁ (nodeProd_eval_ne_zero D hi) h0
          have hiff₂ : i ∈ Z₂ ↔ (encode D msg₂).get i = 0 := by
            rw [henc₂ i]
            constructor
            · intro hi
              rw [nodeProd_eval_eq_zero D hi, mul_zero]
            · intro h0
              by_contra hi
              exact mul_ne_zero hα₂ (nodeProd_eval_ne_zero D hi) h0
          rw [hiff₁, hiff₂, henc_eq]
        have hα : α₁ = α₂ := by
          have hf : C α₁ * nodeProd D Z₁ = C α₂ * nodeProd D Z₂ := by
            have h := congrArg CPolynomial.toPolyLinearEquiv
              (hpoly₁.symm.trans (hpoly.trans hpoly₂))
            simpa using h
          rw [hZ] at hf
          have hC : C α₁ = C α₂ :=
            mul_right_cancel₀ (nodeProd_monic D Z₂).ne_zero hf
          exact C_inj.mp hC
        subst hZ
        subst hα
        subst hS
        rfl
      · -- surjective onto M
        intro r hr
        simp only [hM, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        obtain ⟨hrdist, hrdec⟩ := hr
        obtain ⟨msg, hclose⟩ : ∃ msg : Vector F k,
            hammingDist r.get (encode D msg).get ≤ t := by
          by_contra hcon
          push Not at hcon
          apply hrdec
          rw [Gao.decode_eq_none_iff k D r hkn]
          intro msg
          have := hcon msg
          omega
        obtain ⟨-, hdist_eq, hdist0c, hagree⟩ :=
          boundary_structure D hk1 hkn r msg hrdist hclose
        set Z := Finset.univ.filter
          (fun i : Fin D.n => (encode D msg).get i = 0) with hZdef
        set S := Finset.univ.filter (fun i : Fin D.n => r.get i ≠ 0) with hSdef
        have hScard : S.card = t + 1 := by
          rw [hSdef, ← dist_zero_eq D hk1 r, hrdist]
        have hBcard : (Finset.univ.filter
            (fun i : Fin D.n => (encode D msg).get i ≠ 0)).card = D.n - k + 1 := by
          have h := dist_zero_eq D hk1 (encode D msg)
          rw [hammingDist_comm] at h
          rw [← h, hdist0c]
        have hZcard : Z.card = k - 1 := by
          have hcompl : Zᶜ = Finset.univ.filter
              (fun i : Fin D.n => (encode D msg).get i ≠ 0) := by
            ext i
            simp [hZdef]
          have h := Finset.card_compl Z
          rw [hcompl, hBcard, Fintype.card_fin] at h
          omega
        have hSsub : S ⊆ Zᶜ := by
          intro i hi
          simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_compl]
          simp only [hZdef, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          rw [hagree i hi]
          exact hi
        have hf_ne : ((messagePoly msg).toPoly : F[X]) ≠ 0 := by
          intro hf
          have hzero : ∀ i : Fin D.n, (encode D msg).get i = 0 := by
            intro i
            rw [encode_get, CPolynomial.eval_toPoly, hf]
            simp
          rw [Finset.filter_false_of_mem (fun i _ => not_not.mpr (hzero i)),
            Finset.card_empty] at hBcard
          omega
        obtain ⟨α, hα, hfact⟩ := factor_of_zeros D msg Z hZcard
          (fun i => by simp [hZdef]) hf_ne
        refine ⟨⟨Z, α, S⟩, ?_, ?_⟩
        · simp only [hP, Finset.mem_sigma, Finset.mem_powersetCard,
            Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨Finset.subset_univ Z, hZcard⟩, hα, hSsub, hScard⟩
        · apply Vector.ext
          intro i hi
          show (boundaryWord D Z α S).get ⟨i, hi⟩ = r.get ⟨i, hi⟩
          rw [boundaryWord_get]
          by_cases hmem : (⟨i, hi⟩ : Fin D.n) ∈ S
          · rw [ite_eq_left hmem]
            have hri : r.get ⟨i, hi⟩ ≠ 0 := by
              have := hmem
              simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
            rw [← hagree ⟨i, hi⟩ hri, encode_get, CPolynomial.eval_toPoly,
              hfact, eval_mul, eval_C]
          · rw [ite_eq_right hmem]
            by_contra hne
            apply hmem
            simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun h0 => hne h0.symm
    -- Count the parameter space.
    have hPcard : P.card = Nat.choose D.n (D.n - k + 1) * (Fintype.card F - 1) *
        Nat.choose (D.n - k + 1) (t + 1) := by
      rw [hP, Finset.card_sigma]
      have hterm : ∀ Z ∈ (Finset.univ : Finset (Fin D.n)).powersetCard (k - 1),
          ((Finset.univ.filter (fun α : F => α ≠ 0)) ×ˢ
            (Zᶜ.powersetCard (t + 1))).card
          = (Fintype.card F - 1) * Nat.choose (D.n - k + 1) (t + 1) := by
        intro Z hZ
        simp only [Finset.mem_powersetCard, Finset.mem_univ, true_and] at hZ
        rw [Finset.card_product, card_filter_ne_zero, Finset.card_powersetCard]
        congr 2
        rw [Finset.card_compl, hZ.2, Fintype.card_fin]
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hchoose : Nat.choose D.n (k - 1) = Nat.choose D.n (D.n - k + 1) := by
        have h := Nat.choose_symm (n := D.n) (k := k - 1) (by omega)
        have heq : D.n - (k - 1) = D.n - k + 1 := by omega
        rw [heq] at h
        exact h.symm
      rw [hchoose]
      ring
    rw [← hcard, hPcard]
  · rw [ite_eq_right heven, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r - ⟨hrdist, hrdec⟩
    obtain ⟨msg, hclose⟩ : ∃ msg : Vector F k,
        hammingDist r.get (encode D msg).get ≤ t := by
      by_contra hcon
      push Not at hcon
      apply hrdec
      rw [Gao.decode_eq_none_iff k D r hkn]
      intro msg
      have := hcon msg
      omega
    exact heven (boundary_structure D hk1 hkn r msg hrdist hclose).1

/-- Exact count of all boundary words. -/
private theorem total_count [Fintype F] (D : Domain F) {k : ℕ}
    (hk1 : 1 ≤ k) :
    (Finset.univ.filter (fun r : Vector F D.n =>
      hammingDist r.get (encode D (0 : Vector F k)).get
        = (D.n - k) / 2 + 1)).card
    = Nat.choose D.n ((D.n - k) / 2 + 1) * (Fintype.card F - 1) ^ ((D.n - k) / 2 + 1) := by
  set t := (D.n - k) / 2 with ht_def
  set Q := ((Finset.univ : Finset (Fin D.n)).powersetCard (t + 1)).sigma
    (fun S => Fintype.piFinset (fun _ : S =>
      Finset.univ.filter (fun α : F => α ≠ 0))) with hQ
  set B := Finset.univ.filter (fun r : Vector F D.n =>
    hammingDist r.get (encode D (0 : Vector F k)).get = t + 1) with hB
  have hcard : Q.card = B.card := by
    apply Finset.card_bij
      (fun p _ => Vector.ofFn (fun i : Fin D.n =>
        if h : i ∈ p.1 then p.2 ⟨i, h⟩ else 0))
    · rintro ⟨S, v⟩ hp
      simp only [hQ, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.mem_univ, true_and, Fintype.mem_piFinset] at hp
      obtain ⟨⟨-, hScard⟩, hv⟩ := hp
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dist_zero_eq D hk1]
      have hsupp : Finset.univ.filter (fun i : Fin D.n =>
          (Vector.ofFn (fun i : Fin D.n =>
            if h : i ∈ S then v ⟨i, h⟩ else 0)).get i ≠ 0) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show (Vector.ofFn (fun i : Fin D.n =>
          if h : i ∈ S then v ⟨i, h⟩ else 0))[i.val] ≠ 0 ↔ i ∈ S
        rw [Vector.getElem_ofFn i.isLt]
        by_cases hi : i ∈ S
        · rw [dite_eq_left hi]
          constructor
          · intro _; exact hi
          · intro _
            have := hv ⟨i, hi⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this
        · rw [dite_eq_right hi]
          simp [hi]
      rw [hsupp, hScard]
    · rintro ⟨S₁, v₁⟩ hp₁ ⟨S₂, v₂⟩ hp₂ heq
      simp only [hQ, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.mem_univ, true_and, Fintype.mem_piFinset] at hp₁ hp₂
      obtain ⟨⟨-, -⟩, hv₁⟩ := hp₁
      obtain ⟨⟨-, -⟩, hv₂⟩ := hp₂
      have hget : ∀ (S : Finset (Fin D.n)) (v : S → F) (i : Fin D.n),
          (Vector.ofFn (fun i : Fin D.n =>
            if h : i ∈ S then v ⟨i, h⟩ else 0)).get i
          = if h : i ∈ S then v ⟨i, h⟩ else 0 := by
        intro S v i
        show (Vector.ofFn (fun i : Fin D.n =>
          if h : i ∈ S then v ⟨i, h⟩ else 0))[i.val] = _
        rw [Vector.getElem_ofFn i.isLt]
      have hS : S₁ = S₂ := by
        ext i
        by_cases hi₁ : i ∈ S₁
        · by_cases hi₂ : i ∈ S₂
          · simp [hi₁, hi₂]
          · exfalso
            have h1 : v₁ ⟨i, hi₁⟩ ≠ 0 := by
              have := hv₁ ⟨i, hi₁⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
            have h2 := congrArg (fun r : Vector F D.n => r.get i) heq
            rw [hget, hget, dite_eq_left hi₁, dite_eq_right hi₂] at h2
            exact h1 h2
        · by_cases hi₂ : i ∈ S₂
          · exfalso
            have h2 : v₂ ⟨i, hi₂⟩ ≠ 0 := by
              have := hv₂ ⟨i, hi₂⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
            have h1 := congrArg (fun r : Vector F D.n => r.get i) heq
            rw [hget, hget, dite_eq_right hi₁, dite_eq_left hi₂] at h1
            exact h2 h1.symm
          · simp [hi₁, hi₂]
      subst hS
      have hv : v₁ = v₂ := by
        funext ⟨i, hi⟩
        have h := congrArg (fun r : Vector F D.n => r.get i) heq
        rw [hget, hget, dite_eq_left hi, dite_eq_left hi] at h
        exact h
      subst hv
      rfl
    · intro r hr
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      set S := Finset.univ.filter (fun i : Fin D.n => r.get i ≠ 0) with hSdef
      have hScard : S.card = t + 1 := by
        rw [hSdef, ← dist_zero_eq D hk1 r, hr]
      refine ⟨⟨S, fun i : S => r.get i.val⟩, ?_, ?_⟩
      · simp only [hQ, Finset.mem_sigma, Finset.mem_powersetCard,
          Finset.mem_univ, true_and, Fintype.mem_piFinset]
        refine ⟨⟨Finset.subset_univ S, hScard⟩, ?_⟩
        intro ⟨i, hi⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hi
        simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      · apply Vector.ext
        intro i hi
        show (Vector.ofFn (fun j : Fin D.n =>
          if h : j ∈ S then r.get j else 0))[i] = r[i]
        rw [Vector.getElem_ofFn hi]
        by_cases hmem : (⟨i, hi⟩ : Fin D.n) ∈ S
        · rw [dite_eq_left hmem]
          rfl
        · rw [dite_eq_right hmem]
          by_contra hne
          apply hmem
          simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h0 => hne h0.symm
  have hQcard : Q.card
      = Nat.choose D.n (t + 1) * (Fintype.card F - 1) ^ (t + 1) := by
    rw [hQ, Finset.card_sigma]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin D.n)).powersetCard (t + 1),
        (Fintype.piFinset (fun _ : S =>
          Finset.univ.filter (fun α : F => α ≠ 0))).card
        = (Fintype.card F - 1) ^ (t + 1) := by
      intro S hS
      simp only [Finset.mem_powersetCard, Finset.mem_univ, true_and] at hS
      rw [Fintype.card_piFinset]
      simp [card_filter_ne_zero, Finset.prod_const, hS]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← hcard, hQcard]

/-- **Exact census of Gao decoding boundary words**, closing the
limitation of merged PR #2304 ("the boundary word is one explicit witness
family, not a census of all boundary words").

For every field `F`, domain `D` of `n` distinct nodes and `1 ≤ k < n`,
with `t = ⌊(n-k)/2⌋`, every received word `r` at distance exactly `t + 1`
from the zero codeword is classified: `Gao.decode` refuses (`none`) iff
`r` is beyond distance `t` from every codeword; if `r` is within `t` of a
codeword then the redundancy `n - k` is even, the decoder returns exactly
that message, the codeword is minimum-weight (`n - k + 1`), the distance
is exactly `t`, and `r` agrees with the codeword on its whole support
(`r` is the codeword with exactly `t` support positions zeroed). In
particular odd redundancy always refuses. The census counts are exact:
miscorrecting boundary words number
`C(n, n-k+1) * (q-1) * C(n-k+1, t+1)` for even redundancy and `0` for
odd, out of `C(n, t+1) * (q-1)^(t+1)` boundary words in total, the rest
refusing. -/
theorem result [Fintype F] (D : Domain F) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < D.n) :
    (∀ r : Vector F D.n,
      hammingDist r.get (encode D (0 : Vector F k)).get = (D.n - k) / 2 + 1 →
      (Gao.decode k D r = none ↔
        ∀ msg : Vector F k, (D.n - k) / 2 < hammingDist r.get (encode D msg).get) ∧
      (∀ msg : Vector F k,
        hammingDist r.get (encode D msg).get ≤ (D.n - k) / 2 →
        Gao.decode k D r = some (messagePoly msg) ∧
        Even (D.n - k) ∧
        hammingDist r.get (encode D msg).get = (D.n - k) / 2 ∧
        hammingDist (encode D (0 : Vector F k)).get (encode D msg).get
          = D.n - k + 1 ∧
        ∀ i : Fin D.n, r.get i ≠ 0 → (encode D msg).get i = r.get i) ∧
      (Odd (D.n - k) → Gao.decode k D r = none)) ∧
    (Finset.univ.filter (fun r : Vector F D.n =>
      hammingDist r.get (encode D (0 : Vector F k)).get = (D.n - k) / 2 + 1 ∧
      Gao.decode k D r ≠ none)).card
    = (if Even (D.n - k) then
        Nat.choose D.n (D.n - k + 1) * (Fintype.card F - 1) *
          Nat.choose (D.n - k + 1) ((D.n - k) / 2 + 1)
      else 0) ∧
    (Finset.univ.filter (fun r : Vector F D.n =>
      hammingDist r.get (encode D (0 : Vector F k)).get
        = (D.n - k) / 2 + 1)).card
    = Nat.choose D.n ((D.n - k) / 2 + 1) * (Fintype.card F - 1) ^ ((D.n - k) / 2 + 1) ∧
    (Finset.univ.filter (fun r : Vector F D.n =>
      hammingDist r.get (encode D (0 : Vector F k)).get = (D.n - k) / 2 + 1 ∧
      Gao.decode k D r = none)).card
    = Nat.choose D.n ((D.n - k) / 2 + 1) * (Fintype.card F - 1) ^ ((D.n - k) / 2 + 1)
      - (if Even (D.n - k) then
          Nat.choose D.n (D.n - k + 1) * (Fintype.card F - 1) *
            Nat.choose (D.n - k + 1) ((D.n - k) / 2 + 1)
        else 0) := by
  refine ⟨?_, miscorrect_count D hk1 hkn, total_count D hk1, ?_⟩
  · intro r hr
    refine ⟨?_, ?_, ?_⟩
    · rw [Gao.decode_eq_none_iff k D r hkn]
      constructor
      · intro h msg
        have := h msg
        omega
      · intro h msg
        have := h msg
        omega
    · intro msg hclose
      obtain ⟨heven, hdist, hdist0c, hagree⟩ :=
        boundary_structure D hk1 hkn r msg hr hclose
      refine ⟨?_, heven, hdist, hdist0c, hagree⟩
      apply Gao.decode_eq_some k D r hkn msg
      rw [hdist]
      have h := Nat.mul_div_le (D.n - k) 2
      omega
    · intro hodd
      rw [Gao.decode_eq_none_iff k D r hkn]
      intro msg
      by_contra hle
      push Not at hle
      have hclose : hammingDist r.get (encode D msg).get ≤ (D.n - k) / 2 := by
        omega
      obtain ⟨heven, -, -, -⟩ := boundary_structure D hk1 hkn r msg hr hclose
      obtain ⟨a, ha⟩ := heven
      obtain ⟨b, hb⟩ := hodd
      omega
  · -- Refuse count by partitioning the boundary words.
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun r : Vector F D.n =>
        hammingDist r.get (encode D (0 : Vector F k)).get = (D.n - k) / 2 + 1))
      (p := fun r : Vector F D.n => Gao.decode k D r ≠ none)
    have hmisc : (Finset.univ.filter (fun r : Vector F D.n =>
          hammingDist r.get (encode D (0 : Vector F k)).get = (D.n - k) / 2 + 1)).filter
          (fun r : Vector F D.n => Gao.decode k D r ≠ none)
        = Finset.univ.filter (fun r : Vector F D.n =>
          hammingDist r.get (encode D (0 : Vector F k)).get = (D.n - k) / 2 + 1 ∧
          Gao.decode k D r ≠ none) := by
      rw [Finset.filter_filter]
    have href : (Finset.univ.filter (fun r : Vector F D.n =>
          hammingDist r.get (encode D (0 : Vector F k)).get = (D.n - k) / 2 + 1)).filter
          (fun r : Vector F D.n => ¬ Gao.decode k D r ≠ none)
        = Finset.univ.filter (fun r : Vector F D.n =>
          hammingDist r.get (encode D (0 : Vector F k)).get = (D.n - k) / 2 + 1 ∧
          Gao.decode k D r = none) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro r _
      simp
    rw [hmisc, href, miscorrect_count D hk1 hkn, total_count D hk1] at hpart
    omega

end Contribution

open Lean Meta Elab Command in
run_cmd do
  let env ← getEnv
  let rec sz : Expr → Nat
    | .app f a => 7 + sz f + sz a
    | .lam _ t b bi => 10 + (toString bi).length + sz t + sz b
    | .forallE _ t b bi => 11 + (toString bi).length + sz t + sz b
    | .letE _ t v b _ => 9 + sz t + sz v + sz b
    | .const n us => n.toString.length + (if us.isEmpty then 0 else 4 + 2 * us.length)
    | .bvar i => 2 + (toString i).length
    | .sort _ => 7
    | .mdata _ e => sz e
    | .proj n i e => 9 + n.toString.length + (toString i).length + sz e
    | .lit (.natVal n) => (toString n).length
    | .lit (.strVal s) => s.length + 2
    | .fvar _ => 5
    | .mvar _ => 5
  let rec collect : Expr → List (Nat × String)
    | e@(.app f a) => (sz e, (e.getAppFn.constName?.map Name.toString).getD "?") :: (collect f ++ collect a)
    | .lam _ t b _ => collect t ++ collect b
    | .forallE _ t b _ => collect t ++ collect b
    | .letE _ t v b _ => collect t ++ collect v ++ collect b
    | .mdata _ e => collect e
    | .proj _ _ e => collect e
    | _ => []
  for nm in [`Contribution.result, `Contribution.fintypeVector] do
    match env.find? nm with
    | some ci =>
      logInfo m!"CANON {nm} typeApprox={sz ci.type}"
      match ci.value? with
      | some v => logInfo m!"CANON {nm} valueApprox={sz v}"
      | none => logInfo m!"CANON {nm} no value"
      let top := (collect ci.type).toArray.qsort (fun a b => a.1 > b.1)
      for (s, h) in top.extract 0 25 do
        logInfo m!"CANON sub {s} {h}"
    | none => logInfo m!"CANON {nm} missing"

#print axioms Contribution.result
