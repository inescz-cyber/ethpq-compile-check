import VCVio.CryptoFoundations.MerkleTree.Instability
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/- Exact fibre-constant Merkle flip: depth/|Y| in general, 1/|Y| iff
1<=depth<=t for injective addresses, strict colliding witness. -/
namespace Contribution
open ENNReal OracleSpec OracleComp BinaryTree InductiveMerkleTree
  MerkleTreeExtractability MerkleTreeExtractor Function
universe u
variable {Query Y : Type} {Address : Type u}
private def Fibre (m : NodeQueryModel Query Address Y)
    (d : (Query →ₒ Y).QueryCache) : Prop :=
  ∀ q₁ q₂ : Query, ∀ y : Y, d q₁ = some y → d q₂ = some y →
    m.view.address q₁ = m.view.address q₂ →
    m.view.input q₁ = m.view.input q₂
variable [DecidableEq Address] [DecidableEq Y]
private def Source (m : NodeQueryModel Query Address Y) {s : Skeleton}
    (k : SkeletonInternalIndex s → Address) (l r : Y)
    (i : SkeletonLeafIndex s) (w : List.Vector Y i.depth) :
    Set (Query →ₒ Y).QueryCache :=
  {d | Fibre m d ∧ ∃ g, LogRepresentsCache g d ∧
    OpeningDisagrees m k g l r i w}
variable {m : NodeQueryModel Query Address Y} {s : Skeleton}
  {k : SkeletonInternalIndex s → Address} {i : SkeletonLeafIndex s}
  {d : (Query →ₒ Y).QueryCache} {g : (Query →ₒ Y).QueryLog}
  {l r : Y} {w : List.Vector Y i.depth}
omit [DecidableEq Address] in
private theorem sub_inj {sl sr : Skeleton}
    (k : SkeletonInternalIndex (.internal sl sr) → Address)
    (hinj : Injective k) :
    Injective (fun p : SkeletonInternalIndex sl => k (.ofLeft p)) ∧
    Injective (fun p : SkeletonInternalIndex sr => k (.ofRight p)) :=
  ⟨fun _ _ h => by injection hinj h, fun _ _ h => by injection hinj h⟩
omit [DecidableEq Address] in
private theorem root_notMem {sl sr : Skeleton}
    (k : SkeletonInternalIndex (.internal sl sr) → Address)
    (hinj : Injective k) :
    k .ofInternal ∉
      Set.range (fun p : SkeletonInternalIndex sl => k (.ofLeft p)) ∧
    k .ofInternal ∉
      Set.range (fun p : SkeletonInternalIndex sr => k (.ofRight p)) :=
  ⟨fun ⟨p, hp⟩ => (by cases hinj hp), fun ⟨p, hp⟩ => (by cases hinj hp)⟩
omit [DecidableEq Address] [DecidableEq Y] in
private theorem pair_eq_of_fibre (hf : Fibre m d)
    {a : Address} {p p' : Y × Y} {y : Y}
    (h : d (m.mkQuery a p) = some y)
    (h' : d (m.mkQuery a p') = some y) : p = p' := by
  have h2 := hf _ _ _ h h' (by rw [m.address_mkQuery, m.address_mkQuery])
  rwa [m.input_mkQuery, m.input_mkQuery] at h2
variable [DecidableEq Query]
omit [DecidableEq Address] [DecidableEq Y] in
private theorem chain_of_chain_cacheQuery {x : Query} {u : Y}
    (hx : m.view.address x ∉ Set.range k)
    (h : ChainInCache m k (d.cacheQuery x u) l r i w) :
    ChainInCache m k d l r i w := by
  induction i generalizing r with
  | ofLeaf => exact h
  | @ofLeft sl sr i ih =>
    obtain ⟨a, he, hr⟩ := h
    have hne : m.mkQuery (k .ofInternal) (a, w.head) ≠ x := by
      rintro rfl
      exact hx ⟨_, (m.address_mkQuery _ _).symm⟩
    refine ⟨a, ?_, ih ?_ hr⟩
    · rwa [QueryCache.cacheQuery_of_ne _ _ hne] at he
    · rintro ⟨p, hp⟩
      exact hx ⟨.ofLeft p, hp⟩
  | @ofRight sl sr i ih =>
    obtain ⟨a, he, hr⟩ := h
    have hne : m.mkQuery (k .ofInternal) (w.head, a) ≠ x := by
      rintro rfl
      exact hx ⟨_, (m.address_mkQuery _ _).symm⟩
    refine ⟨a, ?_, ih ?_ hr⟩
    · rwa [QueryCache.cacheQuery_of_ne _ _ hne] at he
    · rintro ⟨p, hp⟩
      exact hx ⟨.ofRight p, hp⟩
omit [DecidableEq Query] in
private theorem children_of_fibre (hlog : LogRepresentsCache g d)
    (hf : Fibre m d) {a : Address} {q : Query}
    (hqaddr : m.view.address q = a) (hq : d q = some r) :
    children m.view g a r =
      some (m.view.input q) := by
  cases hfind : g.find?
      (fun e => m.view.address e.1 == a && e.2 == r) with
  | none =>
    obtain ⟨e, hentry, h1, h2⟩ := hlog.2 q r hq
    have hnone := List.find?_eq_none.mp hfind e hentry
    rw [h1, h2] at hnone
    simp [hqaddr] at hnone
  | some e =>
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hecache : d e.1 = some r := by
      have hmem := hlog.1 e (List.mem_of_find?_eq_some hfind)
      rwa [hpred.2] at hmem
    have hinput : m.view.input e.1 = m.view.input q :=
      hf e.1 q r hecache hq (by rw [hpred.1, hqaddr])
    simp [children, hfind, hinput]
omit [DecidableEq Query] in
private theorem tree_agree_of_chain_fibre
    (hlog : LogRepresentsCache g d) (hf : Fibre m d)
    (hch : ChainInCache m k d l r i w) :
    (tree m.view s k g r).get
        i.toNodeIndex = some l ∧
      (generateProof (tree m.view s k g r)
        i).toList = w.toList.map some := by
  induction i generalizing r with
  | ofLeaf =>
    refine ⟨congrArg some hch.symm, ?_⟩
    obtain ⟨l, hl⟩ := w
    cases l with
    | nil => rfl
    | cons _ _ => exact (Nat.succ_ne_zero _ hl).elim
  | @ofLeft sl sr i ih =>
    obtain ⟨a, he, hr⟩ := hch
    have hch : children m.view g
        (k .ofInternal) r = some (a, w.head) := by
      have h := children_of_fibre hlog hf
        (m.address_mkQuery _ _) he
      rwa [m.input_mkQuery] at h
    obtain ⟨hget, hpw⟩ := ih hr
    rw [extractor_tree_internal_of_children_eq_some m sl sr k
      g r a w.head hch]
    refine ⟨by simpa [SkeletonLeafIndex.toNodeIndex, FullData.get] using hget, ?_⟩
    have hsib : (tree m.view sr
        (fun p => k (.ofRight p)) g w.head).getRootValue =
        some w.head :=
      treeAt_getRootValue m.view sr _ g w.head
    have hplist : w.toList = w.head :: w.tail.toList := by
      rw [← w.cons_head_tail]; rfl
    rw [hplist, List.map_cons]
    simp [generateProof, hsib, hpw]
  | @ofRight sl sr i ih =>
    obtain ⟨a, he, hr⟩ := hch
    have hch : children m.view g
        (k .ofInternal) r = some (w.head, a) := by
      have h := children_of_fibre hlog hf
        (m.address_mkQuery _ _) he
      rwa [m.input_mkQuery] at h
    obtain ⟨hget, hpw⟩ := ih hr
    rw [extractor_tree_internal_of_children_eq_some m sl sr k
      g r w.head a hch]
    refine ⟨by simpa [SkeletonLeafIndex.toNodeIndex, FullData.get] using hget, ?_⟩
    have hsib : (tree m.view sl
        (fun p => k (.ofLeft p)) g w.head).getRootValue =
        some w.head :=
      treeAt_getRootValue m.view sl _ g w.head
    have hplist : w.toList = w.head :: w.tail.toList := by
      rw [← w.cons_head_tail]; rfl
    rw [hplist, List.map_cons]
    simp [generateProof, hsib, hpw]
omit [DecidableEq Query] in
private theorem not_chain_of_mem_source (hc : d ∈ Source m k l r i w) :
    ¬ChainInCache m k d l r i w := by
  obtain ⟨hf, g, hlog, hd⟩ := hc
  intro hch
  obtain ⟨hget, hpw⟩ :=
    tree_agree_of_chain_fibre hlog hf hch
  rcases hd with h | h
  · exact h hget.symm
  · exact h hpw.symm
omit [DecidableEq Address] [DecidableEq Y] in
private theorem answer_unique (hinj : Injective k) (hf : Fibre m d)
    {x : Query}
    (hnot : ¬ChainInCache m k d l r i w)
    {u₁ u₂ : Y}
    (h₁ : ChainInCache m k (d.cacheQuery x u₁) l r i w)
    (h₂ : ChainInCache m k (d.cacheQuery x u₂) l r i w) :
    u₁ = u₂ := by
  induction i generalizing r with
  | ofLeaf => exact absurd h₁ hnot
  | @ofLeft sl sr i ih =>
    obtain ⟨a₁, he₁, hr₁⟩ := h₁
    obtain ⟨a₂, he₂, hr₂⟩ := h₂
    have hxr : ∀ a, m.mkQuery (k .ofInternal) (a, w.head) = x →
        m.view.address x ∉
          Set.range (fun p : SkeletonInternalIndex sl => k (.ofLeft p)) := by
      rintro a rfl
      rw [m.address_mkQuery]
      exact (root_notMem k hinj).1
    by_cases hq₁ : m.mkQuery (k .ofInternal) (a₁, w.head) = x
    · rw [hq₁, QueryCache.cacheQuery_self] at he₁
      by_cases hq₂ : m.mkQuery (k .ofInternal) (a₂, w.head) = x
      · rw [hq₂, QueryCache.cacheQuery_self] at he₂
        exact (Option.some.inj he₁).trans (Option.some.inj he₂).symm
      · exfalso
        rw [QueryCache.cacheQuery_of_ne _ _ hq₂] at he₂
        exact hnot ⟨a₂, he₂, chain_of_chain_cacheQuery (hxr a₁ hq₁) hr₂⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hq₁] at he₁
      by_cases hq₂ : m.mkQuery (k .ofInternal) (a₂, w.head) = x
      · exfalso
        exact hnot ⟨a₁, he₁, chain_of_chain_cacheQuery (hxr a₂ hq₂) hr₁⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ hq₂] at he₂
        have ha : a₁ = a₂ :=
          (Prod.mk.inj (pair_eq_of_fibre hf he₁ he₂)).1
        subst ha
        exact ih ((sub_inj k hinj).1)
          (fun hc => hnot ⟨a₁, he₁, hc⟩) hr₁ hr₂
  | @ofRight sl sr i ih =>
    obtain ⟨a₁, he₁, hr₁⟩ := h₁
    obtain ⟨a₂, he₂, hr₂⟩ := h₂
    have hxr : ∀ a, m.mkQuery (k .ofInternal) (w.head, a) = x →
        m.view.address x ∉
          Set.range (fun p : SkeletonInternalIndex sr => k (.ofRight p)) := by
      rintro a rfl
      rw [m.address_mkQuery]
      exact (root_notMem k hinj).2
    by_cases hq₁ : m.mkQuery (k .ofInternal) (w.head, a₁) = x
    · rw [hq₁, QueryCache.cacheQuery_self] at he₁
      by_cases hq₂ : m.mkQuery (k .ofInternal) (w.head, a₂) = x
      · rw [hq₂, QueryCache.cacheQuery_self] at he₂
        exact (Option.some.inj he₁).trans (Option.some.inj he₂).symm
      · exfalso
        rw [QueryCache.cacheQuery_of_ne _ _ hq₂] at he₂
        exact hnot ⟨a₂, he₂, chain_of_chain_cacheQuery (hxr a₁ hq₁) hr₂⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hq₁] at he₁
      by_cases hq₂ : m.mkQuery (k .ofInternal) (w.head, a₂) = x
      · exfalso
        exact hnot ⟨a₁, he₁, chain_of_chain_cacheQuery (hxr a₂ hq₂) hr₁⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ hq₂] at he₂
        have ha : a₁ = a₂ :=
          (Prod.mk.inj (pair_eq_of_fibre hf he₁ he₂)).2
        subst ha
        exact ih ((sub_inj k hinj).2)
          (fun hc => hnot ⟨a₁, he₁, hc⟩) hr₁ hr₂
omit [DecidableEq Address] in
private theorem card_complete_le (hf : Fibre m d) {x : Query}
    (hnot : ¬ChainInCache m k d l r i w)
    (S : Finset Y)
    (hS : ∀ u ∈ S, ChainInCache m k (d.cacheQuery x u)
      l r i w) :
    S.card ≤ i.depth := by
  classical
  induction i generalizing r S with
  | ofLeaf =>
    exact (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem
      fun u hu => hnot (hS u hu))).le
  | @ofLeft sl sr i ih =>
    show S.card ≤ i.depth + 1
    by_cases hex : ∃ a,
        d (m.mkQuery (k .ofInternal) (a, w.head)) = some r
    · obtain ⟨a, ha⟩ := hex
      have hsub : ∀ v ∈ S.erase r,
          ChainInCache m (fun p => k (.ofLeft p))
            (d.cacheQuery x v) l a i w.tail := by
        intro v hv
        obtain ⟨hvr, hvS⟩ := Finset.mem_erase.mp hv
        obtain ⟨a', he, hr⟩ := hS v hvS
        by_cases hq : m.mkQuery (k .ofInternal) (a', w.head) = x
        · rw [hq, QueryCache.cacheQuery_self] at he
          exact absurd (Option.some.inj he) hvr
        · rw [QueryCache.cacheQuery_of_ne _ _ hq] at he
          have haa : a' = a := (Prod.mk.inj (pair_eq_of_fibre hf he ha)).1
          exact haa ▸ hr
      have h1 := ih (fun hc => hnot ⟨a, ha, hc⟩) (S.erase r) hsub
      have h2 := Finset.pred_card_le_card_erase (s := S) (a := r)
      omega
    · have hle : S.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun v hv z hz => ?_
        have key : ∀ v ∈ S, v = r := by
          intro v hv
          obtain ⟨a', he, _⟩ := hS v hv
          by_cases hq : m.mkQuery (k .ofInternal) (a', w.head) = x
          · rw [hq, QueryCache.cacheQuery_self] at he
            exact Option.some.inj he
          · rw [QueryCache.cacheQuery_of_ne _ _ hq] at he
            exact absurd ⟨a', he⟩ hex
        rw [key v hv, key z hz]
      omega
  | @ofRight sl sr i ih =>
    show S.card ≤ i.depth + 1
    by_cases hex : ∃ a,
        d (m.mkQuery (k .ofInternal) (w.head, a)) = some r
    · obtain ⟨a, ha⟩ := hex
      have hsub : ∀ v ∈ S.erase r,
          ChainInCache m (fun p => k (.ofRight p))
            (d.cacheQuery x v) l a i w.tail := by
        intro v hv
        obtain ⟨hvr, hvS⟩ := Finset.mem_erase.mp hv
        obtain ⟨a', he, hr⟩ := hS v hvS
        by_cases hq : m.mkQuery (k .ofInternal) (w.head, a') = x
        · rw [hq, QueryCache.cacheQuery_self] at he
          exact absurd (Option.some.inj he) hvr
        · rw [QueryCache.cacheQuery_of_ne _ _ hq] at he
          have haa : a' = a := (Prod.mk.inj (pair_eq_of_fibre hf he ha)).2
          exact haa ▸ hr
      have h1 := ih (fun hc => hnot ⟨a, ha, hc⟩) (S.erase r) hsub
      have h2 := Finset.pred_card_le_card_erase (s := S) (a := r)
      omega
    · have hle : S.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun v hv z hz => ?_
        have key : ∀ v ∈ S, v = r := by
          intro v hv
          obtain ⟨a', he, _⟩ := hS v hv
          by_cases hq : m.mkQuery (k .ofInternal) (w.head, a') = x
          · rw [hq, QueryCache.cacheQuery_self] at he
            exact Option.some.inj he
          · rw [QueryCache.cacheQuery_of_ne _ _ hq] at he
            exact absurd ⟨a', he⟩ hex
        rw [key v hv, key z hz]
      omega
omit [DecidableEq Address] [DecidableEq Y] in
private theorem exists_chain_queries (hinj : Injective k)
    (h : ChainInCache m k d l r i w) :
    ∃ F : Finset Query, F.card = i.depth ∧
      ∀ q ∈ F, (d q).isSome ∧ m.view.address q ∈ Set.range k := by
  induction i generalizing r with
  | ofLeaf => exact ⟨∅, rfl, by simp⟩
  | @ofLeft sl sr i ih =>
    obtain ⟨a, he, hr⟩ := h
    obtain ⟨F, hF, hFq⟩ := ih ((sub_inj k hinj).1) hr
    have hnot : m.mkQuery (k .ofInternal) (a, w.head) ∉ F := by
      intro hm
      have hmem := (hFq _ hm).2
      rw [m.address_mkQuery] at hmem
      exact (root_notMem k hinj).1 hmem
    refine ⟨insert (m.mkQuery (k .ofInternal) (a, w.head)) F,
      ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot, hF]; rfl
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨by rw [he]; rfl, ⟨_, (m.address_mkQuery _ _).symm⟩⟩
      · obtain ⟨h1, p, hp⟩ := hFq q hq
        exact ⟨h1, ⟨_, hp⟩⟩
  | @ofRight sl sr i ih =>
    obtain ⟨a, he, hr⟩ := h
    obtain ⟨F, hF, hFq⟩ := ih ((sub_inj k hinj).2) hr
    have hnot : m.mkQuery (k .ofInternal) (w.head, a) ∉ F := by
      intro hm
      have hmem := (hFq _ hm).2
      rw [m.address_mkQuery] at hmem
      exact (root_notMem k hinj).2 hmem
    refine ⟨insert (m.mkQuery (k .ofInternal) (w.head, a)) F,
      ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot, hF]; rfl
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨by rw [he]; rfl, ⟨_, (m.address_mkQuery _ _).symm⟩⟩
      · obtain ⟨h1, p, hp⟩ := hFq q hq
        exact ⟨h1, ⟨_, hp⟩⟩
omit [DecidableEq Address] [DecidableEq Y] in
private theorem add_entry_fibre {q₀ : Query} {A : Set Address}
    (hf : Fibre m d)
    (haddr : ∀ q v, d q = some v → m.view.address q ∈ A)
    (hq₀ : m.view.address q₀ ∉ A) (hnone : d q₀ = none) :
    Fibre m (d.cacheQuery q₀ r) ∧
      (∀ q v, d.cacheQuery q₀ r q = some v →
        m.view.address q ∈ insert (m.view.address q₀) A) ∧
      (d.cacheQuery q₀ r).toSet.encard = d.toSet.encard + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro q₁ q₂ y h₁ h₂ haddress
    by_cases e₁ : q₁ = q₀ <;> by_cases e₂ : q₂ = q₀
    · rw [e₁, e₂]
    · exfalso
      rw [QueryCache.cacheQuery_of_ne _ _ e₂] at h₂
      apply hq₀
      rw [e₁] at haddress
      rw [haddress]
      exact haddr q₂ y h₂
    · exfalso
      rw [QueryCache.cacheQuery_of_ne _ _ e₁] at h₁
      apply hq₀
      rw [e₂] at haddress
      rw [← haddress]
      exact haddr q₁ y h₁
    · rw [QueryCache.cacheQuery_of_ne _ _ e₁] at h₁
      rw [QueryCache.cacheQuery_of_ne _ _ e₂] at h₂
      exact hf q₁ q₂ y h₁ h₂ haddress
  · intro q v hv
    by_cases e : q = q₀
    · subst e
      exact Or.inl rfl
    · rw [QueryCache.cacheQuery_of_ne _ _ e] at hv
      exact Or.inr (haddr q v hv)
  · rw [QueryCache.toSet_cacheQuery _ _ _ hnone,
      Set.encard_insert_of_notMem (by simp [hnone])]
omit [DecidableEq Address] [DecidableEq Y] in
private theorem exists_chain_cache (hinj : Injective k)
    (h0 : i.depth = 0 → l = r) :
    ∃ d : (Query →ₒ Y).QueryCache,
      ChainInCache m k d l r i w ∧
      Fibre m d ∧
      (∀ q v, d q = some v → m.view.address q ∈ Set.range k) ∧
      d.toSet.encard = i.depth := by
  induction i generalizing r with
  | ofLeaf =>
    refine ⟨∅, h0 rfl, ?_, ?_, by simp⟩
    · intro _ _ _ h
      simp at h
    · intro q v h
      simp at h
  | @ofLeft sl sr i ih =>
    obtain ⟨d, hc, hf, haddr, hcard⟩ := ih
      (k := fun p => k (.ofLeft p)) (w := w.tail) (r := l)
      ((sub_inj k hinj).1) (fun _ => rfl)
    set q₀ := m.mkQuery (k .ofInternal) (l, w.head) with hq₀
    have hq₀none : d q₀ = none := by
      rcases hcq₀ : d q₀ with _ | v
      · rfl
      · exfalso
        have hmem := haddr q₀ v hcq₀
        rw [hq₀, m.address_mkQuery] at hmem
        exact (root_notMem k hinj).1 hmem
    obtain ⟨hf', haddr', hcard'⟩ := add_entry_fibre hf haddr
      (A := Set.range (fun p : SkeletonInternalIndex sl => k (.ofLeft p)))
      (by rw [hq₀, m.address_mkQuery]
          exact (root_notMem k hinj).1) hq₀none
    refine ⟨d.cacheQuery q₀ r,
      ⟨l, QueryCache.cacheQuery_self _ _ _,
        chainInCache_mono m _ i (QueryCache.le_cacheQuery _ hq₀none) hc⟩,
      hf', ?_, ?_⟩
    · intro q v hv
      rcases haddr' q v hv with h | ⟨p, hp⟩
      · exact ⟨.ofInternal, by rw [h, hq₀, m.address_mkQuery]⟩
      · exact ⟨.ofLeft p, hp⟩
    · rw [hcard', hcard]
      norm_cast
  | @ofRight sl sr i ih =>
    obtain ⟨d, hc, hf, haddr, hcard⟩ := ih
      (k := fun p => k (.ofRight p)) (w := w.tail) (r := l)
      ((sub_inj k hinj).2) (fun _ => rfl)
    set q₀ := m.mkQuery (k .ofInternal) (w.head, l) with hq₀
    have hq₀none : d q₀ = none := by
      rcases hcq₀ : d q₀ with _ | v
      · rfl
      · exfalso
        have hmem := haddr q₀ v hcq₀
        rw [hq₀, m.address_mkQuery] at hmem
        exact (root_notMem k hinj).2 hmem
    obtain ⟨hf', haddr', hcard'⟩ := add_entry_fibre hf haddr
      (A := Set.range (fun p : SkeletonInternalIndex sr => k (.ofRight p)))
      (by rw [hq₀, m.address_mkQuery]
          exact (root_notMem k hinj).2) hq₀none
    refine ⟨d.cacheQuery q₀ r,
      ⟨l, QueryCache.cacheQuery_self _ _ _,
        chainInCache_mono m _ i (QueryCache.le_cacheQuery _ hq₀none) hc⟩,
      hf', ?_, ?_⟩
    · intro q v hv
      rcases haddr' q v hv with h | ⟨p, hp⟩
      · exact ⟨.ofInternal, by rw [h, hq₀, m.address_mkQuery]⟩
      · exact ⟨.ofRight p, hp⟩
    · rw [hcard', hcard]
      norm_cast
omit [DecidableEq Query] in
private theorem disagrees_of_no_root_entry {sl sr : Skeleton}
    (k : SkeletonInternalIndex (.internal sl sr) → Address)
    (i : SkeletonLeafIndex (.internal sl sr))
    (w : List.Vector Y i.depth)
    (h : ∀ e ∈ g, m.view.address e.1 ≠ k .ofInternal) :
    OpeningDisagrees m k g l r i w := by
  left
  have hfind : g.find?
      (fun e => m.view.address e.1 == k .ofInternal && e.2 == r)
      = none :=
    List.find?_eq_none.mpr fun e he => by simp [h e he]
  have hch : children m.view g
      (k .ofInternal) r = none := by
    unfold children
    rw [hfind]
  cases i with
  | ofLeft i =>
    have hget : (tree m.view _ k g r).get
        (SkeletonLeafIndex.ofLeft (right := sr) i).toNodeIndex = none := by
      simp only [tree, treeAt,
        treeWith, hch, SkeletonLeafIndex.toNodeIndex,
        FullData.get_internal_ofLeft]
      exact populateDown_none_get_eq_none (fun _ => (none, none)) rfl _
    rw [hget]
    exact Option.some_ne_none _
  | ofRight i =>
    have hget : (tree m.view _ k g r).get
        (SkeletonLeafIndex.ofRight (left := sl) i).toNodeIndex = none := by
      simp only [tree, treeAt,
        treeWith, hch, SkeletonLeafIndex.toNodeIndex,
        FullData.get_internal_ofRight]
      exact populateDown_none_get_eq_none (fun _ => (none, none)) rfl _
    rw [hget]
    exact Option.some_ne_none _
variable [Fintype Y] [UniformAnswerMeasure (Query →ₒ Y)]
private theorem flip_le_of_card (t n : ℕ)
    (hcard : ∀ d ∈ Source m k l r i w,
      ∀ x, d x = none →
        (@Finset.filter Y (fun u : Y =>
          d.cacheQuery x u ∈
            acceptingCaches m k l r i w)
          (Classical.decPred _) Finset.univ).card ≤ n) :
    QueryCache.flip (Source m k l r i w)
        (acceptingCaches m k l r i w) t ≤
      (n : ℝ≥0∞) / Fintype.card Y := by
  refine QueryCache.flip_le_iff.mpr fun d hc _ x hx => ?_
  classical
  rw [QueryCache.updateProb_eq_card_div]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast hcard d hc x hx
private theorem flip_le_depth (t : ℕ) :
    QueryCache.flip (Source m k l r i w)
        (acceptingCaches m k l r i w) t ≤
      (i.depth : ℝ≥0∞) / Fintype.card Y :=
  flip_le_of_card t i.depth
    fun d hc x _ => card_complete_le hc.1
      (not_chain_of_mem_source hc)
      (@Finset.filter Y (fun u : Y =>
        d.cacheQuery x u ∈ acceptingCaches m k l r i w)
        (Classical.decPred _) Finset.univ)
      fun u hu => (Finset.mem_filter.mp hu).2
private theorem flip_le_one (hinj : Injective k) (t : ℕ) :
    QueryCache.flip (Source m k l r i w)
        (acceptingCaches m k l r i w) t ≤
      1 / (Fintype.card Y : ℝ≥0∞) := by
  have h : QueryCache.flip (Source m k l r i w)
        (acceptingCaches m k l r i w) t ≤
      ((1 : ℕ) : ℝ≥0∞) / Fintype.card Y :=
    flip_le_of_card t 1
      fun d hc x _ => Finset.card_le_one.mpr fun u hu v hv =>
        answer_unique hinj hc.1
          (not_chain_of_mem_source hc)
          (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  simpa only [Nat.cast_one] using h
private theorem one_div_le_flip (hinj : Injective k) (t : ℕ)
    (h1 : 1 ≤ i.depth) (ht : i.depth ≤ t) :
    1 / (Fintype.card Y : ℝ≥0∞) ≤
      QueryCache.flip (Source m k l r i w)
        (acceptingCaches m k l r i w) t := by
  classical
  cases i with
  | ofLeaf => exact absurd h1 (by simp [SkeletonLeafIndex.depth])
  | @ofLeft sl sr i =>
    have hd : (SkeletonLeafIndex.ofLeft (right := sr) i).depth = i.depth + 1 := rfl
    rw [hd] at ht
    obtain ⟨d, hc, hf, haddr, hcard⟩ := exists_chain_cache (m := m) (l := l)
      (k := fun p => k (.ofLeft p)) (i := i) (w := w.tail) (r := l)
      ((sub_inj k hinj).1) (fun _ => rfl)
    set x := m.mkQuery (k .ofInternal) (l, w.head) with hxdef
    have hra : ∀ q v, d q = some v →
        m.view.address q ≠ k .ofInternal := by
      intro q v hv heq
      have hmem := haddr q v hv
      rw [heq] at hmem
      exact (root_notMem k hinj).1 hmem
    have hx : d x = none := by
      rcases hcx : d x with _ | v
      · rfl
      · exact absurd (by rw [hxdef, m.address_mkQuery]) (hra x v hcx)
    obtain ⟨g, hlog⟩ := exists_logRepresentsCache_of_finite
      (Set.finite_of_encard_eq_coe hcard)
    have hmem : d ∈ Source m k l r (.ofLeft i) w :=
      ⟨hf, g, hlog, disagrees_of_no_root_entry k (.ofLeft i) w
        fun e he => hra e.1 e.2 (hlog.1 e he)⟩
    have hlt : d.toSet.encard < t := by
      rw [hcard]
      exact_mod_cast (show i.depth < t by omega)
    refine le_trans ?_ (QueryCache.updateProb_le_flip hmem hlt hx)
    rw [QueryCache.updateProb_eq_card_div]
    refine ENNReal.div_le_div_right ?_ _
    have hrm : r ∈ Finset.univ.filter (fun u : Y =>
        d.cacheQuery x u ∈
          acceptingCaches m k l r (.ofLeft i) w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨l, QueryCache.cacheQuery_self _ _ _,
          chainInCache_mono m _ i (QueryCache.le_cacheQuery _ hx) hc⟩⟩
    have hpos := Finset.card_pos.mpr ⟨_, hrm⟩
    exact_mod_cast Nat.succ_le_of_lt hpos
  | @ofRight sl sr i =>
    have hd : (SkeletonLeafIndex.ofRight (left := sl) i).depth = i.depth + 1 := rfl
    rw [hd] at ht
    obtain ⟨d, hc, hf, haddr, hcard⟩ := exists_chain_cache (m := m) (l := l)
      (k := fun p => k (.ofRight p)) (i := i) (w := w.tail) (r := l)
      ((sub_inj k hinj).2) (fun _ => rfl)
    set x := m.mkQuery (k .ofInternal) (w.head, l) with hxdef
    have hra : ∀ q v, d q = some v →
        m.view.address q ≠ k .ofInternal := by
      intro q v hv heq
      have hmem := haddr q v hv
      rw [heq] at hmem
      exact (root_notMem k hinj).2 hmem
    have hx : d x = none := by
      rcases hcx : d x with _ | v
      · rfl
      · exact absurd (by rw [hxdef, m.address_mkQuery]) (hra x v hcx)
    obtain ⟨g, hlog⟩ := exists_logRepresentsCache_of_finite
      (Set.finite_of_encard_eq_coe hcard)
    have hmem : d ∈ Source m k l r (.ofRight i) w :=
      ⟨hf, g, hlog, disagrees_of_no_root_entry k (.ofRight i) w
        fun e he => hra e.1 e.2 (hlog.1 e he)⟩
    have hlt : d.toSet.encard < t := by
      rw [hcard]
      exact_mod_cast (show i.depth < t by omega)
    refine le_trans ?_ (QueryCache.updateProb_le_flip hmem hlt hx)
    rw [QueryCache.updateProb_eq_card_div]
    refine ENNReal.div_le_div_right ?_ _
    have hrm : r ∈ Finset.univ.filter (fun u : Y =>
        d.cacheQuery x u ∈
          acceptingCaches m k l r (.ofRight i) w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨l, QueryCache.cacheQuery_self _ _ _,
          chainInCache_mono m _ i (QueryCache.le_cacheQuery _ hx) hc⟩⟩
    have hpos := Finset.card_pos.mpr ⟨_, hrm⟩
    exact_mod_cast Nat.succ_le_of_lt hpos
private theorem flip_eq_zero (hinj : Injective k) (t : ℕ)
    (h : ¬(1 ≤ i.depth ∧ i.depth ≤ t)) :
    QueryCache.flip (Source m k l r i w)
        (acceptingCaches m k l r i w) t = 0 := by
  refine le_antisymm (QueryCache.flip_le_iff.mpr fun d hc hct x hx => ?_) zero_le
  classical
  rw [QueryCache.updateProb_eq_card_div]
  have hempty : (Finset.univ.filter fun u : Y =>
      d.cacheQuery x u ∈ acceptingCaches m k l r i w)
      = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun u hu => h ?_
    have hu' : ChainInCache m k (d.cacheQuery x u)
        l r i w := (Finset.mem_filter.mp hu).2
    have hdepth1 : 1 ≤ i.depth := by
      have h1 := card_complete_le hc.1
        (not_chain_of_mem_source hc) {u}
        fun v hv => (Finset.mem_singleton.mp hv) ▸ hu'
      rwa [Finset.card_singleton] at h1
    obtain ⟨F, hF, hFq⟩ := exists_chain_queries hinj hu'
    have hG : ∀ q ∈ F.erase x, (d q).isSome := by
      intro q hq
      obtain ⟨hqx, hqF⟩ := Finset.mem_erase.mp hq
      have hsome := (hFq q hqF).1
      rwa [QueryCache.cacheQuery_of_ne _ _ hqx] at hsome
    have hcard : i.depth - 1 ≤ (F.erase x).card := by
      have h2 := Finset.pred_card_le_card_erase (s := F) (a := x)
      omega
    have hsub : ((F.erase x : Finset Query) : Set Query) ⊆
        Sigma.fst '' d.toSet := by
      intro q hq
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hG q hq)
      exact ⟨⟨q, v⟩, hv, rfl⟩
    have hle : ((i.depth - 1 : ℕ) : ℕ∞) ≤ d.toSet.encard :=
      calc ((i.depth - 1 : ℕ) : ℕ∞) ≤ ((F.erase x).card : ℕ∞) := by
            exact_mod_cast hcard
        _ = ((F.erase x : Finset Query) : Set Query).encard :=
            (Set.encard_coe_eq_coe_finsetCard _).symm
        _ ≤ (Sigma.fst '' d.toSet).encard := Set.encard_le_encard hsub
        _ ≤ d.toSet.encard := Set.encard_image_le _ _
    have hlt : ((i.depth - 1 : ℕ) : ℕ∞) < t := lt_of_le_of_lt hle hct
    have h5 : i.depth - 1 < t := by exact_mod_cast hlt
    exact ⟨hdepth1, by omega⟩
  rw [hempty]
  simp
/-- Exact fibre flip; see header. -/
theorem result :
    (∀ (Query Address Y : Type) [DecidableEq Query] [DecidableEq Address]
        [DecidableEq Y] [Fintype Y] [Nonempty Y]
        [UniformAnswerMeasure (Query →ₒ Y)]
        (m : NodeQueryModel Query Address Y) {s : Skeleton}
        (k : SkeletonInternalIndex s → Address)
        (l r : Y) (i : SkeletonLeafIndex s)
        (w : List.Vector Y i.depth) (t : ℕ),
      QueryCache.flip
          {d | (∀ q₁ q₂ : Query, ∀ y : Y,
              d q₁ = some y → d q₂ = some y →
              m.view.address q₁ = m.view.address q₂ →
              m.view.input q₁ = m.view.input q₂) ∧
            ∃ g, LogRepresentsCache g d ∧
              OpeningDisagrees m k g l r i w}
          (acceptingCaches m k l r i w) t ≤
        (i.depth : ℝ≥0∞) / Fintype.card Y ∧
      (Function.Injective k →
        QueryCache.flip
            {d | (∀ q₁ q₂ : Query, ∀ y : Y,
                d q₁ = some y → d q₂ = some y →
                m.view.address q₁ = m.view.address q₂ →
                m.view.input q₁ = m.view.input q₂) ∧
              ∃ g, LogRepresentsCache g d ∧
                OpeningDisagrees m k g l r i w}
            (acceptingCaches m k l r i w) t =
          if 1 ≤ i.depth ∧ i.depth ≤ t then
            1 / (Fintype.card Y : ℝ≥0∞) else 0)) ∧
    ∃ (m : NodeQueryModel ((Bool × Bool) × Bool) Unit Bool)
      (k : SkeletonInternalIndex (.internal .leaf .leaf) → Unit)
      (l r : Bool)
      (w : List.Vector Bool
        (SkeletonLeafIndex.ofLeft (right := .leaf) .ofLeaf).depth)
      (d : (((Bool × Bool) × Bool) →ₒ Bool).QueryCache)
      (g : (((Bool × Bool) × Bool) →ₒ Bool).QueryLog),
      (∀ q₁ q₂ : (Bool × Bool) × Bool, ∀ y : Bool,
          d q₁ = some y → d q₂ = some y →
          m.view.address q₁ = m.view.address q₂ →
          m.view.input q₁ = m.view.input q₂) ∧
      CacheHasCollision d ∧
      LogRepresentsCache g d ∧
      OpeningDisagrees m k g l r
        (.ofLeft .ofLeaf) w ∧
      d ∉ nonExtractingCaches m k l r
        (.ofLeft .ofLeaf) w := by
  refine ⟨?_, ?_⟩
  · intro Query Address Y _ _ _ _ _ _ m s k l r i w t
    refine ⟨flip_le_depth t, fun hinj => ?_⟩
    split_ifs with h
    · exact le_antisymm (flip_le_one hinj t)
        (one_div_le_flip hinj t h.1 h.2)
    · exact flip_eq_zero hinj t h
  · refine ⟨⟨⟨fun _ => (), fun q => q.1⟩, fun _ p => (p, false),
        fun _ _ => rfl, fun _ _ => rfl⟩,
      fun _ => (), false, true, ⟨[false], rfl⟩,
      ⟨fun q => if q = ((true, false), false) ∨ q = ((true, false), true)
        then some true else none⟩,
      [⟨((true, false), false), true⟩, ⟨((true, false), true), true⟩],
      ?_, ?_, ?_, ?_, ?_⟩
    · intro q₁ q₂ y h₁ h₂ _
      have key : ∀ q : (Bool × Bool) × Bool,
          (if q = ((true, false), false) ∨ q = ((true, false), true)
            then some true else none) = some y → q.1 = (true, false) := by
        intro q hq
        split_ifs at hq with h
        rcases h with rfl | rfl <;> rfl
      show q₁.1 = q₂.1
      rw [key q₁ h₁, key q₂ h₂]
    · exact ⟨((true, false), false), ((true, false), true), true, true,
        by decide, by simp, by simp, HEq.rfl⟩
    · constructor
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp
      · intro q v hv
        change (if q = ((true, false), false) ∨
            q = ((true, false), true)
          then some true else none) = some v at hv
        split_ifs at hv with h
        · obtain rfl : v = true := Option.some.inj hv.symm
          rcases h with rfl | rfl
          · exact ⟨⟨((true, false), false), true⟩, by simp, rfl, rfl⟩
          · exact ⟨⟨((true, false), true), true⟩, by simp, rfl, rfl⟩
        · simp at hv
    · unfold OpeningDisagrees
      decide
    · intro h
      exact h.1 ⟨((true, false), false), ((true, false), true), true, true,
        by decide, by simp, by simp, HEq.rfl⟩
end Contribution
#print axioms Contribution.result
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
