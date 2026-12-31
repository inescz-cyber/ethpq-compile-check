import VCVio.OracleComp.QueryTracking.Iter

namespace Contribution

open OracleComp OracleSpec

theorem listMapM_queryBoundP_exact_frontier :
    (∀ {ι : Type} [DecidableEq ι] [Fintype ι] {spec : OracleSpec ι}
        [∀ t, Nonempty (spec.Range t)] {α β : Type} (p : ι → Prop)
        [DecidablePred p]
        (f : α → OracleComp spec β) (k : α → ℕ) (xs : List α),
        (∀ x ∈ xs, ∃ z ∈ support (countingOracle.simulate (f x) 0),
          ∑ i ∈ Finset.univ.filter p, z.2 i = k x) →
        (IsQueryBoundP (xs.mapM f) p ((xs.map k).sum) ↔
          ∀ x ∈ xs, IsQueryBoundP (f x) p (k x)) ∧
        ∀ m, IsQueryBoundP (xs.mapM f) p m → (xs.map k).sum ≤ m) ∧
    ∃ (ι : Type) (spec : OracleSpec ι) (p : ι → Prop) (_ : DecidablePred p)
        (f : Bool → OracleComp spec Unit),
      IsQueryBoundP ([true, false].mapM f) p 2 ∧
        ¬ IsQueryBoundP (f true) p 1 ∧ IsQueryBoundP (f false) p 0 ∧
        ¬ IsTotalQueryBound (f true) 2 := by
  -- Counting-oracle paths compose under bind.
  have hbind : ∀ {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} {α β : Type}
      {oa : OracleComp spec α} {ob : α → OracleComp spec β}
      {z₁ : α × QueryCount ι} {z₂ : β × QueryCount ι},
      z₁ ∈ support (countingOracle.simulate oa 0) →
      z₂ ∈ support (countingOracle.simulate (ob z₁.1) 0) →
      (z₂.1, z₁.2 + z₂.2) ∈ support (countingOracle.simulate (oa >>= ob) 0) := by
    intro ι _ spec α β oa ob z₁ z₂ hz₁ hz₂
    have hsim : ∀ {γ : Type} (oc : OracleComp spec γ),
        support (countingOracle.simulate oc 0) =
          support (((simulateQ countingOracle oc).runAdd) :
            OracleComp spec (γ × QueryCount ι)) := by
      intro γ oc
      simp [countingOracle.simulate, Prod.map_def]
    rw [hsim] at hz₁ hz₂ ⊢
    rw [simulateQ_bind, AddWriterT.runAdd_bind, mem_support_bind_iff]
    exact ⟨z₁, hz₁, by
      rw [support_map]
      exact ⟨z₂, hz₂, rfl⟩⟩
  constructor
  · intro ι _ _ spec _ α β p _ f k xs hatt
    -- Combined attaining paths for every sublist.
    have hpath : ∀ ys : List α,
        (∀ x ∈ ys, ∃ z ∈ support (countingOracle.simulate (f x) 0),
          ∑ i ∈ Finset.univ.filter p, z.2 i = k x) →
        ∃ z ∈ support (countingOracle.simulate (ys.mapM f) 0),
          ∑ i ∈ Finset.univ.filter p, z.2 i = (ys.map k).sum := by
      intro ys
      induction ys with
      | nil =>
          intro _
          refine ⟨([], 0), ?_, by simp⟩
          rw [List.mapM_nil]
          exact (countingOracle.mem_support_simulate_pure_iff [] 0 ([], 0)).mpr rfl
      | cons a ys ih =>
          intro hatt'
          obtain ⟨z₁, hz₁, htot₁⟩ := hatt' a (by simp)
          obtain ⟨z₂, hz₂, htot₂⟩ := ih (fun x hx => hatt' x (List.mem_cons_of_mem a hx))
          rw [List.mapM_cons]
          refine ⟨(z₁.1 :: z₂.1, z₁.2 + z₂.2), ?_, ?_⟩
          · have hcont : (z₁.1 :: z₂.1, z₂.2) ∈
                support (countingOracle.simulate
                  ((ys.mapM f) >>= fun zs => pure (z₁.1 :: zs)) 0) := by
              have h := hbind (ob := fun zs => pure (z₁.1 :: zs)) hz₂ (z₂ := (z₁.1 :: z₂.1, (0 : QueryCount ι)))
                ((countingOracle.mem_support_simulate_pure_iff _ 0 _).mpr rfl)
              simpa using h
            have h := hbind (ob := fun y => (ys.mapM f) >>= fun zs => pure (y :: zs)) hz₁ hcont
            simpa [add_assoc] using h
          · simp only [List.map_cons, List.sum_cons, Pi.add_apply,
              Finset.sum_add_distrib, htot₁, htot₂]
    refine ⟨⟨fun hsum => ?_, fun hper => ?_⟩, fun m hm => ?_⟩
    · -- Recovery of each element budget from the sum budget, by induction on the list.
      induction xs with
      | nil => intro x hx; simp at hx
      | cons a xs ih =>
          intro x hx
          rw [List.map_cons, List.sum_cons, List.mapM_cons] at hsum
          obtain ⟨z₁, hz₁, htot₁⟩ := hatt a (by simp)
          have htail : IsQueryBoundP (xs.mapM f) p ((xs.map k).sum) := by
            rw [isQueryBoundP_iff_counting_filter_le]
            intro z₂ hz₂
            have hcont : (z₁.1 :: z₂.1, z₂.2) ∈
                support (countingOracle.simulate
                  ((xs.mapM f) >>= fun zs => pure (z₁.1 :: zs)) 0) := by
              have h := hbind (ob := fun zs => pure (z₁.1 :: zs)) hz₂ (z₂ := (z₁.1 :: z₂.1, (0 : QueryCount ι)))
                ((countingOracle.mem_support_simulate_pure_iff _ 0 _).mpr rfl)
              simpa using h
            have hcomb := hbind (ob := fun y => (xs.mapM f) >>= fun ys => pure (y :: ys))
              hz₁ hcont
            have hle := hsum.counting_bounded hcomb
            simp only [Pi.add_apply, Finset.sum_add_distrib, htot₁] at hle
            omega
          rcases List.mem_cons.mp hx with rfl | hx'
          · -- Head budget: every head path leaves room for the attaining tail.
            rw [isQueryBoundP_iff_counting_filter_le]
            intro z hz
            by_contra hgt
            have hgt : k x < ∑ i ∈ Finset.univ.filter p, z.2 i := Nat.lt_of_not_ge hgt
            obtain ⟨z₂, hz₂, htot₂⟩ := hpath xs
              (fun y hy => hatt y (List.mem_cons_of_mem _ hy))
            have hcont : (z.1 :: z₂.1, z₂.2) ∈
                support (countingOracle.simulate
                  ((xs.mapM f) >>= fun ys => pure (z.1 :: ys)) 0) := by
              have h := hbind (ob := fun ys => pure (z.1 :: ys)) hz₂ (z₂ := (z.1 :: z₂.1, (0 : QueryCount ι)))
                ((countingOracle.mem_support_simulate_pure_iff _ 0 _).mpr rfl)
              simpa using h
            have hcomb := hbind (ob := fun y => (xs.mapM f) >>= fun ys => pure (y :: ys))
              hz hcont
            have hle := hsum.counting_bounded hcomb
            simp only [Pi.add_apply, Finset.sum_add_distrib, htot₂] at hle
            omega
          · exact ih (fun y hy => hatt y (List.mem_cons_of_mem _ hy)) htail x hx'
    · induction xs with
      | nil => trivial
      | cons a xs ih =>
          rw [List.mapM_cons, List.map_cons, List.sum_cons]
          refine isQueryBoundP_bind (hper a (by simp)) fun y _ => ?_
          have hrest := ih (fun x hx => hatt x (List.mem_cons_of_mem a hx))
            (fun x hx => hper x (List.mem_cons_of_mem a hx))
          have hcont : IsQueryBoundP (xs.mapM f >>= fun ys => pure (y :: ys)) p
              ((xs.map k).sum + 0) :=
            isQueryBoundP_bind hrest fun _ _ => trivial
          simpa using hcont
    · obtain ⟨z, hz, htot⟩ := hpath xs hatt
      rw [← htot]
      exact hm.counting_bounded hz
  · -- Sharpness: head makes two `p`-queries and one non-`p` query, tail is free.
    -- The sum `p`-budget `1 + 1` is met although the head alone exceeds its
    -- share, and the head's total query count `3` exceeds the `p`-budget `2`:
    -- predicate budgets ignore non-`p` queries entirely.
    refine ⟨Bool, OracleSpec.ofFn (fun _ : Bool => Bool), (· = true),
      fun b => inferInstance,
      fun b => if b then
        ((liftM ((OracleSpec.ofFn (fun _ : Bool => Bool)).query true) :
            OracleComp (OracleSpec.ofFn (fun _ : Bool => Bool)) Bool) >>=
          fun _ => (liftM ((OracleSpec.ofFn (fun _ : Bool => Bool)).query true) :
            OracleComp (OracleSpec.ofFn (fun _ : Bool => Bool)) Bool) >>=
            fun _ => (liftM ((OracleSpec.ofFn (fun _ : Bool => Bool)).query false) :
              OracleComp (OracleSpec.ofFn (fun _ : Bool => Bool)) Bool) >>=
              fun _ => pure ())
      else pure (), ?_, ?_, trivial, ?_⟩
    · have h2 : IsQueryBoundP
          ((liftM ((OracleSpec.ofFn (fun _ : Bool => Bool)).query true) :
              OracleComp (OracleSpec.ofFn (fun _ : Bool => Bool)) Bool) >>=
            fun _ => (liftM ((OracleSpec.ofFn (fun _ : Bool => Bool)).query true) :
              OracleComp (OracleSpec.ofFn (fun _ : Bool => Bool)) Bool) >>=
              fun _ => (liftM ((OracleSpec.ofFn (fun _ : Bool => Bool)).query false) :
                OracleComp (OracleSpec.ofFn (fun _ : Bool => Bool)) Bool) >>=
                fun _ => pure ()) (· = true) 2 := by
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr (by norm_num), fun _ => ?_⟩
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr (by norm_num), fun _ => ?_⟩
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by decide), fun _ => trivial⟩
      have h := isQueryBoundP_listMapM
        (p := (· = true))
        (f := fun b : Bool => if b then
          ((liftM ((OracleSpec.ofFn (fun _ : Bool => Bool)).query true) :
              OracleComp (OracleSpec.ofFn (fun _ : Bool => Bool)) Bool) >>=
            fun _ => (liftM ((OracleSpec.ofFn (fun _ : Bool => Bool)).query true) :
              OracleComp (OracleSpec.ofFn (fun _ : Bool => Bool)) Bool) >>=
              fun _ => (liftM ((OracleSpec.ofFn (fun _ : Bool => Bool)).query false) :
                OracleComp (OracleSpec.ofFn (fun _ : Bool => Bool)) Bool) >>=
                fun _ => pure ())
        else pure ())
        (k := fun b : Bool => if b then 2 else 0)
        (fun b => by cases b with | false => trivial | true => simpa using h2)
        [true, false]
      simpa using h
    · intro h1
      simp only [ite_true] at h1
      rw [isQueryBoundP_query_bind_iff] at h1
      have h0 := h1.2 false
      rw [isQueryBoundP_query_bind_iff] at h0
      exact h0.1.elim (fun hne => hne rfl) (by norm_num)
    · intro h2
      simp only [ite_true] at h2
      rw [isTotalQueryBound_query_bind_iff] at h2
      have h1 := h2.2 false
      rw [isTotalQueryBound_query_bind_iff] at h1
      have h0 := h1.2 false
      rw [isTotalQueryBound_query_bind_iff] at h0
      omega

end Contribution

#print axioms Contribution.listMapM_queryBoundP_exact_frontier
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
#canon_size Contribution.listMapM_queryBoundP_exact_frontier
