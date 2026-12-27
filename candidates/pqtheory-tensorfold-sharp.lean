import ArkLib.Data.CodingTheory.ProximityGenerator.BinaryTensorFoldAgreement

namespace Contribution

open Finset TensorMCA

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {E : Finset F}

/-- The zero code on the coordinate set `E` has a full-set level witness with
exceptional count `|E|` at agreement threshold `1`: at each coordinate the
binary line fold of a family can vanish without both children vanishing for
at most one challenge. -/
private theorem zeroCode_levelWitness :
    FullSetLevelWitness (⊥ : ModuleCode E F F) 1 E.card := by
  classical
  intro β _ u₀ u₁
  let P : F → E → Prop := fun r i =>
    (∀ b, binaryLineFold r (u₀ b) (u₁ b) i = 0) ∧
      ¬ ∀ b, u₀ b i = 0 ∧ u₁ b i = 0
  refine ⟨Finset.univ.filter fun r => ∃ i, P r i, ?_, ?_⟩
  · -- Each coordinate contributes at most one bad challenge.
    have hsub : (Finset.univ.filter fun r => ∃ i, P r i) ⊆
        Finset.univ.biUnion fun i => Finset.univ.filter fun r => P r i := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨i, hi⟩ := hr
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hi⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_biUnion_le).trans ?_
    have hone : ∀ i : E, (Finset.univ.filter fun r => P r i).card ≤ 1 := by
      intro i
      rw [Finset.card_le_one]
      intro r hr r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
      by_contra hne
      apply hr.2
      intro b
      have h1 := hr.1 b
      have h2 := hr'.1 b
      simp only [binaryLineFold, smul_eq_mul] at h1 h2
      -- (1-r) x + r y = 0 and (1-r') x + r' y = 0 with r ≠ r' force x = y = 0.
      have hxy : u₀ b i = u₁ b i := by
        have hsub' : (r' - r) * (u₀ b i - u₁ b i) = 0 := by
          linear_combination h1 - h2
        rcases mul_eq_zero.mp hsub' with h | h
        · exact absurd (sub_eq_zero.mp h).symm hne
        · exact sub_eq_zero.mp h
      constructor
      · have : u₀ b i = 0 := by
          have h3 : u₀ b i = 0 := by
            have := h1
            rw [← hxy] at this
            have : ((1 - r) + r) * u₀ b i = 0 := by linear_combination this
            simpa using this
          exact h3
        exact this
      · rw [← hxy]
        have := h1
        rw [← hxy] at this
        have h3 : ((1 - r) + r) * u₀ b i = 0 := by linear_combination this
        simpa using h3
    calc ∑ i : E, (Finset.univ.filter fun r => P r i).card
        ≤ ∑ _i : E, 1 := Finset.sum_le_sum fun i _ => hone i
      _ = E.card := by simp
  · intro r hr c hc hagree
    have hc0 : ∀ b, c b = 0 := fun b => by simpa using hc b
    refine ⟨fun _ => 0, fun _ => 0, fun _ => Submodule.zero_mem _,
      fun _ => Submodule.zero_mem _, ?_, ?_⟩
    · intro b
      ext i
      rw [hc0 b]
      simp [binaryLineFold]
    · ext i
      simp only [mem_familyAgreementSet, Finset.mem_inter]
      constructor
      · intro hfold
        by_contra hnot
        apply hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨i, ?_, ?_⟩
        · intro b
          have := hfold b
          rw [hc0 b] at this
          simpa using this.symm
        · intro hall
          apply hnot
          constructor
          · intro b; exact (hall b).1.symm
          · intro b; exact (hall b).2.symm
      · rintro ⟨h0, h1⟩ b
        rw [hc0 b]
        simp [binaryLineFold, (h0 b).symm, (h1 b).symm]

/-- Fold of a product leaf family with coefficient family `c`: the folded
word at coordinate `s` is `c b s * ∏ j, (r j - s)`. -/
private theorem fold_product :
    ∀ {β : Type} [Fintype β] (c : β → E → F) (h : ℕ) (r : Fin h → F)
      (u : β → (Fin h → Bool) → E → F),
      (∀ b leaf s, u b leaf s =
        c b s * ∏ j, (if leaf j then 1 - (s : F) else -(s : F))) →
      ∀ b s, binaryTensorFold r (u b) s = c b s * ∏ j, (r j - (s : F)) := by
  intro β _ c h
  induction h generalizing β c with
  | zero =>
      intro r u hu b s
      simp only [binaryTensorFold]
      rw [hu b _ s]
      simp
  | succ h ih =>
      intro r u hu b s
      have hchild : ∀ bit : Bool,
          binaryTensorFold (Fin.tail r) (fun leaf => u b (Fin.cons bit leaf)) s =
            (c b s * (if bit then 1 - (s : F) else -(s : F))) *
              ∏ j, (Fin.tail r j - (s : F)) := by
        intro bit
        exact ih (fun b' s' => c b' s' * (if bit then 1 - (s' : F) else -(s' : F)))
          (Fin.tail r) (fun b' leaf => u b' (Fin.cons bit leaf))
          (fun b' leaf s' => by
            rw [hu b' (Fin.cons bit leaf) s', Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            ring) b s
      have h0 := hchild false
      have h1 := hchild true
      simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
      show binaryLineFold (r 0) _ _ s = _
      simp only [binaryLineFold, smul_eq_mul]
      rw [h0, h1, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.tail]
      ring

/-- The levelwise good event for a product leaf family whose coefficient
family is somewhere nonzero at every coordinate holds exactly when no
challenge lies in `E`.  At a good tail the chosen exceptional set is forced
to contain `E` (decomposition fails at every `r 0 = s ∈ E`), and its card
bound then forces it to equal `E`. -/
private theorem good_iff :
    ∀ {β : Type} [Fintype β] (c : β → E → F),
      (∀ s : E, ∃ b, c b s ≠ 0) →
      ∀ (h : ℕ) (r : Fin h → F) (u : β → (Fin h → Bool) → E → F),
      (∀ b leaf s, u b leaf s =
        c b s * ∏ j, (if leaf j then 1 - (s : F) else -(s : F))) →
      (TensorFoldFamilyGood (zeroCode_levelWitness (E := E)) r u ↔
        ∀ j, r j ∉ E) := by
  intro β _ c hc h
  induction h generalizing β c with
  | zero =>
      intro r u hu
      constructor
      · intro _ j; exact Fin.elim0 j
      · intro _
        exact trivial
  | succ h ih =>
      intro r u hu
      -- Child coefficient family and its nonvanishing invariant.
      let c' : β × Bool → E → F := fun p s =>
        c p.1 s * (if p.2 then 1 - (s : F) else -(s : F))
      have hc' : ∀ s : E, ∃ p : β × Bool, c' p s ≠ 0 := by
        intro s
        obtain ⟨b, hb⟩ := hc s
        by_cases hs : (s : F) = 0
        · exact ⟨(b, true), by simp [c', hb, hs]⟩
        · exact ⟨(b, false), by simp [c', hb, hs]⟩
      have hu' : ∀ (p : β × Bool) (leaf : Fin h → Bool) (s : E),
          (fun p leaf => if p.2 then u p.1 (Fin.cons true leaf)
            else u p.1 (Fin.cons false leaf)) p leaf s =
          c' p s * ∏ j, (if leaf j then 1 - (s : F) else -(s : F)) := by
        intro p leaf s
        cases hp : p.2 with
        | false =>
            simp only [hp, Bool.false_eq_true, if_false]
            rw [hu p.1 (Fin.cons false leaf) s, Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false]
            simp [c', hp]
            ring
        | true =>
            simp only [hp, if_true]
            rw [hu p.1 (Fin.cons true leaf) s, Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, if_true]
            simp [c', hp]
            ring
      have htail := ih (β := β × Bool) c' hc' (Fin.tail r)
        (fun (p : β × Bool) leaf => if p.2 then u p.1 (Fin.cons true leaf)
          else u p.1 (Fin.cons false leaf)) hu'
      -- Child folded words at the root.
      have hw : ∀ bit : Bool, ∀ b s,
          binaryTensorFold (Fin.tail r)
              (fun leaf => u b (Fin.cons bit leaf)) s =
            (c b s * (if bit then 1 - (s : F) else -(s : F))) *
              ∏ j, (Fin.tail r j - (s : F)) := by
        intro bit b s
        exact fold_product (fun b' s' =>
            c b' s' * (if bit then 1 - (s' : F) else -(s' : F)))
          h (Fin.tail r) (fun b' leaf => u b' (Fin.cons bit leaf))
          (fun b' leaf s' => by
            rw [hu b' (Fin.cons bit leaf) s', Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            ring) b s
      have hgood_unfold :
          TensorFoldFamilyGood (zeroCode_levelWitness (E := E)) r u ↔
            r 0 ∉ levelExceptional (zeroCode_levelWitness (E := E))
              (fun b => binaryTensorFold (Fin.tail r)
                (fun leaf => u b (Fin.cons false leaf)))
              (fun b => binaryTensorFold (Fin.tail r)
                (fun leaf => u b (Fin.cons true leaf))) ∧
            TensorFoldFamilyGood (zeroCode_levelWitness (E := E))
              (Fin.tail r)
              (fun (p : β × Bool) leaf => if p.2 then u p.1 (Fin.cons true leaf)
                else u p.1 (Fin.cons false leaf)) := by
        constructor
        · intro hg
          exact hg
        · intro hg
          exact hg
      rw [hgood_unfold, htail]
      by_cases htailgood : ∀ j, Fin.tail r j ∉ E
      · -- Good tail: the exceptional set equals `E`.
        have hP : ∀ s : E, (∏ j, (Fin.tail r j - (s : F))) ≠ 0 := by
          intro s
          apply Finset.prod_ne_zero_iff.mpr
          intro j _
          have hj := htailgood j
          intro hzero
          apply hj
          have : Fin.tail r j = (s : F) := sub_eq_zero.mp hzero
          rw [this]
          exact s.2
        have hEsub : E ⊆ levelExceptional (zeroCode_levelWitness (E := E))
            (fun b => binaryTensorFold (Fin.tail r)
              (fun leaf => u b (Fin.cons false leaf)))
            (fun b => binaryTensorFold (Fin.tail r)
              (fun leaf => u b (Fin.cons true leaf))) := by
          intro s0 hs0
          by_contra hnot
          have hagree : 1 ≤ (familyAgreementSet (fun _ : β => (0 : E → F))
              (fun b => binaryLineFold s0
                (binaryTensorFold (Fin.tail r)
                  (fun leaf => u b (Fin.cons false leaf)))
                (binaryTensorFold (Fin.tail r)
                  (fun leaf => u b (Fin.cons true leaf))))).card := by
            refine Finset.one_le_card.mpr ⟨⟨s0, hs0⟩, ?_⟩
            rw [mem_familyAgreementSet]
            intro b
            have e0 := hw false b ⟨s0, hs0⟩
            have e1 := hw true b ⟨s0, hs0⟩
            simp only [Bool.false_eq_true, if_false, if_true] at e0 e1
            simp only [binaryLineFold, smul_eq_mul, Pi.zero_apply]
            rw [e0, e1]
            ring
          -- Decomposition at challenge `s0` for the zero family.
          obtain ⟨c₀, c₁, hc₀, hc₁, -, hset⟩ :=
            levelExceptional_good (zeroCode_levelWitness (E := E))
              (fun b => binaryTensorFold (Fin.tail r)
                (fun leaf => u b (Fin.cons false leaf)))
              (fun b => binaryTensorFold (Fin.tail r)
                (fun leaf => u b (Fin.cons true leaf)))
              hnot (c := fun _ => 0) (fun _ => Submodule.zero_mem _) hagree
          -- both child agreement sets, contradicting nonvanishing.
          have hmem : (⟨s0, hs0⟩ : E) ∈
              familyAgreementSet (fun _ : β => (0 : E → F))
                (fun b => binaryLineFold s0
                  (binaryTensorFold (Fin.tail r)
                    (fun leaf => u b (Fin.cons false leaf)))
                  (binaryTensorFold (Fin.tail r)
                    (fun leaf => u b (Fin.cons true leaf)))) := by
            rw [mem_familyAgreementSet]
            intro b
            have e0 := hw false b ⟨s0, hs0⟩
            have e1 := hw true b ⟨s0, hs0⟩
            simp only [Bool.false_eq_true, if_false, if_true] at e0 e1
            simp only [binaryLineFold, smul_eq_mul, Pi.zero_apply]
            rw [e0, e1]
            ring
          rw [hset] at hmem
          obtain ⟨hmem0, hmem1⟩ := Finset.mem_inter.mp hmem
          rw [mem_familyAgreementSet] at hmem0
          obtain ⟨b, hb⟩ := hc ⟨s0, hs0⟩
          have e0 := hw false b ⟨s0, hs0⟩
          have e1 := hw true b ⟨s0, hs0⟩
          simp only [Bool.false_eq_true, if_false, if_true] at e0 e1
          have hz0 : (0 : F) =
              (c b ⟨s0, hs0⟩ * (-s0)) *
                ∏ j, (Fin.tail r j - s0) := by
            have hc₀0 : c₀ b = 0 := by simpa using hc₀ b
            have := hmem0 b
            rw [hc₀0] at this
            simpa [e0] using this
          have hz1 : (0 : F) =
              (c b ⟨s0, hs0⟩ * (1 - s0)) *
                ∏ j, (Fin.tail r j - s0) := by
            rw [mem_familyAgreementSet] at hmem1
            have hc₁0 : c₁ b = 0 := by simpa using hc₁ b
            have := hmem1 b
            rw [hc₁0] at this
            simpa [e1] using this
          have hP' := hP ⟨s0, hs0⟩
          have hs00 : s0 = 0 := by
            rcases mul_eq_zero.mp hz0.symm with h | h
            · rcases mul_eq_zero.mp h with h | h
              · exact absurd h hb
              · simpa using h.symm
            · exact absurd h hP'
          have hs01 : s0 = 1 := by
            rcases mul_eq_zero.mp hz1.symm with h | h
            · rcases mul_eq_zero.mp h with h | h
              · exact absurd h hb
              · have : (1 : F) - s0 = 0 := h
                exact (sub_eq_zero.mp this).symm
            · exact absurd h hP'
          rw [hs00] at hs01
          exact zero_ne_one hs01
        have hexc : levelExceptional (zeroCode_levelWitness (E := E))
            (fun b => binaryTensorFold (Fin.tail r)
              (fun leaf => u b (Fin.cons false leaf)))
            (fun b => binaryTensorFold (Fin.tail r)
              (fun leaf => u b (Fin.cons true leaf))) = E :=
          (Finset.eq_of_subset_of_card_le hEsub
            (levelExceptional_card_le _ _ _)).symm
        constructor
        · rintro ⟨hroot, -⟩ j
          rw [hexc] at hroot
          by_cases hj : j = 0
          · subst hj; exact hroot
          · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
            exact htailgood j'
        · intro hall
          refine ⟨?_, htailgood⟩
          rw [hexc]
          exact hall 0
      · constructor
        · rintro ⟨-, htail'⟩
          exact absurd htail' htailgood
        · intro hall
          exfalso
          apply htailgood
          intro j
          exact hall j.succ

/-- Sharpness of the shared-level binary tensor fold exceptional bound
`q ^ h - (q - e) ^ h`: for every finite field `F`, every exceptional set
`E ⊆ F` and every height `h`, the zero code on the coordinate set `E` with
the product leaf family `u leaf s = ∏ j, (if leaf j then 1 - s else -s)`
has bad challenge tuples exactly those meeting `E`, hence exactly
`|F| ^ h - (|F| - |E|) ^ h` of them. -/
theorem result (E : Finset F) (h : ℕ) :
    ∃ (hlevel : FullSetLevelWitness (⊥ : ModuleCode E F F) 1 E.card)
      (u : (Fin h → Bool) → E → F),
      tensorFoldBad hlevel u =
          Finset.univ.filter (fun r => ∃ j, r j ∈ E) ∧
        (tensorFoldBad hlevel u).card + (Fintype.card F - E.card) ^ h =
          (Fintype.card F) ^ h := by
  classical
  refine ⟨zeroCode_levelWitness (E := E), fun (leaf : Fin h → Bool) (s : E) =>
    ∏ j, (if leaf j then 1 - (s : F) else -(s : F)), ?_, ?_⟩
  · ext r
    have hgood := good_iff (E := E) (β := Unit) (fun (_ : Unit) (_ : E) => (1 : F))
      (fun s => ⟨(), one_ne_zero⟩) h r
      (fun _ leaf s => ∏ j, (if leaf j then 1 - (s : F) else -(s : F)))
      (fun b leaf s => by simp)
    simp only [tensorFoldBad, tensorFoldFamilyBad, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [hgood]
    push_neg
    rfl
  · have hbad : tensorFoldBad (zeroCode_levelWitness (E := E))
        (fun (leaf : Fin h → Bool) (s : E) =>
          ∏ j, (if leaf j then 1 - (s : F) else -(s : F))) =
        Finset.univ.filter (fun r : Fin h → F => ∃ j, r j ∈ E) := by
      ext r
      have hgood := good_iff (E := E) (β := Unit) (fun (_ : Unit) (_ : E) => (1 : F))
        (fun s => ⟨(), one_ne_zero⟩) h r
        (fun _ leaf s => ∏ j, (if leaf j then 1 - (s : F) else -(s : F)))
        (fun b leaf s => by simp)
      simp only [tensorFoldBad, tensorFoldFamilyBad, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [hgood]
      push_neg
      rfl
    rw [hbad]
    have hsplit : (Finset.univ.filter
          (fun r : Fin h → F => ∃ j, r j ∈ E)).card +
        (Finset.univ.filter
          (fun r : Fin h → F => ¬ ∃ j, r j ∈ E)).card =
        (Finset.univ : Finset (Fin h → F)).card :=
      Finset.card_filter_add_card_filter_not _
    have hgoodcard : (Finset.univ.filter
        (fun r : Fin h → F => ¬ ∃ j, r j ∈ E)).card =
        (Fintype.card F - E.card) ^ h := by
      have hpi : Finset.univ.filter (fun r : Fin h → F => ¬ ∃ j, r j ∈ E) =
          Fintype.piFinset (fun _ : Fin h => Eᶜ) := by
        ext r
        simp [Fintype.mem_piFinset]
      rw [hpi, Fintype.card_piFinset]
      simp [Finset.card_compl]
    have htotal : (Finset.univ : Finset (Fin h → F)).card =
        (Fintype.card F) ^ h := by simp
    omega

end Contribution

namespace MeasureAux
open Lean
def renderLevel : Level → String
  | .zero => "0"
  | .succ l => "(succ " ++ renderLevel l ++ ")"
  | .max a b => "(max " ++ renderLevel a ++ " " ++ renderLevel b ++ ")"
  | .imax a b => "(imax " ++ renderLevel a ++ " " ++ renderLevel b ++ ")"
  | .param _ => "u0"
  | .mvar _ => "u0"
def biStr : BinderInfo → String
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"
def render : Expr → String
  | .bvar i => "#" ++ toString i
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort l => "(Sort " ++ renderLevel l ++ ")"
  | .const n ls => n.toString ++ (if ls.isEmpty then "" else ".{" ++ String.intercalate "," (ls.map renderLevel) ++ "}")
  | .app f a => "(app " ++ render f ++ " " ++ render a ++ ")"
  | .lam _ t b bi => "(lambda " ++ render t ++ " " ++ render b ++ " " ++ biStr bi ++ ")"
  | .forallE _ t b bi => "(forall " ++ render t ++ " " ++ render b ++ " " ++ biStr bi ++ ")"
  | .letE _ t v b _ => "(let " ++ render t ++ " " ++ render v ++ " " ++ render b ++ " default)"
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => toString (repr s)
  | .mdata _ e => render e
  | .proj n i e => "(proj " ++ n.toString ++ " " ++ toString i ++ " " ++ render e ++ ")"
def consts : Expr → List Name
  | .const n _ => [n]
  | .app f a => consts f ++ consts a
  | .lam _ t b _ => consts t ++ consts b
  | .forallE _ t b _ => consts t ++ consts b
  | .letE _ t v b _ => consts t ++ consts v ++ consts b
  | .mdata _ e => consts e
  | .proj n _ e => n :: consts e
  | _ => []
end MeasureAux

open Lean Elab Command MeasureAux in
elab "#measure" : command => do
  let env ← getEnv
  let isLocal (n : Name) : Bool := (n.toString.splitOn "Contribution").length > 1
  let some info := env.find? `Contribution.result | throwError "no result"
  let thmStr := "theorem : " ++ render info.type
  let mut total := thmStr.length
  let mut seen : List Name := []
  let mut queue : List Name := (consts info.type).filter isLocal
  let mut report := "MEASURE theorem=" ++ toString thmStr.length ++ "\n"
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if !seen.contains n then
      seen := n :: seen
      match env.find? n with
      | none => report := report ++ "MEASURE missing " ++ n.toString ++ "\n"
      | some ci =>
        let mut s := "\n" ++ n.toString ++ " : " ++ render ci.type
        let mut refs := consts ci.type
        match ci with
        | .defnInfo d => s := s ++ " := " ++ render d.value; refs := refs ++ consts d.value
        | .inductInfo d =>
          for c in d.ctors do queue := c :: queue
          queue := (n ++ `rec) :: queue
        | .recInfo d =>
          for r in d.rules do
            s := s ++ "\nrule " ++ r.ctor.toString ++ " := " ++ render r.rhs
            refs := refs ++ consts r.rhs
        | _ => pure ()
        total := total + s.length
        report := report ++ "MEASURE def " ++ n.toString ++ "=" ++ toString s.length ++ "\n"
        for r in refs do
          if isLocal r && !seen.contains r then queue := r :: queue
  report := report ++ "MEASURE total=" ++ toString total ++ " limit=32768"
  logInfo report

#measure

#print axioms Contribution.result
