import ArkLib.Data.Polynomial.SpecializationAvoidance

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Downstream specialization sharpness: the exceptional-set bound `d * s` and
# the leading-coefficient degree term are both exact

Pinned ArkLib `SpecializationAvoidance` proves two downstream specialization
theorems.  First, a family of polynomials of degree at most `d`, all zero
outside an index set `s`, has an exceptional set of at most `d * s.card`
points outside which each member vanishes exactly when it is the zero
polynomial (`exists_card_le_forall_eval_eq_zero_iff`).  Second, a nonzero
`A : R[X][X]` has a degree-preserving specialization chosen from any
candidate set with more than `forbidden.card + A.leadingCoeff.natDegree`
elements (`exists_mem_map_evalRingHom_ne_zero_of_card_add_natDegree_lt_card`).
PR #3918 proved the counting threshold behind the second theorem exact and
stated that nothing there addresses the two downstream specialization
theorems or the sharpness of the leading-coefficient degree term.

This file closes both.  (a) The bound `d * s` is the exact minimum: for
every `d` and `s` there is a family of `s` nonzero polynomials over `ℤ`, each
of degree exactly `d`, whose root blocks are disjoint, so every exceptional
set for the family has at least `d * s` points, and the union of the root
blocks is an exceptional set of exactly `d * s` points.  (b) The
leading-coefficient degree term is exact at every parameter: for every `d`
and `m` there are `A : ℤ[X][X]` and finite sets `forbidden` and `T` with
`A ≠ 0`, `A.leadingCoeff.natDegree = d`, `forbidden.card = m` and
`T.card = m + d`, in which every candidate is either forbidden or a
specialization point where the degree of `A` drops.  So the strict
inequality in the pinned theorem cannot be relaxed to a non-strict one, and
the exceptional-set bound `d * s.card` cannot be lowered.
-/

namespace Contribution

open Polynomial

/-- The monic polynomial whose roots are exactly the points of `S`. -/
private noncomputable def rootPoly (S : Finset ℤ) : ℤ[X] := ∏ a ∈ S, (X - C a)

private theorem rootPoly_ne_zero (S : Finset ℤ) : rootPoly S ≠ 0 :=
  (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero

private theorem natDegree_rootPoly (S : Finset ℤ) :
    (rootPoly S).natDegree = S.card := by
  rw [rootPoly, natDegree_prod _ _ fun a _ => X_sub_C_ne_zero a,
    Finset.sum_congr rfl (fun a _ => natDegree_X_sub_C a)]
  simp

private theorem eval_rootPoly_eq_zero_of_mem {S : Finset ℤ} {z : ℤ}
    (hz : z ∈ S) : (rootPoly S).eval z = 0 := by
  rw [rootPoly, eval_prod]
  exact Finset.prod_eq_zero hz (by simp)

private theorem eval_rootPoly_ne_zero_of_not_mem {S : Finset ℤ} {z : ℤ}
    (hz : z ∉ S) : (rootPoly S).eval z ≠ 0 := by
  rw [rootPoly, eval_prod, Finset.prod_ne_zero_iff]
  intro a ha
  simp only [eval_sub, eval_X, eval_C]
  intro h
  apply hz
  rw [sub_eq_zero.mp h]
  exact ha

/-- The `i`-th block of `d` consecutive integers, starting at `i * d`. -/
private noncomputable def block (d i : ℕ) : Finset ℤ :=
  (Finset.range d).image fun j => ((i * d + j : ℕ) : ℤ)

private theorem mem_block {d i : ℕ} {z : ℤ} :
    z ∈ block d i ↔ ∃ j, j < d ∧ ((i * d + j : ℕ) : ℤ) = z := by
  simp [block]

private theorem card_block (d i : ℕ) : (block d i).card = d := by
  rw [block, Finset.card_image_of_injective _ (fun j k hjk => by
    have h : i * d + j = i * d + k := by exact_mod_cast hjk
    omega), Finset.card_range]

private theorem disjoint_block {d i i' : ℕ} (hii' : i ≠ i') :
    Disjoint (block d i) (block d i') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨j, hj, rfl⟩ := mem_block.mp hz
  obtain ⟨j', hj', h⟩ := mem_block.mp hz'
  have hnat : i' * d + j' = i * d + j := by exact_mod_cast h
  rcases lt_or_gt_of_ne hii' with hlt | hlt
  · have hle : (i + 1) * d ≤ i' * d := Nat.mul_le_mul hlt (Nat.le_refl d)
    have hexp : (i + 1) * d = i * d + d := by ring
    omega
  · have hle : (i' + 1) * d ≤ i * d := Nat.mul_le_mul hlt (Nat.le_refl d)
    have hexp : (i' + 1) * d = i' * d + d := by ring
    omega

/-- **Downstream specialization sharpness, both clauses.**  (a) For every
`d` and `s` there is a family of `s` nonzero polynomials over `ℤ` of degree
exactly `d` for which `d * s` is the exact minimum size of an exceptional
set: every exceptional set has at least `d * s` points, and some exceptional
set has exactly `d * s`.  Hence the bound `d * s.card` of
`exists_card_le_forall_eval_eq_zero_iff` cannot be lowered.  (b) For every
`d` and `m` there are a nonzero `A : ℤ[X][X]` with
`A.leadingCoeff.natDegree = d`, a forbidden set of size `m`, and a candidate
set of size exactly `m + d` in which every candidate is forbidden or drops
the degree of `A` under specialization.  Hence the strict inequality
`forbidden.card + A.leadingCoeff.natDegree < T.card` of
`exists_mem_map_evalRingHom_ne_zero_of_card_add_natDegree_lt_card` cannot be
relaxed to a non-strict inequality at any parameter. -/
theorem result :
    (∀ d s : ℕ, ∃ p : Fin s → ℤ[X],
      (∀ i, (p i).natDegree = d ∧ p i ≠ 0) ∧
      (∀ E : Finset ℤ, (∀ z ∉ E, ∀ i, (p i).eval z = 0 ↔ p i = 0) →
        d * s ≤ E.card) ∧
      ∃ E : Finset ℤ, E.card = d * s ∧
        ∀ z ∉ E, ∀ i, (p i).eval z = 0 ↔ p i = 0) ∧
    (∀ d m : ℕ, ∃ (A : ℤ[X][X]) (forbidden T : Finset ℤ),
      A ≠ 0 ∧ A.leadingCoeff.natDegree = d ∧ forbidden.card = m ∧
      T.card = m + d ∧
      ∀ t ∈ T, t ∈ forbidden ∨
        (A.map (Polynomial.evalRingHom t)).natDegree ≠ A.natDegree) := by
  constructor
  · intro d s
    have hcard : (Finset.univ.biUnion fun i : Fin s => block d i.val).card
        = d * s := by
      rw [Finset.card_biUnion]
      · simp only [card_block, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        exact mul_comm s d
      · intro i _ i' _ hii'
        exact disjoint_block (fun h => hii' (Fin.ext h))
    refine ⟨fun i => rootPoly (block d i.val), fun i => ⟨?_, rootPoly_ne_zero _⟩,
      ?_, Finset.univ.biUnion fun i : Fin s => block d i.val, hcard, ?_⟩
    · rw [natDegree_rootPoly, card_block]
    · intro E hE
      have hsub : (Finset.univ.biUnion fun i : Fin s => block d i.val) ⊆ E := by
        intro z hz
        by_contra hzE
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
        exact rootPoly_ne_zero _
          ((hE z hzE i).mp (eval_rootPoly_eq_zero_of_mem hi))
      calc d * s = (Finset.univ.biUnion fun i : Fin s => block d i.val).card :=
            hcard.symm
        _ ≤ E.card := Finset.card_le_card hsub
    · intro z hz i
      have hzblock : z ∉ block d i.val := fun h =>
        hz (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
      constructor
      · intro hev
        exact absurd hev (eval_rootPoly_ne_zero_of_not_mem hzblock)
      · intro h
        exact absurd h (rootPoly_ne_zero _)
  · intro d m
    classical
    set roots : Finset ℤ := (Finset.range d).image fun j : ℕ => (j : ℤ) with hroots
    set c : ℤ[X] := rootPoly roots with hc
    set A : ℤ[X][X] := C c * X + C 1 with hAdef
    set forbidden : Finset ℤ :=
      (Finset.range m).image fun j : ℕ => -((j : ℤ) + 1) with hforbidden
    have hroots_card : roots.card = d := by
      rw [hroots, Finset.card_image_of_injective _
        (fun j k hjk => by exact_mod_cast hjk), Finset.card_range]
    have hcne : c ≠ 0 := rootPoly_ne_zero roots
    have hcdeg : c.natDegree = d := by
      rw [hc, natDegree_rootPoly, hroots_card]
    have hcoeff1 : A.coeff 1 = c := by
      simp [hAdef, coeff_add, coeff_C_mul, coeff_C, coeff_one]
    have hcoeff_gt : ∀ n : ℕ, 1 < n → A.coeff n = 0 := by
      intro n hn
      simp [hAdef, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_one,
        show ¬(1 = n) by omega, show ¬(n = 0) by omega,
        show ¬(0 = n) by omega]
    have hAdeg : A.natDegree = 1 :=
      le_antisymm
        (natDegree_le_iff_coeff_eq_zero.mpr fun n hn => hcoeff_gt n hn)
        (le_natDegree_of_ne_zero (by rw [hcoeff1]; exact hcne))
    have hAne : A ≠ 0 := by
      intro h
      apply hcne
      rw [← hcoeff1, h]
      simp
    have hlead : A.leadingCoeff = c := by
      rw [leadingCoeff, hAdeg, hcoeff1]
    have hforbidden_card : forbidden.card = m := by
      rw [hforbidden, Finset.card_image_of_injective _
        (fun j k hjk => by omega), Finset.card_range]
    have hdisjoint : Disjoint forbidden roots := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [hforbidden, Finset.mem_image, Finset.mem_range] at ht
      simp only [hroots, Finset.mem_image, Finset.mem_range] at ht'
      obtain ⟨j, _, hj⟩ := ht
      obtain ⟨k, _, hk⟩ := ht'
      omega
    refine ⟨A, forbidden, forbidden ∪ roots, hAne, by rw [hlead]; exact hcdeg,
      hforbidden_card, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjoint, hforbidden_card, hroots_card]
    · intro t ht
      rcases Finset.mem_union.mp ht with hf | hr
      · exact Or.inl hf
      · refine Or.inr ?_
        have hev : c.eval t = 0 := eval_rootPoly_eq_zero_of_mem hr
        have hmap : A.map (Polynomial.evalRingHom t) = 1 := by
          simp [hAdef, hev]
        rw [hmap, hAdeg]
        simp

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
