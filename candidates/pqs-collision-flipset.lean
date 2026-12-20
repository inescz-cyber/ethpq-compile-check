import VCVio.Quantum.Oracle.Compressed.Collision
import Mathlib.Tactic

namespace Contribution

open Quantum Quantum.Database

private theorem label_update_some_true {X Y : Type*} [DecidableEq X]
    {D : Database X Y} {x : X} (hx : D x = none) (y : Y) :
    collisionLabel (Function.update D x (some y)) = true ↔
      ¬D.CollisionFree ∨ (∃ z, D z = some y) := by
  classical
  rw [← Bool.not_eq_false, collisionLabel_eq_false]
  constructor
  · intro hfree
    by_contra hcon
    push_neg at hcon
    exact hfree (by
      intro a a' v ha ha'
      by_cases hax : a = x
      · subst a
        simp only [Function.update_self, Option.some.injEq] at ha
        subst v
        exact absurd ⟨a', by
          by_cases ha'x : a' = x
          · subst a'; simp [hx] at ha'
          · simpa [ha'x] using ha'⟩ hcon.2
      · by_cases ha'x : a' = x
        · subst a'
          simp only [Function.update_self, Option.some.injEq] at ha'
          subst v
          exact absurd ⟨a, by simpa [hax] using ha⟩ hcon.2
        · exact hcon.1 a a' v (by simpa [hax] using ha) (by simpa [ha'x] using ha'))
  · rintro (hcol | ⟨z, hz⟩) hfree
    · obtain ⟨a, a', v, ha, ha', hne⟩ := by
        by_contra hcon
        push_neg at hcon
        exact hcol (fun a a' v ha ha' => by
          by_contra hne
          exact hcon a a' v ha ha' hne)
      have hax : a ≠ x := by rintro rfl; simp [hx] at ha
      have ha'x : a' ≠ x := by rintro rfl; simp [hx] at ha'
      exact hne (hfree a a' v (by simpa [hax] using ha) (by simpa [ha'x] using ha'))
    · have hzx : z ≠ x := by rintro rfl; simp [hx] at hz
      exact hzx (hfree z x y (by simpa [hzx] using hz) (by simp))

private theorem sum_toFinset_card {X Y : Type*} [Fintype X] [DecidableEq Y]
    (D : Database X Y) (s : Finset X) :
    ∑ x ∈ s, (D x).toFinset.card = (s.filter fun x => (D x).isSome).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases D x <;> simp

private theorem values_card_eq_size_iff {X Y : Type*} [Fintype X] [DecidableEq Y]
    (D : Database X Y) :
    D.values.card = D.size ↔ D.CollisionFree := by
  classical
  constructor
  · intro heq
    by_contra hcol
    obtain ⟨a, a', y, ha, ha', hne⟩ := by
      by_contra hcon
      push_neg at hcon
      exact hcol (fun a a' v ha ha' => by
        by_contra hne
        exact hcon a a' v ha ha' hne)
    have hvalues : D.values =
        (Finset.univ.erase a').biUnion fun z => (D z).toFinset := by
      ext v
      simp only [values, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨z, hz⟩
        by_cases hza : z = a'
        · subst z
          rw [ha'] at hz
          simp only [Option.toFinset_some, Finset.mem_singleton] at hz
          subst v
          exact ⟨a, hne, by rw [ha]; simp⟩
        · exact ⟨z, hza, hz⟩
      · rintro ⟨z, -, hz⟩
        exact ⟨z, hz⟩
    have hle : D.values.card ≤ D.size - 1 := by
      rw [hvalues]
      refine (Finset.card_biUnion_le).trans_eq ?_
      rw [sum_toFinset_card]
      have hfilter : (Finset.univ.erase a').filter (fun z => (D z).isSome) =
          (Finset.univ.filter fun z => (D z).isSome).erase a' := by
        ext z
        simp [Finset.mem_filter, Finset.mem_erase, and_comm, and_left_comm]
      rw [hfilter, Finset.card_erase_of_mem]
      · rfl
      · simp [ha']
    have hpos : 0 < D.size := by
      rw [size, Finset.card_pos]
      exact ⟨a, by simp [ha]⟩
    omega
  · intro hfree
    refine le_antisymm (card_values_le D) ?_
    have hfilled : (Finset.univ.filter fun z => (D z).isSome) ⊆
        D.values.biUnion (fun y => Finset.univ.filter fun z => D z = some y) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hz
      simp only [Finset.mem_biUnion]
      exact ⟨y, by rw [mem_values]; exact ⟨z, hy⟩, by simp [hy]⟩
    calc D.size = (Finset.univ.filter fun z => (D z).isSome).card := rfl
      _ ≤ (D.values.biUnion
            (fun y => Finset.univ.filter fun z => D z = some y)).card :=
          Finset.card_le_card hfilled
      _ ≤ ∑ y ∈ D.values,
            (Finset.univ.filter fun z => D z = some y).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ D.values, 1 := by
          apply Finset.sum_le_sum
          intro y _
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hfree a b y ha hb
      _ = D.values.card := by simp

theorem result {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (D : Database X Y) (x : X) (hx : D x = none) (bad : Bool) :
    Quantum.binaryFlipSet (fun a => bad || collisionLabel (Function.update D x a)) =
        (if bad = false ∧ D.CollisionFree then D.values else ∅) ∧
      (Quantum.binaryFlipSet
          (fun a => bad || collisionLabel (Function.update D x a))).card = D.size ↔
        D.size = 0 ∨ (bad = false ∧ D.CollisionFree) ∧
      (D.values.card = D.size ↔ D.CollisionFree) := by
  classical
  have hflip : Quantum.binaryFlipSet
        (fun a => bad || collisionLabel (Function.update D x a)) =
      (if bad = false ∧ D.CollisionFree then D.values else ∅) := by
    by_cases h : bad = false ∧ D.CollisionFree
    · rw [if_pos h]
      ext y
      have hnone : (fun a => bad || collisionLabel (Function.update D x a)) none =
          false := by
        simp [h.1, hx, collisionLabel_eq_false, h.2]
      simp only [Quantum.binaryFlipSet, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rw [hnone]
      constructor
      · intro hy
        by_contra hnot
        have hfree := (collisionFree_update_some_iff hx hnot).mpr h.2
        simp [h.1, collisionLabel_eq_false, hfree] at hy
      · intro hy
        rw [mem_values] at hy
        obtain ⟨z, hz⟩ := hy
        have hlabel : collisionLabel (Function.update D x (some y)) = true :=
          (label_update_some_true hx y).mpr (Or.inr ⟨z, hz⟩)
        simp [h.1, hlabel]
    · rw [if_neg h]
      ext y
      simp only [Quantum.binaryFlipSet, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false]
      by_cases hbad : bad = true
      · simp [hbad]
      · have hbadf : bad = false := by cases bad <;> simp_all
        have hcol : ¬D.CollisionFree := by
          intro hfree; exact h ⟨hbadf, hfree⟩
        have hnone : (fun a => bad || collisionLabel (Function.update D x a)) none =
            true := by
          simp [hbadf, hx, collisionLabel_eq_false, hcol]
        have hsome : (fun a => bad || collisionLabel (Function.update D x a))
            (some y) = true := by
          simp [hbadf, (label_update_some_true hx y).mpr (Or.inl hcol)]
        simp [hnone, hsome]
  refine ⟨hflip, ?_, values_card_eq_size_iff D⟩
  constructor
  · intro heq
    by_cases h : bad = false ∧ D.CollisionFree
    · exact Or.inr h
    · left
      rw [hflip, if_neg h] at heq
      simpa using heq.symm
  · rintro (hsize | h)
    · have hle := card_collisionFlipSet_le hx bad
      omega
    · rw [hflip, if_pos h]
      exact (values_card_eq_size_iff D).mpr h.2

#print axioms result
