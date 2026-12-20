import VCVio.Quantum.Oracle.Compressed.Collision
import Mathlib.Tactic

namespace Contribution

open Quantum Quantum.Database

private theorem label_update_some_true {X Y : Type*} [DecidableEq X]
    {D : Database X Y} {x : X} (hx : D x = none) (y : Y) :
    collisionLabel (Function.update D x (some y)) = true ↔
      ¬D.CollisionFree ∨ (∃ z, D z = some y) := by
  classical
  have hpersist : ¬D.CollisionFree →
      ¬CollisionFree (Function.update D x (some y)) := by
    intro hcol hfree
    apply hcol
    intro a a' v ha ha'
    have hax : a ≠ x := by rintro rfl; simp [hx] at ha
    have ha'x : a' ≠ x := by rintro rfl; simp [hx] at ha'
    exact hfree a a' v (by simpa [hax] using ha) (by simpa [ha'x] using ha')
  have hhit : (∃ z, D z = some y) →
      ¬CollisionFree (Function.update D x (some y)) := by
    rintro ⟨z, hz⟩ hfree
    have hzx : z ≠ x := by rintro rfl; simp [hx] at hz
    exact hzx (hfree z x y (by simpa [hzx] using hz) (by simp))
  constructor
  · intro hlabel
    by_contra hcon
    rw [not_or] at hcon
    have hfree : D.CollisionFree := by
      by_contra hc; exact hcon.1 hc
    have hnotmem : y ∉ D.values := by
      rw [mem_values]; exact hcon.2
    have hfree' := (collisionFree_update_some_iff hx hnotmem).mpr hfree
    rw [collisionLabel_eq_false] at hlabel
    exact hlabel hfree'
  · rintro (hcol | hy)
    · rw [← Bool.not_eq_false, collisionLabel_eq_false]
      exact hpersist hcol
    · rw [← Bool.not_eq_false, collisionLabel_eq_false]
      exact hhit hy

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
    obtain ⟨a, a', y, ha, ha', hne⟩ :
        ∃ a a' y, D a = some y ∧ D a' = some y ∧ a ≠ a' := by
      by_contra hcon
      push Not at hcon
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
    ((bad = false ∧ D.CollisionFree) →
        Quantum.binaryFlipSet (fun a => bad || collisionLabel (Function.update D x a)) =
          D.values) ∧
      (¬(bad = false ∧ D.CollisionFree) →
        Quantum.binaryFlipSet (fun a => bad || collisionLabel (Function.update D x a)) =
          ∅) ∧
      ((Quantum.binaryFlipSet
          (fun a => bad || collisionLabel (Function.update D x a))).card = D.size ↔
        D.size = 0 ∨ (bad = false ∧ D.CollisionFree)) ∧
      (D.values.card = D.size ↔ D.CollisionFree) := by
  classical
  have hupd : Function.update D x none = D := by
    rw [← hx, Function.update_eq_self]
  have hflip_pos : (bad = false ∧ D.CollisionFree) →
      Quantum.binaryFlipSet (fun a => bad || collisionLabel (Function.update D x a)) =
        D.values := by
    rintro ⟨hbad, hfree⟩
    ext y
    have hnone : bad || collisionLabel (Function.update D x none) = false := by
      simp [hbad, hupd, collisionLabel_eq_false, hfree]
    simp only [Quantum.binaryFlipSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hnone]
    constructor
    · intro hy
      by_contra hnot
      have hfree' := (collisionFree_update_some_iff hx hnot).mpr hfree
      simp [hbad, collisionLabel_eq_false, hfree'] at hy
    · intro hy
      rw [mem_values] at hy
      obtain ⟨z, hz⟩ := hy
      have hlabel : collisionLabel (Function.update D x (some y)) = true :=
        (label_update_some_true hx y).mpr (Or.inr ⟨z, hz⟩)
      simp [hbad, hlabel]
  have hflip_neg : ¬(bad = false ∧ D.CollisionFree) →
      Quantum.binaryFlipSet (fun a => bad || collisionLabel (Function.update D x a)) =
        ∅ := by
    intro h
    ext y
    simp only [Quantum.binaryFlipSet, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false]
    by_cases hbad : bad = true
    · simp [hbad]
    · have hbadf : bad = false := by cases bad <;> simp_all
      have hcol : ¬D.CollisionFree := by
        intro hfree; exact h ⟨hbadf, hfree⟩
      have hnone : bad || collisionLabel (Function.update D x none) = true := by
        simp [hbadf, hupd, collisionLabel_eq_false, hcol]
      have hsome : bad || collisionLabel (Function.update D x (some y)) = true := by
        simp [hbadf, (label_update_some_true hx y).mpr (Or.inl hcol)]
      simp [hnone, hsome]
  refine ⟨hflip_pos, hflip_neg, ?_, values_card_eq_size_iff D⟩
  constructor
  · intro heq
    by_cases h : bad = false ∧ D.CollisionFree
    · exact Or.inr h
    · left
      rw [hflip_neg h] at heq
      simpa using heq.symm
  · rintro (hsize | h)
    · have hle := card_collisionFlipSet_le hx bad
      omega
    · rw [hflip_pos h]
      exact (values_card_eq_size_iff D).mpr h.2

#print axioms result
