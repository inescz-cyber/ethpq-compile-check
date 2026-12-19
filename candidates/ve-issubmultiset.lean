import Security.GuestSoundness

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Aux

open LeanVM.Node

theorem subperm_iff {α : Type} {l₁ l₂ : List α} :
    IsSubMultiset l₁ l₂ ↔ l₁ <+~ l₂ := by
  constructor
  · rintro ⟨l, hp, hs⟩
    exact ⟨l, hp.symm, hs⟩
  · rintro ⟨l, hp, hs⟩
    exact ⟨l, hp.symm, hs⟩

theorem count_iff {α : Type} [DecidableEq α] {l₁ l₂ : List α} :
    IsSubMultiset l₁ l₂ ↔ ∀ a : α, l₁.count a ≤ l₂.count a := by
  rw [subperm_iff]
  constructor
  · intro h a
    exact h.count_le a
  · intro h
    exact List.subperm_of_count_le h

theorem length_le {α : Type} {l₁ l₂ : List α} (h : IsSubMultiset l₁ l₂) :
    l₁.length ≤ l₂.length := by
  obtain ⟨l, hp, hs⟩ := h
  rw [← hp.length_eq]
  exact hs.length_le

theorem mem_of_mem {α : Type} {l₁ l₂ : List α} {a : α}
    (h : IsSubMultiset l₁ l₂) (ha : a ∈ l₁) : a ∈ l₂ := by
  obtain ⟨l, hp, hs⟩ := h
  exact hs.subset (hp.mem_iff.mpr ha)

theorem refl {α : Type} (l : List α) : IsSubMultiset l l :=
  ⟨l, List.Perm.refl l, List.Sublist.refl l⟩

theorem trans {α : Type} {l₁ l₂ l₃ : List α}
    (h₁ : IsSubMultiset l₁ l₂) (h₂ : IsSubMultiset l₂ l₃) :
    IsSubMultiset l₁ l₃ := by
  classical
  rw [count_iff] at h₁ h₂ ⊢
  intro a
  exact le_trans (h₁ a) (h₂ a)

theorem perm_left {α : Type} {l₁ l₁' l₂ : List α} (hp : l₁ ~ l₁') :
    IsSubMultiset l₁ l₂ ↔ IsSubMultiset l₁' l₂ := by
  constructor
  · rintro ⟨l, hperm, hs⟩
    exact ⟨l, hperm.trans hp, hs⟩
  · rintro ⟨l, hperm, hs⟩
    exact ⟨l, hperm.trans hp.symm, hs⟩

theorem perm_right {α : Type} {l₁ l₂ l₂' : List α} (hp : l₂ ~ l₂') :
    IsSubMultiset l₁ l₂ ↔ IsSubMultiset l₁ l₂' := by
  classical
  rw [count_iff, count_iff]
  constructor
  · intro h a
    rw [← hp.count_eq a]
    exact h a
  · intro h a
    rw [hp.count_eq a]
    exact h a

theorem append_mono {α : Type} {l₁ l₂ : List α} (h : IsSubMultiset l₁ l₂)
    (t : List α) : IsSubMultiset (l₁ ++ t) (l₂ ++ t) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨l ++ t, hp.append_right t, hs.append_right t⟩

theorem append_left_mono {α : Type} {l₁ l₂ : List α} (h : IsSubMultiset l₁ l₂)
    (t : List α) : IsSubMultiset (t ++ l₁) (t ++ l₂) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨t ++ l, hp.append_left t, hs.append_left t⟩

theorem nil_iff {α : Type} {l : List α} : IsSubMultiset l [] ↔ l = [] := by
  constructor
  · intro h
    have := length_le h
    simp at this ⊢
    exact List.length_eq_zero_iff.mp (Nat.le_zero.mp this)
  · intro h
    rw [h]
    exact refl []

theorem cons_not_sub {α : Type} (a : α) (l : List α) :
    ¬ IsSubMultiset (a :: l) l := by
  intro h
  have := length_le h
  simp at this

end Aux

namespace Contribution

theorem result :
    (∀ {α : Type} [DecidableEq α] (l₁ l₂ : List α),
      LeanVM.Node.IsSubMultiset l₁ l₂
        ↔ ∀ a : α, l₁.count a ≤ l₂.count a)
    ∧ (∀ {α : Type} (l₁ l₂ : List α),
      LeanVM.Node.IsSubMultiset l₁ l₂ → l₁.length ≤ l₂.length)
    ∧ (∀ {α : Type} (l₁ l₂ : List α) (a : α),
      LeanVM.Node.IsSubMultiset l₁ l₂ → a ∈ l₁ → a ∈ l₂)
    ∧ (∀ {α : Type} (l : List α), LeanVM.Node.IsSubMultiset l l)
    ∧ (∀ {α : Type} (l₁ l₂ l₃ : List α),
      LeanVM.Node.IsSubMultiset l₁ l₂
        → LeanVM.Node.IsSubMultiset l₂ l₃
        → LeanVM.Node.IsSubMultiset l₁ l₃)
    ∧ (∀ {α : Type} (l₁ l₁' l₂ : List α), l₁ ~ l₁' →
      (LeanVM.Node.IsSubMultiset l₁ l₂
        ↔ LeanVM.Node.IsSubMultiset l₁' l₂))
    ∧ (∀ {α : Type} (l₁ l₂ l₂' : List α), l₂ ~ l₂' →
      (LeanVM.Node.IsSubMultiset l₁ l₂
        ↔ LeanVM.Node.IsSubMultiset l₁ l₂'))
    ∧ (∀ {α : Type} (l₁ l₂ t : List α),
      LeanVM.Node.IsSubMultiset l₁ l₂
        → LeanVM.Node.IsSubMultiset (l₁ ++ t) (l₂ ++ t))
    ∧ (∀ {α : Type} (l₁ l₂ t : List α),
      LeanVM.Node.IsSubMultiset l₁ l₂
        → LeanVM.Node.IsSubMultiset (t ++ l₁) (t ++ l₂))
    ∧ (∀ {α : Type} (l : List α),
      LeanVM.Node.IsSubMultiset l [] ↔ l = [])
    ∧ (∀ {α : Type} (a : α) (l : List α),
      ¬ LeanVM.Node.IsSubMultiset (a :: l) l)
    ∧ (∀ {α : Type} (a : α),
      ¬ LeanVM.Node.IsSubMultiset [a, a] [a]
        ∧ LeanVM.Node.IsSubMultiset [a, a] [a, a])
    ∧ (∀ (statement : LeanVM.Node.NodeStatement)
        (witness : LeanVM.Node.NodeWitness),
      LeanVM.Node.SignatureClaimsHeld statement witness
        → statement.claims.xmss.length
            ≤ (witness.xmssSignatures.map (·.1)
              ++ (witness.children.map
                (·.statement.claims.xmss)).flatten).length
          ∧ statement.claims.sphincs.length
            ≤ (witness.sphincsSignatures.map (·.1)
              ++ (witness.children.map
                (·.statement.claims.sphincs)).flatten).length) := by
  refine ⟨fun {α} _ l₁ l₂ => Aux.count_iff, fun {α} l₁ l₂ h => Aux.length_le h,
    fun {α} l₁ l₂ a h ha => Aux.mem_of_mem h ha, fun {α} l => Aux.refl l,
    fun {α} l₁ l₂ l₃ h₁ h₂ => Aux.trans h₁ h₂,
    fun {α} l₁ l₁' l₂ hp => Aux.perm_left hp,
    fun {α} l₁ l₂ l₂' hp => Aux.perm_right hp,
    fun {α} l₁ l₂ t h => Aux.append_mono h t,
    fun {α} l₁ l₂ t h => Aux.append_left_mono h t,
    fun {α} l => Aux.nil_iff, fun {α} a l => Aux.cons_not_sub a l,
    fun {α} a => ⟨Aux.cons_not_sub a [a], Aux.refl [a, a]⟩, ?_⟩
  intro statement witness h
  exact ⟨Aux.length_le h.2.2.1, Aux.length_le h.2.2.2⟩

end Contribution

#print axioms Contribution.result
