import Mathlib.Tactic
namespace LeanVM
namespace Aggregate
def sortDedup {α : Type} (key : α → List UInt8) (list : List α) : List α :=
  let rec dedup : List α → List α
    | a :: b :: rest => if key a = key b then dedup (a :: rest) else a :: dedup (b :: rest)
    | rest => rest
  dedup (list.mergeSort fun a b => decide (key a ≤ key b))
end Aggregate
end LeanVM

namespace Contribution

open LeanVM.Aggregate
variable {α : Type} (key : α → List UInt8)

theorem dedup_eq_cons_cons (a b : α) (rest : List α) :
    sortDedup.dedup key (a :: b :: rest) =
      if key a = key b then sortDedup.dedup key (a :: rest)
      else a :: sortDedup.dedup key (b :: rest) := by
  rw [sortDedup.dedup.eq_def]
theorem dedup_nil : sortDedup.dedup key ([] : List α) = [] := by
  rw [sortDedup.dedup.eq_def]
theorem dedup_singleton (a : α) : sortDedup.dedup key [a] = [a] := by
  rw [sortDedup.dedup.eq_def]

theorem dedup_mem_aux : ∀ (n : Nat) (l : List α), l.length ≤ n →
    ∀ x : α, x ∈ sortDedup.dedup key l → x ∈ l := by
  intro n
  induction n with
  | zero => intro l hl x hx; cases l with
    | nil => rw [dedup_nil] at hx; cases hx
    | cons a l => simp at hl
  | succ n ih =>
    intro l hl x hx
    cases l with
    | nil => rw [dedup_nil] at hx; cases hx
    | cons a l =>
      cases l with
      | nil => rw [dedup_singleton] at hx; exact hx
      | cons b rest =>
        rw [dedup_eq_cons_cons] at hx
        by_cases hab : key a = key b
        · rw [ite_eq_left hab] at hx
          have h := ih (a :: rest) (by simp at hl ⊢; omega) x hx
          cases h with
          | head => exact List.mem_cons_self
          | tail _ h => exact List.mem_cons_of_mem a (List.mem_cons_of_mem b h)
        · rw [ite_eq_right hab] at hx
          cases hx with
          | head => exact List.mem_cons_self
          | tail _ h => exact List.mem_cons_of_mem a (ih (b :: rest) (by simp at hl ⊢; omega) x h)
theorem dedup_mem (l : List α) (x : α) : x ∈ sortDedup.dedup key l → x ∈ l :=
  dedup_mem_aux key l.length l (Nat.le_refl _) x

theorem dedup_key_mem_aux : ∀ (n : Nat) (l : List α), l.length ≤ n →
    ∀ x : α, x ∈ l → ∃ y ∈ sortDedup.dedup key l, key y = key x := by
  intro n
  induction n with
  | zero => intro l hl x hx; cases l with
    | nil => cases hx
    | cons a l => simp at hl
  | succ n ih =>
    intro l hl x hx
    cases l with
    | nil => cases hx
    | cons a l =>
      cases l with
      | nil =>
        cases hx with
        | head => exact ⟨x, by rw [dedup_singleton]; exact List.mem_cons_self, rfl⟩
        | tail _ h => cases h
      | cons b rest =>
        rw [dedup_eq_cons_cons]
        by_cases hab : key a = key b
        · rw [ite_eq_left hab]
          cases hx with
          | head =>
            obtain ⟨y, hy, hky⟩ := ih (x :: rest) (by simp at hl ⊢; omega) x List.mem_cons_self
            exact ⟨y, hy, hky⟩
          | tail _ h =>
            cases h with
            | head =>
              obtain ⟨y, hy, hky⟩ := ih (a :: rest) (by simp at hl ⊢; omega) a List.mem_cons_self
              exact ⟨y, hy, by rw [hky, hab]⟩
            | tail _ h =>
              obtain ⟨y, hy, hky⟩ := ih (a :: rest) (by simp at hl ⊢; omega) x (List.mem_cons_of_mem a h)
              exact ⟨y, hy, hky⟩
        · rw [ite_eq_right hab]
          cases hx with
          | head => exact ⟨x, List.mem_cons_self, rfl⟩
          | tail _ h =>
            obtain ⟨y, hy, hky⟩ := ih (b :: rest) (by simp at hl ⊢; omega) x h
            exact ⟨y, List.mem_cons_of_mem a hy, hky⟩
theorem dedup_key_mem (l : List α) (x : α) : x ∈ l →
    ∃ y ∈ sortDedup.dedup key l, key y = key x :=
  dedup_key_mem_aux key l.length l (Nat.le_refl _) x

theorem dedup_pairwise_lt_aux : ∀ (n : Nat) (l : List α), l.length ≤ n →
    List.Pairwise (fun a b => key a ≤ key b) l →
    List.Pairwise (fun a b => key a < key b) (sortDedup.dedup key l) := by
  intro n
  induction n with
  | zero => intro l hl _; cases l with
    | nil => rw [dedup_nil]; exact List.Pairwise.nil
    | cons a l => simp at hl
  | succ n ih =>
    intro l hl hpair
    cases l with
    | nil => rw [dedup_nil]; exact List.Pairwise.nil
    | cons a l =>
      cases l with
      | nil =>
        rw [dedup_singleton]
        exact List.Pairwise.cons (by intro x hx; cases hx) List.Pairwise.nil
      | cons b rest =>
        rw [dedup_eq_cons_cons]
        have hab : key a ≤ key b := (List.pairwise_cons.mp hpair).1 b List.mem_cons_self
        have htail : List.Pairwise (fun a b => key a ≤ key b) (b :: rest) :=
          (List.pairwise_cons.mp hpair).2
        by_cases heq : key a = key b
        · rw [ite_eq_left heq]
          apply ih (a :: rest) (by simp at hl ⊢; omega)
          apply List.Pairwise.cons _ (List.pairwise_cons.mp htail).2
          intro x hx
          exact (List.pairwise_cons.mp hpair).1 x (List.mem_cons_of_mem b hx)
        · rw [ite_eq_right heq]
          apply List.Pairwise.cons _ (ih (b :: rest) (by simp at hl ⊢; omega) htail)
          intro y hy
          have hy' := dedup_mem key (b :: rest) y hy
          have hlt : key a < key b := Std.lt_of_le_of_ne hab heq
          cases hy' with
          | head => exact hlt
          | tail _ h =>
            have hby : key b ≤ key y := (List.pairwise_cons.mp htail).1 y h
            exact Std.lt_of_lt_of_le hlt hby
theorem dedup_pairwise_lt (l : List α) :
    List.Pairwise (fun a b => key a ≤ key b) l →
    List.Pairwise (fun a b => key a < key b) (sortDedup.dedup key l) :=
  dedup_pairwise_lt_aux key l.length l (Nat.le_refl _)

theorem sorted_pairwise (l : List α) :
    List.Pairwise (fun a b => key a ≤ key b)
      (l.mergeSort fun a b => decide (key a ≤ key b)) := by
  have h := List.pairwise_mergeSort (l := l)
    (le := fun a b => decide (key a ≤ key b))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact List.le_trans hab hbc)
    (by intro a b; simp only [decide_eq_true_eq, Bool.or_eq_true]; exact List.le_total (key a) (key b))
  exact h.imp (fun {a b} hab => by simpa using hab)

theorem out_pairwise_lt (l : List α) :
    List.Pairwise (fun a b => key a < key b) (sortDedup key l) :=
  dedup_pairwise_lt key _ (sorted_pairwise key l)

theorem out_mem (l : List α) (x : α) : x ∈ sortDedup key l → x ∈ l := fun hx =>
  List.mem_mergeSort.mp (dedup_mem key _ x hx)

theorem out_key_mem (l : List α) (x : α) : x ∈ l →
    ∃ y ∈ sortDedup key l, key y = key x :=
  fun hx => dedup_key_mem key _ x (List.mem_mergeSort.mpr hx)

theorem dedup_of_pairwise_lt_aux : ∀ (n : Nat) (l : List α), l.length ≤ n →
    List.Pairwise (fun a b => key a < key b) l →
    sortDedup.dedup key l = l := by
  intro n
  induction n with
  | zero => intro l hl _; cases l with
    | nil => exact dedup_nil key
    | cons a l => simp at hl
  | succ n ih =>
    intro l hl hpair
    cases l with
    | nil => exact dedup_nil key
    | cons a l =>
      cases l with
      | nil => exact dedup_singleton key a
      | cons b rest =>
        rw [dedup_eq_cons_cons]
        have hab : key a < key b := (List.pairwise_cons.mp hpair).1 b List.mem_cons_self
        have hne : key a ≠ key b := Std.ne_of_lt hab
        rw [ite_eq_right hne, ih (b :: rest) (by simp at hl ⊢; omega)
          (List.pairwise_cons.mp hpair).2]

theorem dedup_of_pairwise_lt (l : List α) :
    List.Pairwise (fun a b => key a < key b) l →
    sortDedup.dedup key l = l :=
  dedup_of_pairwise_lt_aux key l.length l (Nat.le_refl _)


theorem sorted_perm_eq : ∀ (xs ys : List (List UInt8)),
    List.Pairwise (fun a b => a ≤ b) xs →
    List.Pairwise (fun a b => a ≤ b) ys →
    List.Perm xs ys → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ hperm
    exact (List.perm_nil.mp hperm.symm).symm
  | cons a xs ih =>
    intro ys hxs hys hperm
    cases ys with
    | nil => exact absurd hperm (by simp)
    | cons b ys =>
      have ha_mem : a ∈ b :: ys := hperm.subset List.mem_cons_self
      have hb_mem : b ∈ a :: xs := hperm.symm.subset List.mem_cons_self
      have hab : a ≤ b := by
        cases hb_mem with
        | head => exact Std.le_refl _
        | tail _ h => exact (List.pairwise_cons.mp hxs).1 b h
      have hba : b ≤ a := by
        cases ha_mem with
        | head => exact Std.le_refl _
        | tail _ h => exact (List.pairwise_cons.mp hys).1 a h
      have h_eq : a = b := List.le_antisymm hab hba
      subst h_eq
      have htail : List.Perm xs ys := List.Perm.cons_inv hperm
      rw [ih ys (List.pairwise_cons.mp hxs).2 (List.pairwise_cons.mp hys).2 htail]

theorem mergeSort_of_pairwise_lt (l : List α) :
    List.Pairwise (fun a b => key a < key b) l →
    l.mergeSort (fun a b => decide (key a ≤ key b)) = l := by
  intro hpair
  have hperm : List.Perm (l.mergeSort fun a b => decide (key a ≤ key b)) l :=
    List.mergeSort_perm l _
  have hsorted : List.Pairwise (fun a b => key a ≤ key b)
      (l.mergeSort fun a b => decide (key a ≤ key b)) := sorted_pairwise key l
  have hle : List.Pairwise (fun a b => key a ≤ key b) l :=
    hpair.imp (fun {a b} h => Std.le_of_lt h)
  -- Both lists are key-sorted and permutations; keys are nodup in l,
  -- so the permutation is the identity on keys, hence on elements.
  have hnodup : (l.map key).Nodup := by
    have h := hpair.map key (fun a b hab => hab)
    exact h.imp (fun {a b} hab hEq => by subst hEq; exact List.lt_irrefl a hab)
  have hmap_perm : List.Perm ((l.mergeSort fun a b => decide (key a ≤ key b)).map key) (l.map key) :=
    hperm.map key
  have hmap_sorted1 : List.Pairwise (fun a b : List UInt8 => a ≤ b)
      ((l.mergeSort fun a b => decide (key a ≤ key b)).map key) := by
    have h := hsorted.map key (fun a b hab => hab); exact h
  have hmap_sorted2 : List.Pairwise (fun a b : List UInt8 => a ≤ b) (l.map key) := by
    have h := hle.map key (fun a b hab => hab); exact h
  have hkeys : (l.mergeSort fun a b => decide (key a ≤ key b)).map key = l.map key :=
    sorted_perm_eq _ _ hmap_sorted1 hmap_sorted2 hmap_perm
  -- Same length, same keys in order, keys nodup: elements equal pointwise.
  apply List.ext_getElem
  · exact hperm.length_eq
  · intro i hi1 hi2
    have hki : key ((l.mergeSort fun a b => decide (key a ≤ key b))[i]'hi1) =
        key (l[i]'hi2) := by
      have h := congrArg (fun xs : List (List UInt8) => xs[i]?) hkeys
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi1,
        List.getElem?_eq_getElem hi2, Option.map_some, Option.some.injEq] at h
      exact h
    have hmem : (l.mergeSort fun a b => decide (key a ≤ key b))[i]'hi1 ∈ l :=
      List.mem_mergeSort.mp (List.getElem_mem hi1)
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    have hkj : key (l[j]'hj) = key (l[i]'hi2) := by rw [hjeq]; exact hki
    have hiff : (List.map key l)[j]'(by simp only [List.length_map]; exact hj) =
        (List.map key l)[i]'(by simp only [List.length_map]; exact hi2) ↔ j = i :=
      List.Nodup.getElem_inj_iff hnodup
    have hij : j = i := hiff.mp (by rw [List.getElem_map, List.getElem_map]; exact hkj)
    subst hij; exact hjeq.symm

theorem dedup_first_aux : ∀ (n : Nat) (s : List α), s.length ≤ n →
    List.Pairwise (fun a b => key a ≤ key b) s →
    ∀ x : α, x ∈ sortDedup.dedup key s →
    ∃ pre post : List α, s = pre ++ x :: post ∧ ∀ y ∈ pre, key y ≠ key x := by
  intro n
  induction n with
  | zero => intro s hl _ x hx; cases s with
    | nil => rw [dedup_nil] at hx; cases hx
    | cons a s => simp at hl
  | succ n ih =>
    intro s hl hpair x hx
    cases s with
    | nil => rw [dedup_nil] at hx; cases hx
    | cons a s =>
      cases s with
      | nil =>
        rw [dedup_singleton] at hx
        cases hx with
        | head => exact ⟨[], [], rfl, by simp⟩
        | tail _ h => cases h
      | cons b rest =>
        rw [dedup_eq_cons_cons] at hx
        have hab : key a ≤ key b := (List.pairwise_cons.mp hpair).1 b List.mem_cons_self
        have htail : List.Pairwise (fun a b => key a ≤ key b) (b :: rest) :=
          (List.pairwise_cons.mp hpair).2
        by_cases heq : key a = key b
        · rw [ite_eq_left heq] at hx
          have hpair' : List.Pairwise (fun a b => key a ≤ key b) (a :: rest) :=
            List.Pairwise.cons (fun y hy =>
              (List.pairwise_cons.mp hpair).1 y (List.mem_cons_of_mem b hy))
              (List.pairwise_cons.mp htail).2
          obtain ⟨pre, post, hsplit, hpre⟩ :=
            ih (a :: rest) (by simp at hl ⊢; omega) hpair' x hx
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hsplit
            obtain ⟨rfl, hpost⟩ := hsplit
            exact ⟨[], b :: rest, rfl, by simp⟩
          | cons c pre =>
            simp only [List.cons_append, List.cons.injEq] at hsplit
            obtain ⟨rfl, hsplit⟩ := hsplit
            refine ⟨a :: b :: pre, post, by simp [hsplit], ?_⟩
            intro y hy
            cases hy with
            | head => exact hpre a List.mem_cons_self
            | tail _ hy =>
              cases hy with
              | head =>
                intro hky
                exact hpre a List.mem_cons_self (by rw [heq]; exact hky)
              | tail _ hy => exact hpre y (List.mem_cons_of_mem a hy)
        · rw [ite_eq_right heq] at hx
          cases hx with
          | head => exact ⟨[], b :: rest, rfl, by simp⟩
          | tail _ hx =>
            obtain ⟨pre, post, hsplit, hpre⟩ :=
              ih (b :: rest) (by simp at hl ⊢; omega) htail x hx
            refine ⟨a :: pre, post, by simp [hsplit], ?_⟩
            intro y hy
            cases hy with
            | head =>
              intro hky
              -- key a = key x and a before b, key a ≤ key b, key a ≠ key b
              -- x ∈ b :: rest sorted, so key b ≤ key x or x = b
              have hxmem : x ∈ b :: rest := dedup_mem key (b :: rest) x hx
              have hbx : key b ≤ key x := by
                cases hxmem with
                | head => exact Std.le_refl _
                | tail _ h => exact (List.pairwise_cons.mp htail).1 x h
              have hlt : key a < key b := Std.lt_of_le_of_ne hab heq
              rw [hky] at hlt
              exact absurd (Std.lt_of_lt_of_le hlt hbx) (List.lt_irrefl _)
            | tail _ hy => exact hpre y hy

theorem dedup_first (s : List α) :
    List.Pairwise (fun a b => key a ≤ key b) s →
    ∀ x : α, x ∈ sortDedup.dedup key s →
    ∃ pre post : List α, s = pre ++ x :: post ∧ ∀ y ∈ pre, key y ≠ key x :=
  dedup_first_aux key s.length s (Nat.le_refl _)

theorem result (l : List α) :
    sortDedup key (sortDedup key l) = sortDedup key l ∧
    (sortDedup key l).length = ((l.map key).dedup).length ∧
    (∀ x ∈ sortDedup key l, ∃ pre post : List α,
      l.mergeSort (fun a b => decide (key a ≤ key b)) = pre ++ x :: post ∧
      ∀ y ∈ pre, key y ≠ key x) := by
  refine ⟨?_, ?_, ?_⟩
  · show sortDedup.dedup key ((sortDedup key l).mergeSort
        fun a b => decide (key a ≤ key b)) = sortDedup key l
    rw [mergeSort_of_pairwise_lt key _ (out_pairwise_lt key l),
      dedup_of_pairwise_lt key _ (out_pairwise_lt key l)]
  · have hnodup : ((sortDedup key l).map key).Nodup := by
      have h := (out_pairwise_lt key l).map key (fun a b hab => hab)
      exact h.imp (fun {a b} hab hEq => by subst hEq; exact List.lt_irrefl a hab)
    have hmem : ∀ k : List UInt8, k ∈ (sortDedup key l).map key ↔ k ∈ (l.map key).dedup := by
      intro k
      simp only [List.mem_map, List.mem_dedup]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, out_mem key l x hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hky⟩ := out_key_mem key l x hx
        exact ⟨y, hy, hky⟩
    have hcard : ((sortDedup key l).map key).toFinset = ((l.map key).dedup).toFinset := by
      ext k; simp [hmem k]
    have h1 : ((sortDedup key l).map key).length =
        ((sortDedup key l).map key).toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    have h2 : ((l.map key).dedup).length = ((l.map key).dedup).toFinset.card :=
      (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
    rw [← List.length_map, h1, hcard, ← h2]
  · intro x hx
    exact dedup_first key _ (sorted_pairwise key l) x hx
end Contribution

#print axioms Contribution.result
set_option pp.all true in
#check @Contribution.result
