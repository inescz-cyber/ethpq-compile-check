import VCVio.OracleComp.Constructions.WithoutReplacement.Basic
import Mathlib.Tactic

namespace Contribution

variable {S : Type} {accept : S → Bool}

private theorem countP_le_of_subperm {d l : List S} (h : List.Subperm d l) :
    d.countP accept ≤ l.countP accept := by
  obtain ⟨t, hperm, hsublist⟩ := h
  have h1 : t.countP accept = d.countP accept := hperm.countP_eq accept
  have h2 : t.countP accept ≤ l.countP accept := hsublist.countP_le
  omega

private theorem countP_prefix_le {e d : List S} (h : List.IsPrefix e d) :
    e.countP accept ≤ d.countP accept := by
  obtain ⟨t, ht⟩ := h
  rw [← ht, List.countP_append]
  omega

private theorem prefix_append_cases {a b e : List S} (h : List.IsPrefix e (a ++ b)) :
    List.IsPrefix e a ∨ ∃ e₂, List.IsPrefix e₂ b ∧ e = a ++ e₂ := by
  induction a generalizing e with
  | nil =>
      right
      exact ⟨e, by simpa using h, by simp⟩
  | cons x a ih =>
      cases e with
      | nil =>
          left
          exact ⟨x :: a, by simp⟩
      | cons y e =>
          obtain ⟨t, ht⟩ := h
          simp only [List.cons_append, List.cons.injEq] at ht
          obtain ⟨rfl, ht'⟩ := ht
          rcases ih (e := e) ⟨t, ht'⟩ with h1 | ⟨e₂, h2, rfl⟩
          · left
            obtain ⟨t, ht⟩ := h1
            exact ⟨t, by simp [ht]⟩
          · right
            exact ⟨e₂, h2, by simp⟩

private theorem count_filter_add_count_filter_not [DecidableEq S]
    (l : List S) (a : S) :
    (l.filter (fun y => !accept y)).count a + (l.filter accept).count a =
      l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rcases eq_or_ne x a with rfl | hax
      · cases hx : accept x <;> simp [hx, ih, List.count_eq_zero_of_not_mem]
      · cases hx : accept x <;> simp [hx, hax, ih]

private theorem count_take_le [DecidableEq S] (l : List S) (n : ℕ) (a : S) :
    (l.take n).count a ≤ l.count a :=
  (List.take_sublist n l).count_le a

private theorem countP_eq_length_of_all {l : List S}
    (h : ∀ y ∈ l, accept y = true) : l.countP accept = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : accept x = true := h x (by simp)
      have hxs : ∀ y ∈ xs, accept y = true :=
        fun y hy => h y (List.mem_cons_of_mem x hy)
      simp [List.countP_cons, hx, ih hxs]

private theorem countP_eq_zero_of_all_false {l : List S}
    (h : ∀ y ∈ l, accept y = false) : l.countP accept = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : accept x = false := h x (by simp)
      have hxs : ∀ y ∈ xs, accept y = false :=
        fun y hy => h y (List.mem_cons_of_mem x hy)
      simp [List.countP_cons, hx, ih hxs]

private theorem count_eq_eraseIdx_add [DecidableEq S] {l : List S} {i : ℕ}
    (hi : i < l.length) (a : S) :
    l.count a = (l.eraseIdx i).count a + (if l[i] == a then 1 else 0) := by
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i l]
    rw [← List.getElem_cons_drop hi]
  have herase : l.eraseIdx i = l.take i ++ l.drop (i + 1) :=
    List.eraseIdx_eq_take_drop_succ ..
  calc l.count a = (l.take i ++ l[i] :: l.drop (i + 1)).count a :=
        congrArg (List.count a) hsplit
    _ = (l.eraseIdx i).count a + (if l[i] == a then 1 else 0) := by
        rw [herase]
        simp only [List.count_append, List.count_cons]
        omega

private theorem mem_support_drawUntil_iff (accept : S → Bool) (n : ℕ) :
    ∀ (r : ℕ) (l : List S), l.length = n → ∀ d : List S,
      d ∈ support (ProbComp.drawUntil accept r l) ↔
        List.Subperm d l ∧ d.countP accept = min r (l.countP accept) ∧
          (d.countP accept = r ∨ d.length = l.length) ∧
          ∀ e : List S, List.IsPrefix e d → e ≠ d → e.countP accept < r := by
  induction n with
  | zero =>
      intro r l hl d
      obtain rfl : l = [] := List.length_eq_zero_iff.mp hl
      constructor
      · intro hd
        cases r <;> simp [ProbComp.drawUntil_zero, ProbComp.drawUntil_nil] at hd
        · subst hd
          refine ⟨by simp, by simp, Or.inr rfl, ?_⟩
          intro e he hne
          simp at he
          exact absurd he hne
        · subst hd
          refine ⟨by simp, by simp, Or.inr rfl, ?_⟩
          intro e he hne
          simp at he
          exact absurd he hne
      · rintro ⟨hsub, -, -, -⟩
        have hd : d = [] := by
          have hlen := hsub.length_le
          simp at hlen
          exact hlen
        subst hd
        cases r <;> simp [ProbComp.drawUntil_zero, ProbComp.drawUntil_nil]
  | succ n ih =>
      intro r l hl d
      cases r with
      | zero =>
          constructor
          · intro hd
            rw [ProbComp.drawUntil_zero] at hd
            simp at hd
            subst hd
            refine ⟨by simp, by simp, Or.inl rfl, ?_⟩
            intro e he hne
            simp at he
            exact absurd he hne
          · rintro ⟨-, -, -, hpre⟩
            cases d with
            | nil => simp [ProbComp.drawUntil_zero]
            | cons y rest =>
                have h0 := hpre [] ⟨y :: rest, by simp⟩ (by simp)
                simp at h0
      | succ r =>
          obtain ⟨x, xs, rfl⟩ : ∃ x xs, l = x :: xs := by
            cases l with
            | nil => simp at hl
            | cons x xs => exact ⟨x, xs, rfl⟩
          have hxs : xs.length = n := by simpa using hl
          constructor
          · intro hd
            rw [ProbComp.drawUntil_cons, mem_support_bind_iff] at hd
            obtain ⟨i, -, hd⟩ := hd
            rw [support_map] at hd
            obtain ⟨rest, hrest, rfl⟩ := hd
            have hi : (i : ℕ) < (x :: xs).length := by simpa using i.isLt
            have hlen : ((x :: xs).eraseIdx i).length = n := by
              rw [List.length_eraseIdx_of_lt hi]
              simpa using hxs
            obtain ⟨hsub_rest, hcount_rest, hdisj_rest, hpre_rest⟩ :=
              (ih _ _ hlen rest).mp hrest
            have herase : ((x :: xs).eraseIdx i).countP accept =
                (x :: xs).countP accept -
                  (if accept ((x :: xs)[(i : ℕ)]) then 1 else 0) := by
              cases hacc : accept ((x :: xs)[(i : ℕ)]) with
              | false =>
                  simp [hacc, List.countP_eraseIdx_of_neg hi hacc]
              | true =>
                  have h := List.countP_eraseIdx_of_pos hi hacc
                  simp [hacc]
                  omega
            have hpool_ge : (if accept ((x :: xs)[(i : ℕ)]) then 1 else 0) ≤
                (x :: xs).countP accept := by
              cases hacc : accept ((x :: xs)[(i : ℕ)]) with
              | false => simp [hacc]
              | true =>
                  simp only [hacc, ite_true]
                  rw [List.countP_eq_length_filter]
                  exact List.length_pos_of_mem
                    (List.mem_filter.mpr ⟨List.getElem_mem hi, hacc⟩)
            have hcount_head :
                (((x :: xs)[(i : ℕ)]) :: rest).countP accept =
                  rest.countP accept +
                    (if accept ((x :: xs)[(i : ℕ)]) then 1 else 0) := by
              cases hacc : accept ((x :: xs)[(i : ℕ)]) <;>
                simp [List.countP_cons, hacc]
            refine ⟨?_, ?_, ?_, ?_⟩
            · classical
              rw [List.subperm_iff_count]
              intro a
              have hle := (List.subperm_iff_count.mp hsub_rest) a
              have hcount_l := count_eq_eraseIdx_add (l := x :: xs) hi a
              rw [List.count_cons]
              omega
            · rw [hcount_head]
              cases hacc : accept ((x :: xs)[(i : ℕ)]) with
              | false =>
                  simp only [hacc, Bool.false_eq_true, ite_false] at hcount_rest herase ⊢
                  omega
              | true =>
                  simp only [hacc, ite_true] at hcount_rest herase hpool_ge ⊢
                  omega
            · rcases hdisj_rest with h | h
              · left
                rw [hcount_head]
                cases hacc : accept ((x :: xs)[(i : ℕ)]) with
                | false =>
                    simp only [hacc, Bool.false_eq_true, ite_false] at h ⊢
                    omega
                | true =>
                    simp only [hacc, ite_true] at h ⊢
                    omega
              · right
                simp only [List.length_cons]
                omega
            · intro e he hne
              cases e with
              | nil => simp
              | cons z e' =>
                  obtain ⟨t, ht⟩ := he
                  simp only [List.cons_append, List.cons.injEq] at ht
                  obtain ⟨rfl, ht'⟩ := ht
                  have hpre : List.IsPrefix e' rest := ⟨t, ht'⟩
                  have hne' : e' ≠ rest := by
                    intro hEq
                    apply hne
                    rw [hEq]
                  have hlt := hpre_rest e' hpre hne'
                  have hcount_head' :
                      (((x :: xs)[(i : ℕ)]) :: e').countP accept =
                        e'.countP accept +
                          (if accept ((x :: xs)[(i : ℕ)]) then 1 else 0) := by
                    cases hacc : accept ((x :: xs)[(i : ℕ)]) <;>
                      simp [List.countP_cons, hacc]
                  rw [hcount_head']
                  cases hacc : accept ((x :: xs)[(i : ℕ)]) with
                  | false =>
                      simp only [hacc, Bool.false_eq_true, ite_false] at hlt ⊢
                      omega
                  | true =>
                      simp only [hacc, ite_true] at hlt ⊢
                      omega
          · rintro ⟨hsub, hcount, hdisj, hpre⟩
            cases d with
            | nil =>
                simp at hdisj
            | cons y rest =>
                have hy_mem : y ∈ x :: xs :=
                  hsub.subset (by simp)
                obtain ⟨i, hi, hyi⟩ := List.mem_iff_getElem.mp hy_mem
                have hlen : ((x :: xs).eraseIdx i).length = n := by
                  rw [List.length_eraseIdx_of_lt hi]
                  simpa using hxs
                have herase : ((x :: xs).eraseIdx i).countP accept =
                    (x :: xs).countP accept -
                      (if accept y then 1 else 0) := by
                  cases hacc : accept y with
                  | false =>
                      have hacc' : accept ((x :: xs)[i]) = false := by
                        rw [hyi]; exact hacc
                      simp [hacc, List.countP_eraseIdx_of_neg hi hacc']
                  | true =>
                      have hacc' : accept ((x :: xs)[i]) = true := by
                        rw [hyi]; exact hacc
                      have h := List.countP_eraseIdx_of_pos hi hacc'
                      simp [hacc]
                      omega
                have hpool_ge : (if accept y then 1 else 0) ≤
                    (x :: xs).countP accept := by
                  cases hacc : accept y with
                  | false => simp [hacc]
                  | true =>
                      simp only [hacc, ite_true]
                      rw [List.countP_eq_length_filter]
                      exact List.length_pos_of_mem
                        (List.mem_filter.mpr ⟨hy_mem, hacc⟩)
                rw [ProbComp.drawUntil_cons, mem_support_bind_iff]
                refine ⟨⟨i, by simpa using hi⟩, by simp, ?_⟩
                rw [support_map]
                refine ⟨rest, ?_, by rw [hyi]⟩
                have hgoal : rest ∈ support (ProbComp.drawUntil accept
                    (if accept y then r else r + 1) ((x :: xs).eraseIdx i)) := by
                  apply (ih _ _ hlen rest).mpr
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · classical
                    rw [List.subperm_iff_count]
                    intro a
                    have hle := (List.subperm_iff_count.mp hsub) a
                    have hcount_l := count_eq_eraseIdx_add (l := x :: xs) hi a
                    rw [hyi] at hcount_l
                    rw [List.count_cons] at hle
                    omega
                  · have hcount_head : (y :: rest).countP accept =
                        rest.countP accept + (if accept y then 1 else 0) := by
                      cases hacc : accept y <;> simp [List.countP_cons, hacc]
                    cases hacc : accept y with
                    | false =>
                        simp only [hacc, Bool.false_eq_true, ite_false] at hcount_head herase ⊢
                        omega
                    | true =>
                        simp only [hacc, ite_true] at hcount_head herase ⊢
                        omega
                  · have hcount_head : (y :: rest).countP accept =
                        rest.countP accept + (if accept y then 1 else 0) := by
                      cases hacc : accept y <;> simp [List.countP_cons, hacc]
                    rcases hdisj with h | h
                    · left
                      cases hacc : accept y with
                      | false =>
                          simp only [hacc, Bool.false_eq_true, ite_false] at hcount_head ⊢
                          omega
                      | true =>
                          simp only [hacc, ite_true] at hcount_head ⊢
                          omega
                    · right
                      simp only [List.length_cons] at h
                      omega
                  · intro e' he' hne'
                    have hlt := hpre (y :: e')
                      (by obtain ⟨t, ht⟩ := he'; exact ⟨t, by simp [ht]⟩)
                      (by
                        intro hEq
                        exact hne' (List.cons.inj hEq).2)
                    have hcount_head : (y :: e').countP accept =
                        e'.countP accept + (if accept y then 1 else 0) := by
                      cases hacc : accept y <;> simp [List.countP_cons, hacc]
                    cases hacc : accept y with
                    | false =>
                        simp only [hacc, Bool.false_eq_true, ite_false] at hcount_head ⊢
                        omega
                    | true =>
                        simp only [hacc, ite_true] at hcount_head ⊢
                        omega
                simpa only [hyi] using hgoal

theorem result {S : Type} (accept : S → Bool) (r : ℕ) (l : List S) :
    (∀ d : List S,
      d ∈ support (ProbComp.drawUntil accept r l) ↔
        List.Subperm d l ∧ d.countP accept = min r (l.countP accept) ∧
          (d.countP accept = r ∨ d.length = l.length) ∧
          ∀ e : List S, List.IsPrefix e d → e ≠ d → e.countP accept < r) ∧
    (∀ k : ℕ,
      (∃ d ∈ support (ProbComp.drawUntil accept r l), d.length = k) ↔
        (r = 0 ∧ k = 0) ∨
          (l.countP accept < r ∧ k = l.length) ∨
          (1 ≤ r ∧ r ≤ l.countP accept ∧ r ≤ k ∧
            k ≤ r + (l.length - l.countP accept))) := by
  have hiff : ∀ d : List S,
      d ∈ support (ProbComp.drawUntil accept r l) ↔
        List.Subperm d l ∧ d.countP accept = min r (l.countP accept) ∧
          (d.countP accept = r ∨ d.length = l.length) ∧
          ∀ e : List S, List.IsPrefix e d → e ≠ d → e.countP accept < r :=
    fun d => mem_support_drawUntil_iff accept l.length r l rfl d
  refine ⟨hiff, ?_⟩
  intro k
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hsub, hcount, hdisj, hpre⟩ := (hiff d).mp hd
    by_cases hr : r = 0
    · subst hr
      left
      refine ⟨rfl, ?_⟩
      cases d with
      | nil => rfl
      | cons y rest =>
          have h0 := hpre [] ⟨y :: rest, by simp⟩ (by simp)
          simp at h0
    · by_cases hG : l.countP accept < r
      · right; left
        refine ⟨hG, ?_⟩
        rcases hdisj with h | h
        · omega
        · exact h
      · right; right
        have hr1 : 1 ≤ r := by omega
        have hrG : r ≤ l.countP accept := by omega
        have hcount_d : d.countP accept = r := by omega
        have hrej_le : d.countP (fun y => !accept y) ≤
            l.countP (fun y => !accept y) :=
          countP_le_of_subperm hsub
        have hlen_d : d.length =
            d.countP accept + d.countP (fun y => !accept y) := by
          have h := List.length_eq_countP_add_countP accept (l := d)
          simpa using h
        have hlen_l : l.length =
            l.countP accept + l.countP (fun y => !accept y) := by
          have h := List.length_eq_countP_add_countP accept (l := l)
          simpa using h
        refine ⟨hr1, hrG, by omega, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hG, rfl⟩ | ⟨hr1, hrG, hk1, hk2⟩)
    · exact ⟨[], by simp [ProbComp.drawUntil_zero], rfl⟩
    · refine ⟨l, (hiff l).mpr ⟨List.Subperm.refl l, by omega, Or.inr rfl, ?_⟩, rfl⟩
      intro e he _
      have hle : e.countP accept ≤ l.countP accept := countP_prefix_le he
      omega
    · -- Construct rejects first, then the r-th accept stops the loop.
      set rej := l.filter (fun y => !accept y) with hrej_def
      set acc := l.filter accept with hacc_def
      have hacc_len : acc.length = l.countP accept := by
        rw [hacc_def, List.countP_eq_length_filter]
      have hrej_len : rej.length = l.length - l.countP accept := by
        have hlen_l : l.length =
            l.countP accept + l.countP (fun y => !accept y) := by
          have h := List.length_eq_countP_add_countP accept (l := l)
          simpa using h
        have h1 : rej.length = l.countP (fun y => !accept y) := by
          rw [hrej_def, List.countP_eq_length_filter]
        omega
      refine ⟨rej.take (k - r) ++ acc.take r, ?_, ?_⟩
      · apply (hiff _).mpr
        have hrej_all_false : ∀ y ∈ rej.take (k - r), accept y = false := by
          intro y hy
          have hy_rej : y ∈ rej := List.mem_of_mem_take hy
          rw [hrej_def, List.mem_filter] at hy_rej
          cases h : accept y with
          | false => rfl
          | true => simp [h] at hy_rej
        have hacc_all_true : ∀ y ∈ acc.take r, accept y = true := by
          intro y hy
          have hy_acc : y ∈ acc := List.mem_of_mem_take hy
          rw [hacc_def, List.mem_filter] at hy_acc
          exact hy_acc.2
        have hcount_rej : (rej.take (k - r)).countP accept = 0 :=
          countP_eq_zero_of_all_false hrej_all_false
        have hcount_acc : (acc.take r).countP accept = r := by
          rw [countP_eq_length_of_all hacc_all_true,
            List.length_take_of_le (by omega)]
        refine ⟨?_, ?_, ?_, ?_⟩
        · classical
          rw [List.subperm_iff_count]
          intro a
          rw [List.count_append]
          have h1 : (rej.take (k - r)).count a ≤ rej.count a :=
            count_take_le rej (k - r) a
          have h2 : (acc.take r).count a ≤ acc.count a :=
            count_take_le acc r a
          have h3 := count_filter_add_count_filter_not (accept := accept) l a
          rw [← hrej_def, ← hacc_def] at h3
          omega
        · rw [List.countP_append, hcount_rej, hcount_acc]
          omega
        · left
          rw [List.countP_append, hcount_rej, hcount_acc, zero_add]
        · intro e he hne
          rcases prefix_append_cases he with h1 | ⟨e₂, h2, rfl⟩
          · have hle : e.countP accept ≤ (rej.take (k - r)).countP accept :=
              countP_prefix_le h1
            omega
          · rw [List.countP_append, hcount_rej, zero_add]
            have hcount_e₂ : e₂.countP accept = e₂.length :=
              countP_eq_length_of_all (fun y hy =>
                hacc_all_true y (by
                  obtain ⟨t, ht⟩ := h2
                  rw [← ht]
                  exact List.mem_append_left t hy))
            have hlen_le : e₂.length ≤ (acc.take r).length :=
              List.IsPrefix.length_le h2
            rw [List.length_take_of_le (by omega)] at hlen_le
            have hlen_lt : e₂.length < r := by
              by_contra hcon
              have hlen_eq : e₂.length = r := by omega
              have he₂ : e₂ = acc.take r := by
                obtain ⟨t, ht⟩ := h2
                have ht_len : t.length = 0 := by
                  have h := congrArg List.length ht
                  simp only [List.length_append, hlen_eq,
                    List.length_take_of_le (show r ≤ acc.length by omega)] at h
                  omega
                obtain rfl : t = [] := List.length_eq_zero_iff.mp ht_len
                simpa using ht
              apply hne
              rw [he₂]
            omega
      · rw [List.length_append, List.length_take_of_le (by omega),
          List.length_take_of_le (by omega)]
        omega

#print axioms result
