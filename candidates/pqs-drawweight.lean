import VCVio.OracleComp.Constructions.WithoutReplacement.Weighted
import Mathlib.Tactic

namespace Contribution

open scoped NNReal
open ProbComp

/-- Exhaustion regime missing upstream: `drawWeight_eq` prices the expected
drawn weight only when the pool holds at least `r` accepting positions.
When `r` exceeds the accepting count, `drawUntil` necessarily drains the
whole pool, so the expected drawn weight is exactly the total pool weight,
for every weight function. -/
private theorem drawWeight_eq_listWeight_of_countP_lt {S : Type}
    (accept : S → Bool) (w : S → ℝ≥0) (n : ℕ) :
    ∀ (r : ℕ) (l : List S), l.length = n → l.countP accept < r →
      drawWeight accept w r l = listWeight w l := by
  induction n with
  | zero =>
      intro r l hl _
      obtain rfl := List.length_eq_zero_iff.mp hl
      simp
  | succ n ih =>
      intro r l hl hr
      cases r with
      | zero => omega
      | succ s =>
          cases l with
          | nil => simp
          | cons x xs =>
              have hK : (x :: xs).countP accept < s + 1 := hr
              rw [drawWeight]
              have hterm : ∀ i : Fin (xs.length + 1),
                  w (x :: xs)[(i : ℕ)] +
                      drawWeight accept w
                        (if accept (x :: xs)[(i : ℕ)] then s else s + 1)
                        ((x :: xs).eraseIdx i)
                    = listWeight w (x :: xs) := by
                intro i
                have hi : (i : ℕ) < (x :: xs).length := by
                  simpa using i.isLt
                have hlen : ((x :: xs).eraseIdx i).length = n := by
                  rw [List.length_eraseIdx_of_lt hi]
                  omega
                have hdraw : drawWeight accept w
                      (if accept (x :: xs)[(i : ℕ)] then s else s + 1)
                      ((x :: xs).eraseIdx i)
                    = listWeight w ((x :: xs).eraseIdx i) := by
                  apply ih _ _ hlen
                  cases ha : accept (x :: xs)[(i : ℕ)] with
                  | false =>
                      simp only [Bool.false_eq_true, ite_false]
                      rw [List.countP_eraseIdx_of_neg hi ha]
                      exact hK
                  | true =>
                      simp only [ite_true]
                      have hc := List.countP_eraseIdx_of_pos hi ha
                      omega
                rw [hdraw, add_comm]
                exact listWeight_eraseIdx_add w (x :: xs) i hi
              simp_rw [hterm]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast
              exact mul_div_cancel_left₀ _
                (by positivity : ((xs.length : ℝ≥0) + 1) ≠ 0)

theorem result {S : Type} (accept : S → Bool) (w : S → ℝ≥0) (r : ℕ)
    (l : List S) :
    (r = 0 → drawWeight accept w r l = 0) ∧
    (1 ≤ r → r ≤ l.countP accept →
      drawWeight accept w r l =
        (r : ℝ≥0) / l.countP accept *
            listWeight (fun x => if accept x then w x else 0) l +
          (r : ℝ≥0) / (l.countP accept + 1) *
            listWeight (fun x => if !accept x then w x else 0) l) ∧
    (l.countP accept < r → drawWeight accept w r l = listWeight w l) ∧
    (drawWeight accept w r l = listWeight w l ↔
      l.countP accept < r ∨
        (r = l.countP accept ∧
          listWeight (fun x => if !accept x then w x else 0) l = 0) ∨
        listWeight w l = 0) := by
  set K := l.countP accept with hKdef
  set A := listWeight (fun x => if accept x then w x else 0) l with hAdef
  set D := listWeight (fun x => if !accept x then w x else 0) l with hDdef
  have htotal : listWeight w l = A + D :=
    listWeight_eq_ite_add_not accept w l
  have hexh : K < r → drawWeight accept w r l = listWeight w l :=
    fun h => drawWeight_eq_listWeight_of_countP_lt accept w l.length r l rfl h
  have hformula : r ≤ K →
      drawWeight accept w r l =
        (r : ℝ≥0) / K * A + (r : ℝ≥0) / (K + 1) * D :=
    fun h => drawWeight_eq accept w l.length r l rfl h
  refine ⟨fun h => by rw [h]; exact drawWeight_zero accept w l,
    fun _ h => hformula h, hexh, ?_⟩
  constructor
  · intro heq
    by_cases hr0 : r = 0
    · right; right
      rw [hr0, drawWeight_zero] at heq
      exact heq.symm
    · by_cases hKr : K < r
      · left; exact hKr
      · have hrK : r ≤ K := by omega
        have hr1 : 1 ≤ r := by omega
        rw [hformula hrK, htotal] at heq
        have hcoeffD : (r : ℝ≥0) / (K + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          exact_mod_cast (show r < K + 1 by omega)
        have hD0 : D = 0 := by
          by_contra hD
          have hDpos : 0 < D := pos_iff_ne_zero.mpr hD
          have hltD : (r : ℝ≥0) / (K + 1) * D < D := by
            calc (r : ℝ≥0) / (K + 1) * D < 1 * D :=
                  mul_lt_mul_of_pos_right hcoeffD hDpos
              _ = D := one_mul D
          have hleA : (r : ℝ≥0) / K * A ≤ A := by
            have hcoeffA : (r : ℝ≥0) / K ≤ 1 := by
              rw [div_le_one (by exact_mod_cast (show 0 < K by omega))]
              exact_mod_cast hrK
            calc (r : ℝ≥0) / K * A ≤ 1 * A :=
                  mul_le_mul_of_nonneg_right hcoeffA bot_le
              _ = A := one_mul A
          have : (r : ℝ≥0) / K * A + (r : ℝ≥0) / (K + 1) * D < A + D :=
            add_lt_add_of_le_of_lt hleA hltD
          exact absurd heq (ne_of_lt this)
        by_cases hrKeq : r = K
        · right; left; exact ⟨hrKeq, hD0⟩
        · right; right
          rw [htotal, hD0, add_zero]
          by_contra hA
          have hApos : 0 < A := pos_iff_ne_zero.mpr hA
          have hcoeffA : (r : ℝ≥0) / K < 1 := by
            rw [div_lt_one (by exact_mod_cast (show 0 < K by omega))]
            exact_mod_cast (show r < K by omega)
          have hltA : (r : ℝ≥0) / K * A < A := by
            calc (r : ℝ≥0) / K * A < 1 * A :=
                  mul_lt_mul_of_pos_right hcoeffA hApos
              _ = A := one_mul A
          rw [hD0, mul_zero, add_zero, add_zero] at heq
          exact absurd heq (ne_of_lt hltA)
  · rintro (hKr | ⟨hrKeq, hD0⟩ | htotal0)
    · exact hexh hKr
    · by_cases hK0 : K = 0
      · have hr0 : r = 0 := by omega
        have hA0 : A = 0 :=
          listWeight_ite_eq_zero_of_countP_eq_zero accept w l hK0
        rw [hr0, drawWeight_zero, htotal, hA0, hD0, add_zero]
      · rw [hformula (le_of_eq hrKeq), htotal, hD0, mul_zero, add_zero,
          add_zero, hrKeq]
        rw [div_self (by exact_mod_cast hK0 : (K : ℝ≥0) ≠ 0), one_mul]
    · have hle := drawWeight_le accept w l.length r l rfl
      rw [htotal0] at hle ⊢
      exact le_antisymm hle bot_le

end Contribution

#print axioms Contribution.result
