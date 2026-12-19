import Security.CostMachine
import Mathlib.Tactic
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Range

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open LeanVM.CostMachine

namespace Aux

theorem xor_swap_middle (x y z : Nat) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← Nat.xor_assoc, Nat.xor_comm x y, Nat.xor_assoc]


theorem aux_out_xor : ∀ (fuel a b out : Nat),
    carrylessAux fuel a b out = out ^^^ carrylessAux fuel a b 0 := by
  intro fuel
  induction fuel with
  | zero => intro a b out; simp [carrylessAux]
  | succ fuel ih =>
    intro a b out
    by_cases hb : b = 0
    · subst hb; simp [carrylessAux]
    · have e1 : carrylessAux (fuel + 1) a b out
          = carrylessAux fuel (a <<< 1) (b >>> 1)
              (if b % 2 = 1 then out ^^^ a else out) := by
        simp only [carrylessAux, hb, ↓reduceIte]
      have e2 : carrylessAux (fuel + 1) a b 0
          = carrylessAux fuel (a <<< 1) (b >>> 1)
              (if b % 2 = 1 then a else 0) := by
        simp only [carrylessAux, hb, ↓reduceIte, Nat.zero_xor]
      rw [e1, e2, ih, ih]
      by_cases hodd : b % 2 = 1 <;> simp only [hodd, ↓reduceIte, Nat.zero_xor]
      · rw [ih (a <<< 1) (b >>> 1) a]
        simp [Nat.xor_assoc, xor_swap_middle]

theorem shiftRight_one_lt (b : Nat) (hb : 1 ≤ b) : b >>> 1 < 2 ^ (b - 1) := by
  have hlt : b < 2 ^ b := Nat.lt_two_pow_self
  have hpow : 2 ^ b = 2 ^ (b - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hb]
    rw [pow_succ]
  rw [Nat.shiftRight_eq_div_pow]
  simp only [pow_one]
  omega

theorem aux_zero_b : ∀ (fuel a out : Nat), carrylessAux fuel a 0 out = out := by
  intro fuel a out
  cases fuel with
  | zero => rfl
  | succ fuel => simp [carrylessAux]

theorem aux_invariant : ∀ (fuel1 fuel2 a b out : Nat),
    b < 2 ^ fuel1 → b < 2 ^ fuel2 →
    carrylessAux fuel1 a b out = carrylessAux fuel2 a b out := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 a b out hb1 hb2
    interval_cases b
    simp [carrylessAux, aux_zero_b]
  | succ fuel1 ih =>
    intro fuel2 a b out hb1 hb2
    by_cases hb0 : b = 0
    · subst hb0; simp [aux_zero_b]
    · cases fuel2 with
      | zero =>
        simp at hb2
        omega
      | succ fuel2 =>
        have hlt1 : b >>> 1 < 2 ^ fuel1 := by
          have hpow : (2 : Nat) ^ (fuel1 + 1) = 2 ^ fuel1 * 2 := pow_succ 2 fuel1
          rw [Nat.shiftRight_eq_div_pow]
          simp only [pow_one]
          omega
        have hlt2 : b >>> 1 < 2 ^ fuel2 := by
          have hpow : (2 : Nat) ^ (fuel2 + 1) = 2 ^ fuel2 * 2 := pow_succ 2 fuel2
          rw [Nat.shiftRight_eq_div_pow]
          simp only [pow_one]
          omega
        simp only [carrylessAux, hb0, ↓reduceIte]
        exact ih fuel2 (a <<< 1) (b >>> 1) _ hlt1 hlt2

theorem aux_eq_of_lt (fuel a b out : Nat) (hb : b < 2 ^ fuel) :
    carrylessAux fuel a b out = out ^^^ carryless a b := by
  have hb2 : b < 2 ^ b := Nat.lt_two_pow_self
  rw [aux_out_xor, aux_invariant fuel b a b 0 hb hb2]
  congr 1
  show carrylessAux b a b 0 = carryless a b
  rw [carryless]

theorem carryless_rec (a b : Nat) (hb : b ≠ 0) :
    carryless a b
      = (if b % 2 = 1 then a else 0) ^^^ carryless (a <<< 1) (b >>> 1) := by
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
  have e1 : carryless a b
      = carrylessAux (b - 1) (a <<< 1) (b >>> 1)
          (if b % 2 = 1 then a else 0) := by
    show carrylessAux b a b 0 = _
    nth_rewrite 1 [show b = (b - 1) + 1 by omega]
    simp only [carrylessAux, hb, ↓reduceIte, Nat.zero_xor]
  rw [e1, aux_out_xor, aux_eq_of_lt (b - 1) (a <<< 1) (b >>> 1) 0
    (shiftRight_one_lt b hb1)]
  simp

theorem carryless_zero_right (a : Nat) : carryless a 0 = 0 := rfl

theorem carryless_zero_left : ∀ b : Nat, carryless 0 b = 0 := by
  intro b
  have h : ∀ fuel out : Nat, carrylessAux fuel 0 b out = out := by
    intro fuel
    induction fuel generalizing b with
    | zero => intro out; rfl
    | succ fuel ih =>
      intro out
      by_cases hb : b = 0
      · subst hb; simp [carrylessAux]
      · simp only [carrylessAux, hb, ↓reduceIte]
        by_cases hodd : b % 2 = 1 <;> simp [hodd, ih]
  exact h b 0

theorem carryless_one_right (a : Nat) : carryless a 1 = a := by
  simp [carryless, carrylessAux]

theorem xor_shiftLeft_one (x y : Nat) : (x ^^^ y) <<< 1 = (x <<< 1) ^^^ (y <<< 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_xor, Nat.testBit_shiftLeft]
  | succ i => simp [Nat.testBit_xor, Nat.testBit_shiftLeft]

theorem shiftLeft_carryless : ∀ (b a : Nat),
    carryless (a <<< 1) b = (carryless a b) <<< 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a
    by_cases hb : b = 0
    · subst hb; simp [carryless_zero_right]
    · have hlt : b >>> 1 < b := by
        rw [Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by norm_num)
      rw [carryless_rec _ _ hb, carryless_rec _ _ hb, ih _ hlt (a <<< 1),
        xor_shiftLeft_one]
      by_cases hodd : b % 2 = 1 <;> simp [hodd]

theorem distrib_left : ∀ (b a₁ a₂ : Nat),
    carryless (a₁ ^^^ a₂) b = carryless a₁ b ^^^ carryless a₂ b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a₁ a₂
    by_cases hb : b = 0
    · subst hb; simp [carryless_zero_right]
    · have hlt : b >>> 1 < b := by
        rw [Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by norm_num)
      rw [carryless_rec _ _ hb, carryless_rec _ _ hb, carryless_rec _ _ hb,
        xor_shiftLeft_one, ih _ hlt]
      by_cases hodd : b % 2 = 1 <;>
        simp [hodd, Nat.xor_assoc, xor_swap_middle]

theorem decomp_one (b : Nat) : b = ((b >>> 1) <<< 1) ^^^ (b % 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    have h : b % 2 < 2 := Nat.mod_lt b (by norm_num)
    interval_cases h2 : b % 2 <;> simp [Nat.testBit_xor, Nat.testBit_shiftLeft,
      Nat.testBit_zero, h2]
  | succ i =>
    have hlt : b % 2 < 2 ^ (i + 1) := by
      have h1 : b % 2 < 2 := Nat.mod_lt b (by norm_num)
      have h2 : (2 : Nat) ≤ 2 ^ (i + 1) := by
        calc (2 : Nat) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    simp [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_lt_two_pow hlt, Nat.add_comm]

theorem carryless_one_left : ∀ b : Nat, carryless 1 b = b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    by_cases hb : b = 0
    · subst hb; simp [carryless_zero_right]
    · have hlt : b >>> 1 < b := by
        rw [Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by norm_num)
      have h2 : carryless ((1 : Nat) <<< 1) (b >>> 1) = (b >>> 1) <<< 1 := by
        rw [shiftLeft_carryless, ih _ hlt]
      rw [carryless_rec _ _ hb, h2]
      conv_rhs => rw [decomp_one b]
      by_cases hodd : b % 2 = 1
      · simp [hodd, Nat.xor_comm]
      · have h0 : b % 2 = 0 := by
          have := Nat.mod_two_eq_zero_or_one b
          omega
        simp [hodd, h0]

theorem carryless_comm : ∀ (b a : Nat), carryless a b = carryless b a := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a
    by_cases hb : b = 0
    · subst hb; simp [carryless_zero_right, carryless_zero_left]
    · have hlt : b >>> 1 < b := by
        rw [Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by norm_num)
      have hdecomp := decomp_one b
      conv_rhs => rw [hdecomp]
      rw [carryless_rec _ _ hb, distrib_left, shiftLeft_carryless, ih _ hlt a,
        shiftLeft_carryless]
      by_cases hodd : b % 2 = 1
      · simp [hodd, carryless_one_left, Nat.xor_comm]
      · have h0 : b % 2 = 0 := by
          have := Nat.mod_two_eq_zero_or_one b
          omega
        simp [hodd, h0, carryless_zero_left]

theorem distrib_right (a b c : Nat) :
    carryless a (b ^^^ c) = carryless a b ^^^ carryless a c := by
  rw [carryless_comm (b ^^^ c) a, distrib_left, carryless_comm a b,
    carryless_comm a c]

theorem carryless_assoc : ∀ (c a b : Nat),
    carryless (carryless a b) c = carryless a (carryless b c) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro a b
    by_cases hc : c = 0
    · subst hc; simp [carryless_zero_right]
    · have hlt : c >>> 1 < c := by
        rw [Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hc) (by norm_num)
      have hleft : carryless ((carryless a b) <<< 1) (c >>> 1)
          = (carryless a (carryless b (c >>> 1))) <<< 1 := by
        rw [shiftLeft_carryless, ih _ hlt a b]
      have hright : carryless a (carryless (b <<< 1) (c >>> 1))
          = (carryless a (carryless b (c >>> 1))) <<< 1 := by
        rw [shiftLeft_carryless, carryless_comm ((carryless b (c >>> 1)) <<< 1) a,
          shiftLeft_carryless, carryless_comm a (carryless b (c >>> 1))]
      rw [carryless_rec _ _ hc, carryless_rec b c hc, distrib_right, hleft, hright]
      by_cases hodd : c % 2 = 1
      · simp [hodd, Nat.xor_comm]
      · simp [hodd, carryless_zero_right]

theorem carryless_pow_two_right : ∀ (k a : Nat),
    carryless a (2 ^ k) = a <<< k := by
  intro k
  induction k with
  | zero => intro a; simp [carryless_one_right]
  | succ k ih =>
    intro a
    have h2 : (2 : Nat) ^ (k + 1) = (2 ^ k) <<< 1 := by
      rw [Nat.shiftLeft_eq, pow_succ]
      ring
    rw [h2, carryless_comm ((2 ^ k) <<< 1) a, shiftLeft_carryless,
      carryless_comm a (2 ^ k), ih]
    simp only [Nat.shiftLeft_eq, pow_succ, pow_zero, pow_one, Nat.mul_assoc]

/-- The parity count of set-bit pairs, as spelled in the statement. -/
def parity (a b i : Nat) : Nat :=
  ((List.range (i + 1)).filter fun j => a.testBit j && b.testBit (i - j)).length

theorem parity_rec (a b i : Nat) :
    parity a b i
      = parity (a <<< 1) (b >>> 1) i + (if a.testBit i && b.testBit 0 then 1 else 0) := by
  set q : Nat → Bool := fun j => a.testBit j && b.testBit (i - j) with hq
  have h1 : parity a b i
      = ((List.range i).filter q).length + (if q i then 1 else 0) := by
    rw [parity, List.range_succ, List.filter_append, List.length_append, ← hq]
    by_cases hi : q i <;> simp [hi]
  have h2 : parity (a <<< 1) (b >>> 1) i = ((List.range i).filter q).length := by
    rw [parity, List.range_succ_eq_map]
    have h0 : ((a <<< 1).testBit 0 && (b >>> 1).testBit (i - 0)) = false := by
      simp [Nat.testBit_shiftLeft]
    rw [List.filter_cons_of_neg (by simp [h0]), List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro j hj
    rw [List.mem_range] at hj
    have hidx : 1 + (i - (j + 1)) = i - j := by omega
    simp only [Function.comp_apply, hq, Nat.succ_eq_add_one]
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hidx]
    simp
  rw [h1, h2]
  congr 1
  by_cases hi : a.testBit i && b.testBit 0 <;> simp [hi, hq]

theorem aux_testBit : ∀ (fuel a b out i : Nat), b < 2 ^ fuel →
    (carrylessAux fuel a b out).testBit i
      = Bool.xor (out.testBit i) (decide (parity a b i % 2 = 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b out i hb
    interval_cases b
    simp [carrylessAux, parity]
  | succ fuel ih =>
    intro a b out i hb
    by_cases hb0 : b = 0
    · subst hb0
      simp [carrylessAux, parity]
    · have hlt : b >>> 1 < 2 ^ fuel := by
        have hpow : (2 : Nat) ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        rw [Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        omega
      have e1 : carrylessAux (fuel + 1) a b out
          = carrylessAux fuel (a <<< 1) (b >>> 1)
              (if b % 2 = 1 then out ^^^ a else out) := by
        simp only [carrylessAux, hb0, ↓reduceIte]
      rw [e1, ih _ _ _ _ hlt]
      conv_rhs => rw [parity_rec]
      have hbit : (if b % 2 = 1 then out ^^^ a else out).testBit i
          = Bool.xor (out.testBit i) (decide (a.testBit i && b.testBit 0)) := by
        by_cases hbodd : b.testBit 0 = true
        · have hmod : b % 2 = 1 := by
            have := Nat.testBit_zero b
            rw [hbodd] at this
            exact of_decide_eq_true this.symm
          simp [hmod, hbodd, Nat.testBit_xor]
        · have hmod : b % 2 ≠ 1 := by
            intro h
            apply hbodd
            rw [Nat.testBit_zero, h]
            rfl
          simp [hmod, hbodd]
      rw [hbit]
      have hpar := Nat.mod_two_eq_zero_or_one (parity (a <<< 1) (b >>> 1) i)
      cases ha : a.testBit i <;> cases hb0' : b.testBit 0 <;>
        rcases hpar with h | h <;>
        simp [ha, hb0', h, Bool.xor_assoc,
          show (parity (a <<< 1) (b >>> 1) i + 1) % 2
            = if parity (a <<< 1) (b >>> 1) i % 2 = 0 then 1 else 0 by
            by_cases hp : parity (a <<< 1) (b >>> 1) i % 2 = 0 <;> simp [hp] <;> omega]

theorem carryless_testBit (a b i : Nat) :
    (carryless a b).testBit i = decide (parity a b i % 2 = 1) := by
  have h := aux_testBit b a b 0 i Nat.lt_two_pow_self
  simpa [carryless] using h

theorem aux_lt : ∀ (fuel a b out p q r : Nat),
    a < 2 ^ p → b < 2 ^ q → out < 2 ^ r →
    carrylessAux fuel a b out < 2 ^ (max r (p + q - 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b out p q r _ _ hout
    exact lt_of_lt_of_le hout
      (Nat.pow_le_pow_right (by norm_num) (le_max_left r _))
  | succ fuel ih =>
    intro a b out p q r ha hb hout
    by_cases hb0 : b = 0
    · subst hb0
      simp only [carrylessAux, ↓reduceIte]
      exact lt_of_lt_of_le hout
        (Nat.pow_le_pow_right (by norm_num) (le_max_left r _))
    · have hq : 1 ≤ q := by
        by_contra h
        interval_cases q
        simp at hb
        exact hb0 hb
      have e1 : carrylessAux (fuel + 1) a b out
          = carrylessAux fuel (a <<< 1) (b >>> 1)
              (if b % 2 = 1 then out ^^^ a else out) := by
        simp only [carrylessAux, hb0, ↓reduceIte]
      rw [e1]
      have ha' : a <<< 1 < 2 ^ (p + 1) := by
        rw [Nat.shiftLeft_eq, pow_succ]
        have : a * 2 < 2 ^ p * 2 := by omega
        omega
      have hb' : b >>> 1 < 2 ^ (q - 1) := by
        have hpow : (2 : Nat) ^ q = 2 ^ (q - 1) * 2 := by
          conv_lhs => rw [← Nat.sub_add_cancel hq]
          rw [pow_succ]
        rw [Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        omega
      have hout' : (if b % 2 = 1 then out ^^^ a else out) < 2 ^ (max r p) := by
        by_cases hodd : b % 2 = 1
        · rw [if_pos hodd]
          apply Nat.xor_lt_two_pow
          · exact lt_of_lt_of_le hout
              (Nat.pow_le_pow_right (by norm_num) (le_max_left r p))
          · exact lt_of_lt_of_le ha
              (Nat.pow_le_pow_right (by norm_num) (le_max_right r p))
        · rw [if_neg hodd]
          exact lt_of_lt_of_le hout
            (Nat.pow_le_pow_right (by norm_num) (le_max_left r p))
      have h := ih _ _ _ _ _ _ ha' hb' hout'
      have hmax : max (max r p) (p + 1 + (q - 1) - 1) = max r (p + q - 1) := by
        omega
      rwa [hmax] at h

theorem pow_log2_le (x : Nat) (hx : x ≠ 0) : 2 ^ x.log2 ≤ x :=
  (Nat.le_log2 hx).mp (Nat.le_refl _)

theorem lt_pow_succ_log2' (x : Nat) (hx : 0 < x) : x < 2 ^ (x.log2 + 1) :=
  (Nat.log2_lt (Nat.ne_of_gt hx)).mp (Nat.lt_succ_self _)

theorem log2_unique' (x k : Nat) (hx : 0 < x) (h1 : 2 ^ k ≤ x)
    (h2 : x < 2 ^ (k + 1)) : x.log2 = k :=
  Nat.le_antisymm (by have h := (Nat.log2_lt (Nat.ne_of_gt hx)).mpr h2; omega)
    ((Nat.le_log2 (Nat.ne_of_gt hx)).mpr h1)

theorem carryless_lt (a b : Nat) :
    carryless a b < 2 ^ (a.log2 + b.log2 + 1) := by
  have ha : a < 2 ^ (a.log2 + 1) := by
    by_cases h : a = 0
    · subst h; simp
    · exact lt_pow_succ_log2' _ (Nat.pos_of_ne_zero h)
  have hb : b < 2 ^ (b.log2 + 1) := by
    by_cases h : b = 0
    · subst h; simp
    · exact lt_pow_succ_log2' _ (Nat.pos_of_ne_zero h)
  have h := aux_lt b a b 0 (a.log2 + 1) (b.log2 + 1) 0 ha hb (by simp)
  have hmax : max 0 (a.log2 + 1 + (b.log2 + 1) - 1) = a.log2 + b.log2 + 1 := by
    omega
  rwa [hmax] at h

theorem log2_shiftLeft_one (a : Nat) (ha : a ≠ 0) :
    (a <<< 1).log2 = a.log2 + 1 := by
  apply log2_unique'
  · rw [Nat.shiftLeft_eq]; simp only [pow_one]; omega
  · rw [Nat.shiftLeft_eq, pow_succ]
    have h := pow_log2_le _ ha
    simp only [pow_one]
    omega
  · rw [Nat.shiftLeft_eq]
    have h := lt_pow_succ_log2' _ (Nat.pos_of_ne_zero ha)
    have hpow : (2 : Nat) ^ (a.log2 + 1 + 1) = 2 ^ (a.log2 + 1) * 2 := pow_succ 2 _
    simp only [pow_one]
    omega

theorem log2_shiftRight_one (b : Nat) (hb : 2 ≤ b) :
    (b >>> 1).log2 = b.log2 - 1 := by
  have hb0 : b ≠ 0 := by omega
  have hlog : 1 ≤ b.log2 := by
    by_contra h
    interval_cases h2 : b.log2
    · have := lt_pow_succ_log2' _ (Nat.pos_of_ne_zero hb0)
      rw [h2] at this
      simp at this
      omega
  apply log2_unique'
  · omega
  · have h := pow_log2_le _ hb0
    have hpow : (2 : Nat) ^ b.log2 = 2 ^ (b.log2 - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hlog]
      rw [pow_succ]
    rw [Nat.shiftRight_eq_div_pow]
    simp only [pow_one]
    omega
  · have h := lt_pow_succ_log2' _ (Nat.pos_of_ne_zero hb0)
    have hpow1 : (2 : Nat) ^ (b.log2 + 1) = 2 ^ b.log2 * 2 := pow_succ 2 _
    have hpow2 : (2 : Nat) ^ (b.log2 - 1 + 1) = 2 ^ b.log2 := by
      rw [Nat.sub_add_cancel hlog]
    rw [hpow2, Nat.shiftRight_eq_div_pow]
    simp only [pow_one]
    omega

theorem testBit_log2 (x : Nat) (hx : x ≠ 0) : x.testBit x.log2 = true := by
  have h1 : 2 ^ x.log2 ≤ x := pow_log2_le _ hx
  have h2 : x < 2 ^ (x.log2 + 1) := lt_pow_succ_log2' _ (Nat.pos_of_ne_zero hx)
  have hpow : (2 : Nat) ^ (x.log2 + 1) = 2 ^ x.log2 * 2 := pow_succ 2 _
  have hdiv : x / 2 ^ x.log2 = 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, hdiv]
  rfl

theorem log2_carryless : ∀ (b a : Nat), a ≠ 0 → b ≠ 0 →
    (carryless a b).log2 = a.log2 + b.log2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a ha hb
    by_cases hb1 : b = 1
    · subst hb1
      simp [carryless_one_right]
    · have hb2 : 2 ≤ b := by omega
      have hlt : b >>> 1 < b := by
        rw [Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by norm_num)
      have hb' : b >>> 1 ≠ 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        omega
      have ha' : a <<< 1 ≠ 0 := by
        rw [Nat.shiftLeft_eq]
        simp [ha]
      have hlogx : (carryless (a <<< 1) (b >>> 1)).log2 = a.log2 + b.log2 := by
        rw [ih _ hlt _ ha' hb', log2_shiftLeft_one a ha, log2_shiftRight_one b hb2]
        have hlogb : 1 ≤ b.log2 := by
          by_contra h
          interval_cases h2 : b.log2
          have := lt_pow_succ_log2' _ (Nat.pos_of_ne_zero hb)
          rw [h2] at this
          simp at this
          omega
        omega
      have hlogb : 1 ≤ b.log2 := by
        by_contra h
        interval_cases h2 : b.log2
        have := lt_pow_succ_log2' _ (Nat.pos_of_ne_zero hb)
        rw [h2] at this
        simp at this
        omega
      have hxne : carryless (a <<< 1) (b >>> 1) ≠ 0 := by
        intro hzero
        rw [hzero] at hlogx
        simp at hlogx
        omega
      have hxbit : (carryless (a <<< 1) (b >>> 1)).testBit (a.log2 + b.log2)
          = true := by
        rw [← hlogx]
        exact testBit_log2 _ hxne
      have hbitfalse : (if b % 2 = 1 then a else 0).testBit (a.log2 + b.log2)
          = false := by
        by_cases hodd : b % 2 = 1
        · rw [if_pos hodd]
          apply Nat.testBit_lt_two_pow
          have h1 := lt_pow_succ_log2' _ (Nat.pos_of_ne_zero ha)
          have h2 : (2 : Nat) ^ (a.log2 + 1) ≤ 2 ^ (a.log2 + b.log2) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · rw [if_neg hodd]
          simp
      rw [carryless_rec _ _ hb]
      have hlower : 2 ^ (a.log2 + b.log2)
          ≤ (if b % 2 = 1 then a else 0) ^^^ carryless (a <<< 1) (b >>> 1) := by
        by_contra hlt2
        push_neg at hlt2
        have hbit := Nat.testBit_lt_two_pow hlt2
        rw [Nat.testBit_xor, hbitfalse, hxbit] at hbit
        simp at hbit
      have hupper : (if b % 2 = 1 then a else 0) ^^^ carryless (a <<< 1) (b >>> 1)
          < 2 ^ (a.log2 + b.log2 + 1) := by
        have hbound := carryless_lt a b
        rw [carryless_rec _ _ hb] at hbound
        exact hbound
      exact log2_unique' _ _ (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hlower)
        hlower hupper

theorem carryless_ne_zero (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) :
    carryless a b ≠ 0 := by
  intro hzero
  have h := log2_carryless b a ha hb
  rw [hzero] at h
  simp at h
  by_cases ha1 : a = 1
  · subst ha1
    simp [carryless_one_left] at hzero
    exact hb hzero
  · have hloga : 1 ≤ a.log2 := by
      by_contra hh
      interval_cases h2 : a.log2
      have := lt_pow_succ_log2' _ (Nat.pos_of_ne_zero ha)
      rw [h2] at this
      simp at this
      omega
    omega

theorem aux_fuel_exact : ∀ (fuel a b out : Nat),
    carrylessAux fuel a b out = out ^^^ carryless a (b % 2 ^ fuel) := by
  intro fuel a b out
  have hmod : b % 2 ^ fuel < 2 ^ fuel :=
    Nat.mod_lt b (Nat.two_pow_pos fuel)
  rw [aux_out_xor]
  congr 1
  have key : carryless a (b % 2 ^ fuel) = carrylessAux fuel a (b % 2 ^ fuel) 0 := by
    rw [aux_eq_of_lt fuel a (b % 2 ^ fuel) 0 hmod]
    simp
  rw [key]
  clear hmod key
  induction fuel generalizing a b with
  | zero => simp [carrylessAux]
  | succ fuel ih =>
    by_cases hb : b = 0
    · subst hb; simp [carrylessAux]
    · have hmod0 : b % 2 ^ (fuel + 1) ≠ 0 ∨ b % 2 = 0 := by
        by_cases h : b % 2 = 0
        · exact Or.inr h
        · left
          intro hzero
          have hdvd : (2 : Nat) ∣ 2 ^ (fuel + 1) := by
            rw [pow_succ]
            exact ⟨2 ^ fuel, by ring⟩
          have := Nat.mod_mod_of_dvd b hdvd
          rw [hzero] at this
          simp at this
          exact h this.symm
      have hbit : (b % 2 ^ (fuel + 1)) % 2 = b % 2 := by
        have hdvd : (2 : Nat) ∣ 2 ^ (fuel + 1) := by
          rw [pow_succ]
          exact ⟨2 ^ fuel, by ring⟩
        exact Nat.mod_mod_of_dvd b hdvd
      have hshift : (b % 2 ^ (fuel + 1)) >>> 1 = (b >>> 1) % 2 ^ fuel := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        simp only [pow_one]
        have hpow : (2 : Nat) ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        have hdecomp : b = 2 * (b / 2) + b % 2 := by omega
        have hq : b / 2 = 2 ^ fuel * ((b / 2) / 2 ^ fuel) + (b / 2) % 2 ^ fuel := by
          exact (Nat.div_add_mod (b / 2) (2 ^ fuel)).symm
        have hr : (b / 2) % 2 ^ fuel < 2 ^ fuel :=
          Nat.mod_lt _ (Nat.two_pow_pos fuel)
        have hmod2 : b % 2 < 2 := Nat.mod_lt b (by norm_num)
        have heq : b % (2 ^ fuel * 2) = 2 * ((b / 2) % 2 ^ fuel) + b % 2 := by
          conv_lhs => rw [hdecomp, hq]
          rw [show 2 * (2 ^ fuel * ((b / 2) / 2 ^ fuel) + (b / 2) % 2 ^ fuel) + b % 2
              = (2 * ((b / 2) % 2 ^ fuel) + b % 2) + (2 ^ fuel * 2) * ((b / 2) / 2 ^ fuel)
            by ring]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hpow, heq, Nat.add_comm (2 * ((b / 2) % 2 ^ fuel)) (b % 2),
          Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), Nat.div_eq_of_lt hmod2]
        simp
      by_cases hmodb : b % 2 ^ (fuel + 1) = 0
      · have hbit0 : b % 2 = 0 := by
          rw [← hbit, hmodb]
        have hshift0 : (b >>> 1) % 2 ^ fuel = 0 := by
          rw [← hshift, hmodb]
          rfl
        have e1 : carrylessAux (fuel + 1) a b 0
            = carrylessAux fuel (a <<< 1) (b >>> 1)
                (if b % 2 = 1 then 0 ^^^ a else 0) := by
          simp only [carrylessAux, hb, ↓reduceIte]
        rw [e1, aux_out_xor, ih (a <<< 1) (b >>> 1), hshift0, aux_zero_b]
        simp [hbit0, hmodb, carrylessAux]
      · have e1 : carrylessAux (fuel + 1) a b 0
            = carrylessAux fuel (a <<< 1) (b >>> 1)
                (if b % 2 = 1 then 0 ^^^ a else 0) := by
          simp only [carrylessAux, hb, ↓reduceIte]
        have e2 : carrylessAux (fuel + 1) a (b % 2 ^ (fuel + 1)) 0
            = carrylessAux fuel (a <<< 1) ((b % 2 ^ (fuel + 1)) >>> 1)
                (if b % 2 = 1 then 0 ^^^ a else 0) := by
          simp only [carrylessAux, hmodb, ↓reduceIte, hbit]
        rw [e1, e2, aux_out_xor, aux_out_xor, ih (a <<< 1) (b >>> 1), hshift,
          aux_out_xor]
        by_cases hodd : b % 2 = 1 <;> simp only [hodd, ↓reduceIte, Nat.zero_xor]
        nth_rewrite 2 [aux_out_xor]
        simp

theorem decomp_fuel (fuel b : Nat) :
    b = (b % 2 ^ fuel) ^^^ ((b >>> fuel) <<< fuel) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < fuel
  · have h1 : (b % 2 ^ fuel).testBit i = b.testBit i := by
      rw [Nat.testBit_mod_two_pow]
      simp [hi]
    rw [h1]
    simp [show ¬ fuel ≤ i by omega]
  · have h1 : (b % 2 ^ fuel).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have hmod : b % 2 ^ fuel < 2 ^ fuel := Nat.mod_lt b (Nat.two_pow_pos fuel)
      have hpow : (2 : Nat) ^ fuel ≤ 2 ^ i :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h1]
    simp [show fuel ≤ i by omega, Nat.add_sub_cancel' (by omega : fuel ≤ i)]

theorem aux_fuel_sharp (fuel a b : Nat) :
    (carrylessAux fuel a b 0 = carryless a b) ↔ a = 0 ∨ b < 2 ^ fuel := by
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hb' : b >>> fuel ≠ 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      intro hzero
      have hdiv : b / 2 ^ fuel = 0 := hzero
      have hpos : 0 < 2 ^ fuel := Nat.two_pow_pos fuel
      have := Nat.div_eq_zero_iff.mp hdiv
      omega
    have hdecomp := decomp_fuel fuel b
    have hcarry : carryless a b
        = carryless a (b % 2 ^ fuel) ^^^ carryless (a <<< fuel) (b >>> fuel) := by
      conv_lhs => rw [hdecomp]
      rw [distrib_right]
      congr 1
      have hshift : (b >>> fuel) <<< fuel = carryless (2 ^ fuel) (b >>> fuel) := by
        rw [carryless_comm (b >>> fuel) (2 ^ fuel), carryless_pow_two_right]
      rw [hshift, ← carryless_assoc, carryless_pow_two_right]
    rw [aux_fuel_exact] at h
    simp only [Nat.zero_xor] at h
    rw [hcarry] at h
    have hne : carryless (a <<< fuel) (b >>> fuel) ≠ 0 := by
      apply carryless_ne_zero _ _ _ hb'
      rw [Nat.shiftLeft_eq]
      simp [ha]
    have : carryless a (b % 2 ^ fuel) ^^^ carryless (a <<< fuel) (b >>> fuel)
        = carryless a (b % 2 ^ fuel) ^^^ 0 := by
      rw [Nat.xor_zero]
      exact h.symm
    have hcancel : carryless (a <<< fuel) (b >>> fuel) = 0 := by
      have h2 := congrArg (carryless a (b % 2 ^ fuel) ^^^ ·) this
      simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
      exact h2
    exact hne hcancel
  · rintro (rfl | hb)
    · simp [carryless_zero_left]
      have h : ∀ fuel out : Nat, carrylessAux fuel 0 b out = out := by
        intro fuel
        induction fuel generalizing b with
        | zero => intro out; rfl
        | succ fuel ih =>
          intro out
          by_cases hb0 : b = 0
          · subst hb0; simp [carrylessAux]
          · simp only [carrylessAux, hb0, ↓reduceIte]
            by_cases hodd : b % 2 = 1 <;> simp [hodd, ih]
      exact h fuel 0
    · rw [aux_eq_of_lt fuel a b 0 hb]
      simp

end Aux

namespace Contribution

theorem result :
    (∀ a b i : Nat, (LeanVM.CostMachine.carryless a b).testBit i
      = decide (((List.range (i + 1)).filter
          fun j => a.testBit j && b.testBit (i - j)).length % 2 = 1))
    ∧ (∀ a : Nat, LeanVM.CostMachine.carryless a 0 = 0
        ∧ LeanVM.CostMachine.carryless a 1 = a)
    ∧ (∀ b : Nat, LeanVM.CostMachine.carryless 0 b = 0
        ∧ LeanVM.CostMachine.carryless 1 b = b)
    ∧ (∀ a b : Nat, LeanVM.CostMachine.carryless a b
        = LeanVM.CostMachine.carryless b a)
    ∧ (∀ a b c : Nat,
        LeanVM.CostMachine.carryless (LeanVM.CostMachine.carryless a b) c
          = LeanVM.CostMachine.carryless a (LeanVM.CostMachine.carryless b c))
    ∧ (∀ a b c : Nat, LeanVM.CostMachine.carryless (a ^^^ b) c
        = LeanVM.CostMachine.carryless a c ^^^ LeanVM.CostMachine.carryless b c)
    ∧ (∀ a b c : Nat, LeanVM.CostMachine.carryless a (b ^^^ c)
        = LeanVM.CostMachine.carryless a b ^^^ LeanVM.CostMachine.carryless a c)
    ∧ (∀ a k : Nat, LeanVM.CostMachine.carryless a (2 ^ k) = a <<< k)
    ∧ (∀ a b : Nat, LeanVM.CostMachine.carryless a b
        < 2 ^ (a.log2 + b.log2 + 1))
    ∧ (∀ a b : Nat, a ≠ 0 → b ≠ 0 →
        (LeanVM.CostMachine.carryless a b).log2 = a.log2 + b.log2
          ∧ 2 ^ (a.log2 + b.log2) ≤ LeanVM.CostMachine.carryless a b
          ∧ LeanVM.CostMachine.carryless a b ≠ 0)
    ∧ (∀ fuel a b out : Nat, LeanVM.CostMachine.carrylessAux fuel a b out
        = out ^^^ LeanVM.CostMachine.carryless a (b % 2 ^ fuel))
    ∧ (∀ fuel a b : Nat,
        (LeanVM.CostMachine.carrylessAux fuel a b 0
          = LeanVM.CostMachine.carryless a b) ↔ a = 0 ∨ b < 2 ^ fuel) := by
  refine ⟨fun a b i => Aux.carryless_testBit a b i,
    fun a => ⟨Aux.carryless_zero_right a, Aux.carryless_one_right a⟩,
    fun b => ⟨Aux.carryless_zero_left b, Aux.carryless_one_left b⟩,
    fun a b => Aux.carryless_comm b a,
    fun a b c => Aux.carryless_assoc c a b,
    fun a b c => Aux.distrib_left c a b,
    fun a b c => Aux.distrib_right a b c,
    fun a k => Aux.carryless_pow_two_right k a,
    fun a b => Aux.carryless_lt a b,
    fun a b ha hb => ⟨Aux.log2_carryless b a ha hb, ?_,
      Aux.carryless_ne_zero a b ha hb⟩,
    fun fuel a b out => Aux.aux_fuel_exact fuel a b out,
    fun fuel a b => Aux.aux_fuel_sharp fuel a b⟩
  have h := Aux.log2_carryless b a ha hb
  have hne := Aux.carryless_ne_zero a b ha hb
  have hle := Aux.pow_log2_le _ hne
  rwa [h] at hle

end Contribution

#print axioms Contribution.result
