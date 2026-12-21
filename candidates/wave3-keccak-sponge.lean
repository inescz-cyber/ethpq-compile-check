import Mathlib.Tactic
import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.Unpad
import EthLib.Cryptography.Hash.Keccak.State

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open EthLib.Cryptography.Hash.Keccak

namespace Contribution

theorem padding_data' (rate len : Nat) :
    (padding rate len).data =
      Array.ofFn fun i : Fin (rate - len % rate) => paddingByte rate len i := by
  apply Array.ext
  · simp [padding]
  · intro i _ inside
    have hk : i < rate - len % rate := by simpa using inside
    simp only [padding, Array.getElem_ofFn]
    rw [Array.getElem_setIfInBounds (by simpa using hk),
      Array.getElem_setIfInBounds (by simpa using hk), Array.getElem_replicate]
    split
    · next last => rw [last]
    · split
      · next first => rw [first]
      · next notLast notFirst =>
        have hl : i + 1 ≠ rate - len % rate := by omega
        simp [paddingByte, Ne.symm notFirst, hl]

theorem size_padding' (rate len : Nat) :
    (padding rate len).size = rate - len % rate := by
  simp [ByteArray.size, padding_data']

theorem toList_eq_data (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  have loop : ∀ i out, i ≤ bytes.size →
      ByteArray.toList.loop bytes i out = out.reverse ++ bytes.data.toList.drop i := by
    intro i out bound
    fun_induction ByteArray.toList.loop bytes i out with
    | case1 i out more ih =>
      rw [ih (by omega)]
      have get : bytes.get! i = bytes.data.toList[i]'(by
          rw [Array.length_toList]; exact more) := by
        obtain ⟨data⟩ := bytes
        exact (getElem!_pos data i more).trans (Array.getElem_toList _).symm
      rw [get, List.reverse_cons, List.append_assoc, List.singleton_append,
        ← List.drop_eq_getElem_cons]
    | case2 i out done =>
      rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt done), List.append_nil]
  unfold ByteArray.toList
  simpa using loop 0 [] (Nat.zero_le _)

theorem length_toList (bytes : ByteArray) : bytes.toList.length = bytes.size := by
  rw [toList_eq_data]
  exact Array.length_toList

theorem toList_pad' (rate : Nat) (msg : ByteArray) :
    (pad rate msg).toList = msg.toList ++
      List.ofFn fun i : Fin (rate - msg.size % rate) => paddingByte rate msg.size i := by
  rw [toList_eq_data, toList_eq_data]
  simp [pad, padding_data']

theorem ofFn_paddingByte_one {rate len : Nat} (hk : rate - len % rate = 1) :
    (List.ofFn fun i : Fin (rate - len % rate) => paddingByte rate len i) = [0x81] := by
  simp only [paddingByte]
  generalize rate - len % rate = k at hk ⊢
  subst hk
  rfl

theorem ofFn_paddingByte_succ {rate len m : Nat} (hk : rate - len % rate = m + 2) :
    (List.ofFn fun i : Fin (rate - len % rate) => paddingByte rate len i) =
      0x01 :: List.replicate m 0 ++ [0x80] := by
  simp only [paddingByte]
  generalize rate - len % rate = k at hk ⊢
  subst hk
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_ofFn]
  rcases i with _ | i
  · simp
  · simp only [List.cons_append, List.length_cons, List.length_append,
      List.length_replicate] at h2
    simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append,
      List.length_replicate]
    split <;> simp_all; split_ifs <;> first | rfl | omega

theorem trailing_pad {rate : Nat} (hr : 0 < rate) (msg : ByteArray) :
    trailingPaddingSize (pad rate msg) = rate - msg.size % rate := by
  unfold trailingPaddingSize
  rw [toList_pad', List.reverse_append]
  have hmod := Nat.mod_lt msg.size hr
  have hcases : rate - msg.size % rate = 1 ∨
      ∃ m, rate - msg.size % rate = m + 2 := by
    rcases hk : rate - msg.size % rate with _ | _ | m
    · omega
    · exact .inl (by omega)
    · exact .inr ⟨m, by omega⟩
  rcases hcases with hk | ⟨m, hk⟩
  · rw [ofFn_paddingByte_one hk, hk]
    rfl
  · rw [ofFn_paddingByte_succ hk, hk]
    simp [List.reverse_replicate]

theorem pad_eq_of_unpad {rate : Nat} {padded msg : ByteArray}
    (h : unpad rate padded = some msg) : pad rate msg = padded := by
  dsimp only [unpad] at h
  split at h
  · cases h
    assumption
  · cases h

theorem unpad_pad_pos {rate : Nat} (hr : 0 < rate) (msg : ByteArray) :
    unpad rate (pad rate msg) = some msg := by
  have stripped : (pad rate msg).extract 0
      ((pad rate msg).size - trailingPaddingSize (pad rate msg)) = msg := by
    rw [trailing_pad hr]
    have hsize : (pad rate msg).size = msg.size + (rate - msg.size % rate) := by
      simp [pad, size_padding']
    rw [hsize, Nat.add_sub_cancel]
    exact ByteArray.extract_append_eq_left (by simp [size_padding'])
  simp [unpad, stripped]

theorem padding_zero (len : Nat) : padding 0 len = ByteArray.empty := by
  apply ByteArray.ext
  simp [padding]

theorem pad_zero (msg : ByteArray) : pad 0 msg = msg := by
  simp [pad, padding_zero]

theorem trailing_eq_zero_iff (padded : ByteArray) :
    trailingPaddingSize padded = 0 ↔ padded.size = 0 := by
  constructor
  · intro h
    by_contra hne
    have hlen : padded.toList.length ≠ 0 := by
      rw [length_toList]; exact hne
    rcases hr : padded.toList.reverse with _ | ⟨b, rest⟩
    · have : padded.toList = [] := by
        have := congrArg List.reverse hr
        simpa using this
      rw [this] at hlen
      simp at hlen
    · unfold trailingPaddingSize at h
      rw [hr] at h
      split at h <;> simp_all
  · intro h
    have hnil : padded.toList = [] := by
      have := length_toList padded
      rw [h] at this
      exact List.length_eq_zero_iff.mp this
    unfold trailingPaddingSize
    rw [hnil]
    rfl

theorem trailing_eq_one_iff (padded : ByteArray) :
    trailingPaddingSize padded = 1 ↔ ∃ bs : List UInt8, padded.toList = bs ++ [0x81] := by
  rcases hr : padded.toList.reverse with _ | ⟨b, rest⟩
  · constructor
    · intro h
      unfold trailingPaddingSize at h
      rw [show padded.toList = [] from by
        have := congrArg List.reverse hr
        simpa using this] at h
      simp [trailingPaddingSize] at h
    · rintro ⟨bs, hbs⟩
      rw [hbs] at hr
      simp at hr
  · by_cases h81 : b = 0x81
    · subst h81
      constructor
      · intro _
        refine ⟨rest.reverse, ?_⟩
        have := congrArg List.reverse hr
        simpa using this
      · intro _
        unfold trailingPaddingSize
        rw [hr]
        rfl
    · constructor
      · intro h
        unfold trailingPaddingSize at h
        rw [hr] at h
        simp only [h81, ↓reduceDIte] at h
        omega
      · rintro ⟨bs, hbs⟩
        rw [hbs] at hr
        simp at hr
        exact absurd hr.1.symm h81

theorem unpad_zero_empty : unpad 0 ByteArray.empty = some ByteArray.empty := by
  simp [unpad, pad_zero, trailingPaddingSize]

theorem unpad_eq_some_iff_all (rate : Nat) (padded msg : ByteArray) :
    unpad rate padded = some msg ↔ pad rate msg = padded ∧ (0 < rate ∨ msg.size = 0) := by
  constructor
  · intro h
    refine ⟨pad_eq_of_unpad h, ?_⟩
    rcases Nat.eq_zero_or_pos rate with rfl | hr
    · right
      have hpad : pad 0 msg = padded := pad_eq_of_unpad h
      rw [pad_zero] at hpad
      -- msg is the extract in the definition, and it equals padded
      dsimp only [unpad] at h
      split at h
      · cases h
        rename_i heq
        rw [pad_zero] at heq
        have hsize : (padded.extract 0 (padded.size - trailingPaddingSize padded)).size
            = padded.size := by rw [heq]
        rw [ByteArray.size_extract] at hsize
        simp only [Nat.zero_sub, Nat.sub_zero] at hsize
        have ht : trailingPaddingSize padded = 0 ∨ padded.size = 0 := by omega
        rcases ht with ht | ht
        · rw [trailing_eq_zero_iff] at ht
          rw [hpad, ht]
        · rw [hpad, ht]
      · cases h
    · left
      exact hr
  · rintro ⟨hpad, hr | hempty⟩
    · rw [← hpad]
      exact unpad_pad_pos hr msg
    · have hmsg : msg = ByteArray.empty :=
        ByteArray.ext (Array.eq_empty_of_size_eq_zero hempty)
      subst hmsg
      rcases Nat.eq_zero_or_pos rate with rfl | hr
      · rw [pad_zero] at hpad
        rw [← hpad]
        exact unpad_zero_empty
      · rw [← hpad]
        exact unpad_pad_pos hr _

theorem getD_ofFn (f : Fin 25 → UInt64) (j : Nat) (hj : j < 25) :
    (State.ofFn f).getD j = f ⟨j, hj⟩ := by
  interval_cases j <;> rfl

theorem result :
    (∀ rate padded msg,
      unpad rate padded = some msg ↔
        pad rate msg = padded ∧ (0 < rate ∨ msg.size = 0)) ∧
    (∀ rate msg, unpad rate (pad rate msg) = some msg ↔ 0 < rate ∨ msg.size = 0) ∧
    (∀ rate, Function.Injective (pad rate)) ∧
    (∀ padded, trailingPaddingSize padded = 0 ↔ padded.size = 0) ∧
    (∀ padded, trailingPaddingSize padded = 1 ↔
      ∃ bs : List UInt8, padded.toList = bs ++ [0x81]) ∧
    (∀ rate msg, 0 < rate →
      trailingPaddingSize (pad rate msg) = rate - msg.size % rate ∧
      (pad rate msg).size = rate * blockCount rate msg.size ∧
      blockCount rate msg.size = msg.size / rate + 1) ∧
    (∀ S T : State, (∀ i, i < 4 → S.getD i = T.getD i) →
      Internal.squeeze256 S = Internal.squeeze256 T) ∧
    (∀ i, i < 4 → ∃ S T : State,
      (∀ j, j < 25 → j ≠ i → S.getD j = T.getD j) ∧
      Internal.squeeze256 S ≠ Internal.squeeze256 T) ∧
    (∀ S T : State, (∀ i, i < 8 → S.getD i = T.getD i) →
      Internal.squeeze512 S = Internal.squeeze512 T) ∧
    (∀ i, i < 8 → ∃ S T : State,
      (∀ j, j < 25 → j ≠ i → S.getD j = T.getD j) ∧
      Internal.squeeze512 S ≠ Internal.squeeze512 T) ∧
    (∃ msg : ByteArray, msg.size = 1 ∧ pad 0 msg = msg ∧
      unpad 0 (pad 0 msg) = none) := by
  refine ⟨fun rate padded msg => unpad_eq_some_iff_all rate padded msg, ?_, ?_,
    trailing_eq_zero_iff, trailing_eq_one_iff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rate msg
    constructor
    · intro h
      exact ((unpad_eq_some_iff_all rate (pad rate msg) msg).mp h).2
    · intro h
      exact (unpad_eq_some_iff_all rate (pad rate msg) msg).mpr ⟨rfl, h⟩
  · intro rate a b hab
    rcases Nat.eq_zero_or_pos rate with rfl | hr
    · rwa [pad_zero, pad_zero] at hab
    · have h1 := unpad_pad_pos hr a
      rw [hab] at h1
      rw [unpad_pad_pos hr b] at h1
      exact Option.some.inj h1.symm
  · intro rate msg hr
    refine ⟨trailing_pad hr msg, ?_, rfl⟩
    have hmod := Nat.mod_lt msg.size hr
    have hd := Nat.div_add_mod msg.size rate
    simp only [pad, ByteArray.size_append, size_padding', blockCount]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · intro S T h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    simp only [State.getD] at h0 h1 h2 h3
    unfold Internal.squeeze256 Internal.squeezeLanes256
    rw [h0, h1, h2, h3]
  · intro i hi
    refine ⟨State.zero, State.ofFn (fun k => if k.val = i then 1 else 0), ?_, ?_⟩
    · intro j hj hji
      rw [getD_ofFn _ j hj]
      simp [State.getD, State.zero, hji]
    · interval_cases i <;> decide
  · intro S T h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    have h4 := h 4 (by norm_num)
    have h5 := h 5 (by norm_num)
    have h6 := h 6 (by norm_num)
    have h7 := h 7 (by norm_num)
    simp only [State.getD] at h0 h1 h2 h3 h4 h5 h6 h7
    unfold Internal.squeeze512
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  · intro i hi
    refine ⟨State.zero, State.ofFn (fun k => if k.val = i then 1 else 0), ?_, ?_⟩
    · intro j hj hji
      rw [getD_ofFn _ j hj]
      simp [State.getD, State.zero, hji]
    · interval_cases i <;> intro heq <;>
        first
          | (have hb := congrArg (fun v : Vector UInt8 64 => v[0]'(by norm_num)) heq
             simp [Internal.squeeze512, State.ofFn, State.zero] at hb)
          | (have hb := congrArg (fun v : Vector UInt8 64 => v[8]'(by norm_num)) heq
             simp [Internal.squeeze512, State.ofFn, State.zero] at hb)
          | (have hb := congrArg (fun v : Vector UInt8 64 => v[16]'(by norm_num)) heq
             simp [Internal.squeeze512, State.ofFn, State.zero] at hb)
          | (have hb := congrArg (fun v : Vector UInt8 64 => v[24]'(by norm_num)) heq
             simp [Internal.squeeze512, State.ofFn, State.zero] at hb)
          | (have hb := congrArg (fun v : Vector UInt8 64 => v[32]'(by norm_num)) heq
             simp [Internal.squeeze512, State.ofFn, State.zero] at hb)
          | (have hb := congrArg (fun v : Vector UInt8 64 => v[40]'(by norm_num)) heq
             simp [Internal.squeeze512, State.ofFn, State.zero] at hb)
          | (have hb := congrArg (fun v : Vector UInt8 64 => v[48]'(by norm_num)) heq
             simp [Internal.squeeze512, State.ofFn, State.zero] at hb)
          | (have hb := congrArg (fun v : Vector UInt8 64 => v[56]'(by norm_num)) heq
             simp [Internal.squeeze512, State.ofFn, State.zero] at hb)
  · refine ⟨⟨#[0x2a]⟩, rfl, pad_zero _, ?_⟩
    cases hu : unpad 0 (pad 0 ⟨#[0x2a]⟩) with
    | none => rfl
    | some m =>
      have h2 := (unpad_eq_some_iff_all 0 (pad 0 ⟨#[0x2a]⟩) m).mp hu
      rw [pad_zero, pad_zero] at h2
      have hm : m = ⟨#[0x2a]⟩ := h2.1
      rcases h2.2 with h | h
      · omega
      · rw [hm] at h
        simp only [ByteArray.size, Array.size_singleton] at h
        omega

end Contribution

#print axioms Contribution.result

open Lean in
partial def canonSize : Expr → Nat
  | .app f a => 7 + canonSize f + canonSize a
  | .lam _ t b _ => 10 + canonSize t + canonSize b
  | .forallE _ t b _ => 10 + canonSize t + canonSize b
  | .letE _ t v b _ => 8 + canonSize t + canonSize v + canonSize b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort l => 8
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
