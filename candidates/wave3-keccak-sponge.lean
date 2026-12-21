import Mathlib.Tactic
import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.Unpad
import EthLib.Cryptography.Hash.Keccak.Shake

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

theorem toList_pad' (rate : Nat) (msg : ByteArray) :
    (pad rate msg).toList = msg.toList ++
      List.ofFn fun i : Fin (rate - msg.size % rate) => paddingByte rate msg.size i := by
  simp [ByteArray.toList, pad, padding_data']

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
  rcases hk : rate - msg.size % rate with _ | _ | m
  · omega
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
    simp [pad]
  simp [unpad, stripped]

theorem padding_zero (len : Nat) : padding 0 len = ByteArray.empty := by
  apply ByteArray.ext
  simp [padding]

theorem pad_zero (msg : ByteArray) : pad 0 msg = msg := by
  simp [pad, padding_zero]

theorem trailing_eq_zero_iff (padded : ByteArray) :
    trailingPaddingSize padded = 0 ↔ padded.size = 0 := by
  unfold trailingPaddingSize
  rcases hr : padded.toList.reverse with _ | ⟨b, rest⟩
  · have : padded.toList = [] := by
      have := congrArg List.reverse hr
      simpa using this
    simp [ByteArray.size, ByteArray.toList] at this ⊢
    exact ⟨fun _ => by simp [this], fun _ => rfl⟩
  · rcases b with ⟨⟨b, hb⟩⟩
    by_cases h81 : (⟨⟨b, hb⟩⟩ : UInt8) = 0x81
    · simp [h81]
      have hne : padded.toList ≠ [] := by
        intro hnil
        rw [hnil] at hr
        simp at hr
      simp [ByteArray.size, ByteArray.toList]
      exact fun h => absurd (Array.eq_empty_of_size_eq_zero h) (by
        intro he
        apply hne
        simp [ByteArray.toList, he])
    · simp [h81]
      have hne : padded.toList ≠ [] := by
        intro hnil
        rw [hnil] at hr
        simp at hr
      simp [ByteArray.size, ByteArray.toList]
      exact fun h => absurd (Array.eq_empty_of_size_eq_zero h) (by
        intro he
        apply hne
        simp [ByteArray.toList, he])

theorem trailing_eq_one_iff (padded : ByteArray) :
    trailingPaddingSize padded = 1 ↔ ∃ bs : List UInt8, padded.toList = bs ++ [0x81] := by
  unfold trailingPaddingSize
  rcases hr : padded.toList.reverse with _ | ⟨b, rest⟩
  · simp
    intro bs hbs
    rw [hbs] at hr
    simp at hr
  · by_cases h81 : b = 0x81
    · subst h81
      simp only [ite_true]
      constructor
      · intro _
        refine ⟨rest.reverse, ?_⟩
        have := congrArg List.reverse hr
        simpa using this
      · intro _
        rfl
    · simp only [h81, ite_false]
      constructor
      · intro h
        omega
      · rintro ⟨bs, hbs⟩
        rw [hbs] at hr
        simp at hr
        exact absurd hr.1 h81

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
        simp at hsize
        have ht : trailingPaddingSize padded = 0 := by omega
        rw [trailing_eq_zero_iff] at ht
        rw [← hpad, ht]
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

theorem squeezeBytes_size' (f : State → State) (rate n : Nat) (S : State) (p : Nat)
    (out : ByteArray) : (Internal.squeezeBytes f rate n S p out).size = out.size + n := by
  induction n generalizing S p out with
  | zero => rfl
  | succ n ih =>
    rw [Internal.squeezeBytes]
    split
    · rw [ih]
      simp [ByteArray.size_push]
      omega
    · split
      · simp [ByteArray.size_push]
      · rw [ih]
        simp [ByteArray.size_push]
        omega

theorem squeezeBytes_succ_push (f : State → State) (rate n : Nat) (S : State) (p : Nat)
    (out : ByteArray) :
    ∃ b, Internal.squeezeBytes f rate (n + 1) S p out =
      (Internal.squeezeBytes f rate n S p out).push b := by
  induction n generalizing S p out with
  | zero =>
    refine ⟨S.byte p, ?_⟩
    rw [Internal.squeezeBytes, Internal.squeezeBytes]
    split
    · rfl
    · split
      · rfl
      · simp
  | succ n ih =>
    rw [Internal.squeezeBytes, Internal.squeezeBytes]
    split
    · exact ih S (p + 1) (out.push (S.byte p))
    · split
      · exact ih (f S) 0 (out.push (S.byte p))
      · exact ih (f S) 0 (out.push (S.byte p))

theorem squeezeBytes_prefix' (f : State → State) (rate : Nat) (S : State) (p : Nat)
    (out : ByteArray) {m n : Nat} (h : m ≤ n) :
    Internal.squeezeBytes f rate m S p out =
      (Internal.squeezeBytes f rate n S p out).extract 0 (out.size + m) := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this
    rw [← squeezeBytes_size' f rate 0 S p out, ByteArray.extract_zero_size]
    simp
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [← squeezeBytes_size' f rate m S p out, ByteArray.extract_zero_size]
    · obtain ⟨b, hb⟩ := squeezeBytes_succ_push f rate n S p out
      rw [hb, ih (by omega)]
      have hle : out.size + m ≤ (Internal.squeezeBytes f rate n S p out).size := by
        rw [squeezeBytes_size']
        omega
      rw [ByteArray.extract_push]
      simp [hle]

theorem shake256_size' (msg : ByteArray) (length : Nat) :
    (shake256 msg length).size = length := by
  rw [shake256, squeezeBytes_size']
  simp

theorem shake256_prefix' (msg : ByteArray) {m n : Nat} (h : m ≤ n) :
    shake256 msg m = (shake256 msg n).extract 0 m := by
  unfold shake256
  have := squeezeBytes_prefix' keccakF RATE_256
    (Id.run (Internal.spongeAbsorb (fun S => pure (keccakF S)) RATE_256 0x1F msg.size
      (Internal.laneAt msg))) 0 (ByteArray.emptyWithCapacity n) h
  -- the two emptyWithCapacity buffers differ only in capacity
  have hcap : ∀ k, (ByteArray.emptyWithCapacity k : ByteArray) = ByteArray.empty := by
    intro k
    rfl
  rw [hcap m, hcap n] at this ⊢
  simpa using this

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
    (∀ msg length, (shake256 msg length).size = length) ∧
    (∀ msg m n, m ≤ n → shake256 msg m = (shake256 msg n).extract 0 m) ∧
    (∃ msg : ByteArray, msg.size = 1 ∧ pad 0 msg = msg ∧
      unpad 0 (pad 0 msg) = none) ∧
    (shake256 ByteArray.empty 137).size = 137 ∧
    (shake256 ByteArray.empty 136) =
      (shake256 ByteArray.empty 137).extract 0 136 := by
  refine ⟨fun rate padded msg => unpad_eq_some_iff_all rate padded msg, ?_, ?_,
    trailing_eq_zero_iff, trailing_eq_one_iff, ?_, shake256_size',
    fun msg m n h => shake256_prefix' msg h, ?_, shake256_size' _ _,
    shake256_prefix' _ (by norm_num)⟩
  · intro rate msg
    constructor
    · intro h
      exact (unpad_eq_some_iff_all rate (pad rate msg) msg).mp h |>.2
    · intro h
      exact (unpad_eq_some_iff_all rate (pad rate msg) msg).mpr ⟨rfl, h⟩
  · intro rate a b hab
    rcases Nat.eq_zero_or_pos rate with rfl | hr
    · rwa [pad_zero, pad_zero] at hab
    · have h1 := unpad_pad_pos hr a
      rw [hab] at h1
      rw [unpad_pad_pos hr b] at h1
      exact Option.some.inj h1
  · intro rate msg hr
    refine ⟨trailing_pad hr msg, ?_, rfl⟩
    have hmod := Nat.mod_lt msg.size hr
    have hd := Nat.div_add_mod msg.size rate
    simp only [pad, ByteArray.size_append, size_padding', blockCount]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · refine ⟨⟨#[0x2a]⟩, rfl, pad_zero _, ?_⟩
    have h := (unpad_eq_some_iff_all 0 (pad 0 ⟨#[0x2a]⟩) ⟨#[0x2a]⟩)
    cases hu : unpad 0 (pad 0 ⟨#[0x2a]⟩) with
    | none => rfl
    | some m =>
      have := (h.mp hu).2
      simp at this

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
