import EthLib.Cryptography.Proofs.Hash.Keccak.BitsSponge
import Mathlib.Tactic

open EthLib.Cryptography.Models.KeccakBits

namespace Contribution

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- One past the last true selector position below `n` (0 if none). -/
def lastLen : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, t => if t n then n + 1 else lastLen n t

/-- Number of true selector bits below `n`. -/
def wt (t : Nat → Bool) (n : Nat) : Nat :=
  ((List.range n).filter t).length

/-- Masked output byte: register byte kept where the selector is true,
with the pad bit given by the selector difference (predecessor of
position 0 counts as true). -/
def outB (t : Nat → Bool) (M : Nat → Nat) (b : Nat) : Nat :=
  if t b then
    Nat.xor (M b) (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0)
  else
    (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0)

/-- Output byte of the `B`-block (rate 136 bytes) private-length
construction: selector positions `0 .. 136*B-2`, final byte `0x80`
plus the last selector bit. -/
def byteAt (t : Nat → Bool) (M : Nat → Nat) (B b : Nat) : Nat :=
  if b < 136 * B - 1 then outB t M b
  else 128 + (if t (136 * B - 2) then 1 else 0)

/-- The full `B`-block output stream, in FIPS 202 bit order. -/
def stream (t : Nat → Bool) (M : Nat → Nat) (B : Nat) : List Bool :=
  ((List.range (136 * B)).map (fun b => UInt8.ofNat (byteAt t M B b))).flatMap byteBits

/-- The message whose bytes are the masked output bytes below the
actual length forced by the selector. -/
def actual (t : Nat → Bool) (M : Nat → Nat) (B : Nat) : ByteArray :=
  ⟨((List.range (lastLen (136 * B - 1) t)).map
    (fun b => UInt8.ofNat (outB t M b))).toArray⟩

lemma lastLen_le (n : Nat) (t : Nat → Bool) : lastLen n t ≤ n := by
  induction n with
  | zero => simp [lastLen]
  | succ n ih =>
    unfold lastLen
    split <;> omega

lemma lastLen_false {n b : Nat} {t : Nat → Bool}
    (hb : b < n) (h : lastLen n t ≤ b) : t b = false := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    by_cases hbn : b = n
    · subst hbn
      unfold lastLen at h
      split at h
      · omega
      · rename_i hc
        cases htb : t b with
        | false => rfl
        | true => exact absurd htb hc
    · have hb' : b < n := by omega
      unfold lastLen at h
      split at h
      · omega
      · exact ih hb' h

lemma le_lastLen {n b : Nat} {t : Nat → Bool}
    (hb : b < n) (h : t b = true) : b + 1 ≤ lastLen n t := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    by_cases hbn : b = n
    · subst hbn
      unfold lastLen
      rw [if_pos h]
    · have hb' : b < n := by omega
      unfold lastLen
      split
      · omega
      · exact ih hb' h

lemma lastLen_pred_true {n : Nat} {t : Nat → Bool}
    (h : 0 < lastLen n t) : t (lastLen n t - 1) = true := by
  induction n with
  | zero => simp [lastLen] at h
  | succ n ih =>
    unfold lastLen at h ⊢
    by_cases htn : t n = true
    · rw [if_pos htn] at h ⊢
      simpa using htn
    · have htnf : t n = false := by
        cases h' : t n with
        | false => rfl
        | true => exact absurd h' htn
      rw [if_neg (by simp [htnf])] at h ⊢
      exact ih h

lemma wt_succ (t : Nat → Bool) (n : Nat) :
    wt t (n + 1) = wt t n + (if t n then 1 else 0) := by
  unfold wt
  rw [List.range_succ, List.filter_append, List.length_append]
  cases htn : t n <;> simp [htn]

lemma wt_le_lastLen (t : Nat → Bool) (n : Nat) :
    wt t n ≤ lastLen n t := by
  induction n with
  | zero => simp [wt, lastLen]
  | succ n ih =>
    rw [wt_succ]
    unfold lastLen
    by_cases htn : t n = true
    · rw [if_pos htn, if_pos htn]
      have hw : wt t n ≤ n := by
        have hle := lastLen_le n t
        omega
      omega
    · have htnf : t n = false := by
        cases h' : t n with
        | false => rfl
        | true => exact absurd h' htn
      rw [if_neg (by simp [htnf]), if_neg (by simp [htnf])]
      omega

lemma threshold_of_wt_eq {t : Nat → Bool} {n : Nat}
    (h : wt t n = lastLen n t) :
    ∀ b, b < lastLen n t → t b = true := by
  induction n with
  | zero => simp [lastLen] at h ⊢
  | succ n ih =>
    intro b hb
    rw [wt_succ] at h
    have hact : lastLen (n + 1) t = if t n then n + 1 else lastLen n t := rfl
    by_cases htn : t n = true
    · rw [hact, if_pos htn] at h hb
      rw [if_pos htn] at h
      by_cases hbn : b = n
      · subst hbn; exact htn
      · have hwn : wt t n = n := by omega
        have hle := lastLen_le n t
        have hwle := wt_le_lastLen t n
        have hactn : lastLen n t = n := by omega
        have hthr := ih (by rw [hwn, hactn])
        apply hthr
        omega
    · have htnf : t n = false := by
        cases h' : t n with
        | false => rfl
        | true => exact absurd h' htn
      rw [hact, if_neg (by simp [htnf])] at h hb
      rw [if_neg (by simp [htnf])] at h
      exact ih (by omega) b hb

lemma wt_eq_of_threshold {t : Nat → Bool} {n : Nat}
    (hthr : ∀ b, b < lastLen n t → t b = true) :
    wt t n = lastLen n t := by
  induction n with
  | zero => simp [wt, lastLen]
  | succ n ih =>
    rw [wt_succ]
    have hact : lastLen (n + 1) t = if t n then n + 1 else lastLen n t := rfl
    by_cases htn : t n = true
    · rw [hact, if_pos htn] at hthr ⊢
      rw [if_pos htn]
      have hthr' : ∀ b, b < lastLen n t → t b = true := by
        intro b hb
        apply hthr
        have hle := lastLen_le n t
        omega
      have hw := ih hthr'
      have hle := lastLen_le n t
      by_cases hactn : lastLen n t = n
      · omega
      · exfalso
        have hb : lastLen n t < n + 1 := by omega
        have ht := hthr (lastLen n t) hb
        have hf := lastLen_false (n := n) (b := lastLen n t) (by omega) (le_refl _)
        rw [ht] at hf
        simp at hf
    · have htnf : t n = false := by
        cases h' : t n with
        | false => rfl
        | true => exact absurd h' htn
      rw [hact, if_neg (by simp [htnf])] at hthr ⊢
      rw [if_neg (by simp [htnf])]
      exact ih hthr

lemma outB_lt {t : Nat → Bool} {M : Nat → Nat} {b : Nat}
    (hM : M b < 256) : outB t M b < 256 := by
  unfold outB
  by_cases hpad : Bool.xor (if b = 0 then true else t (b - 1)) (t b) = true
  · rw [if_pos hpad]
    split_ifs
    · have h1 : (1 : Nat) < 2 ^ 8 := by norm_num
      have h := Nat.xor_lt_two_pow (show M b < 2 ^ 8 by simpa using hM) h1
      simpa using h
    · omega
  · rw [if_neg hpad]
    split_ifs
    · simpa using hM
    · omega

/-- At a false selector position the output byte is exactly the pad
bit: `1` at a drop (predecessor true, or position 0), `0` in a
zero run. -/
lemma outB_of_false {t : Nat → Bool} {M : Nat → Nat} {b : Nat}
    (h : t b = false) :
    outB t M b = (if b = 0 then 1 else if t (b - 1) then 1 else 0) := by
  by_cases hb0 : b = 0
  · subst hb0
    simp [outB, h]
  · cases hp : t (b - 1) <;> simp [outB, h, hb0, hp]

lemma outB_at_lastLen {t : Nat → Bool} {M : Nat → Nat} {n : Nat}
    (h : lastLen n t < n) : outB t M (lastLen n t) = 1 := by
  have htb : t (lastLen n t) = false := lastLen_false h (le_refl _)
  rw [outB_of_false htb]
  by_cases hb0 : lastLen n t = 0
  · rw [if_pos hb0]
  · rw [if_neg hb0]
    have hpos : 0 < lastLen n t := by omega
    have := lastLen_pred_true (t := t) (n := n) hpos
    rw [if_pos this]

lemma outB_above_lastLen {t : Nat → Bool} {M : Nat → Nat} {n b : Nat}
    (hb : b < n) (h : lastLen n t < b) : outB t M b = 0 := by
  have htb : t b = false := lastLen_false hb (by omega)
  rw [outB_of_false htb]
  have hb0 : b ≠ 0 := by omega
  rw [if_neg hb0]
  have hprev : t (b - 1) = false :=
    lastLen_false (n := n) (b := b - 1) (by omega) (by omega)
  rw [if_neg (by simp [hprev])]

lemma actual_size (t : Nat → Bool) (M : Nat → Nat) (B : Nat) :
    (actual t M B).size = lastLen (136 * B - 1) t := by
  simp [actual, ByteArray.size]

lemma stream_length (t : Nat → Bool) (M : Nat → Nat) (B : Nat) :
    (stream t M B).length = 1088 * B := by
  unfold stream
  rw [byteListBits_length]
  simp
  omega

lemma byteAt_lt {t : Nat → Bool} {M : Nat → Nat} {B b : Nat}
    (hM : ∀ x, x < 136 * B - 1 → M x < 256) (hb : b < 136 * B) :
    byteAt t M B b < 256 := by
  unfold byteAt
  by_cases h : b < 136 * B - 1
  · rw [if_pos h]
    exact outB_lt (hM b h)
  · rw [if_neg h]
    cases ht : t (136 * B - 2) <;> simp [ht]

lemma stream_bit {t : Nat → Bool} {M : Nat → Nat} {B i : Nat}
    (hM : ∀ x, x < 136 * B - 1 → M x < 256) (hi : i < 1088 * B) :
    (stream t M B)[i]'(by rw [stream_length]; exact hi) =
      (byteAt t M B (i / 8)).testBit (i % 8) := by
  have h := byteListBits_get ((List.range (136 * B)).map
    (fun b => UInt8.ofNat (byteAt t M B b))) i
    (by simp only [List.length_map, List.length_range]; omega)
  rw [List.getElem_map, List.getElem_range] at h
  have hbyte : byteAt t M B (i / 8) < 256 := byteAt_lt hM (by omega)
  have hof : (UInt8.ofNat (byteAt t M B (i / 8))).toNat = byteAt t M B (i / 8) := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hbyte]
  unfold stream
  rw [h, hof]

/-- Length of EthLib's padded stream for a message whose size lies in
the last of `B` rate blocks: exactly `B` blocks. -/
lemma padded_length_eq {B : Nat} (hB : 1 ≤ B) (msg : ByteArray)
    (hlo : 136 * (B - 1) ≤ msg.size) (hhi : msg.size ≤ 136 * B - 1) :
    (padded 1088 msg).length = 1088 * B := by
  obtain ⟨c, rfl⟩ : ∃ c, B = c + 1 := ⟨B - 1, by omega⟩
  set s := msg.size with hs
  obtain ⟨r, hr⟩ : ∃ r, s = 136 * c + r := ⟨s - 136 * c, by omega⟩
  have hr135 : r ≤ 135 := by omega
  unfold padded
  rw [List.length_append, messageBits_length, padding_length]
  have hmod : (8 * s + 2) % 1088 = 8 * r + 2 := by
    have heq : 8 * s + 2 = (8 * r + 2) + 1088 * c := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  have hdiff : (1088 - (8 * r + 2)) % 1088 = 1088 - (8 * r + 2) :=
    Nat.mod_eq_of_lt (by omega)
  rw [hdiff]
  omega

lemma padded_length_bounds (msg : ByteArray) :
    8 * msg.size < (padded 1088 msg).length ∧
    (padded 1088 msg).length ≤ 8 * msg.size + 1088 := by
  unfold padded
  rw [List.length_append, messageBits_length, padding_length]
  have hmod : (8 * msg.size + 2) % 1088 < 1088 := Nat.mod_lt _ (by omega)
  have hmod2 : (1088 - (8 * msg.size + 2) % 1088) % 1088 < 1088 :=
    Nat.mod_lt _ (by omega)
  constructor <;> omega

/-- A padding bit of EthLib's padded stream: true exactly at the
first padding position and at the final position. -/
lemma padded_bit_padding (msg : ByteArray) {i : Nat}
    (hi : i < (padded 1088 msg).length) (hge : 8 * msg.size ≤ i) :
    (padded 1088 msg)[i]'hi =
      (decide (i = 8 * msg.size) || decide (i + 1 = (padded 1088 msg).length)) := by
  have hlenmsg : (messageBits msg).length = 8 * msg.size := messageBits_length msg
  have happ := List.getElem_append_right
    (as := messageBits msg)
    (bs := padding 1088 (messageBits msg).length)
    (i := i) (h₂ := by
      have hlen := hi
      unfold padded at hlen
      dsimp only at hlen
      omega) (by rw [hlenmsg]; exact hge)
  have hget := padding_get 1088 (8 * msg.size) (i - 8 * msg.size) (by
    rw [padding_length]
    have hlen := hi
    unfold padded at hlen
    rw [List.length_append, hlenmsg, padding_length] at hlen
    omega)
  have happ2 : (padded 1088 msg)[i]'hi =
      (padding 1088 (8 * msg.size))[i - 8 * msg.size]'(by
        rw [padding_length]
        have hlen := hi
        unfold padded at hlen
        rw [List.length_append, hlenmsg, padding_length] at hlen
        omega) := by
    simp only [← hlenmsg]
    exact happ
  refine happ2.trans (hget.trans ?_)
  have hplen : (padding 1088 (8 * msg.size)).length =
      (padded 1088 msg).length - 8 * msg.size := by
    unfold padded
    rw [List.length_append, hlenmsg]
    omega
  rw [hplen]
  congr 1
  · simp only [decide_eq_decide]
    omega
  · simp only [decide_eq_decide]
    have hb := padded_length_bounds msg
    omega

lemma padded_bit_message (msg : ByteArray) {i : Nat}
    (hi : i < (padded 1088 msg).length) (hlt : i < 8 * msg.size) :
    (padded 1088 msg)[i]'hi =
      (msg.data[i / 8]'(by simp only [ByteArray.size] at hlt ⊢; omega)).toNat.testBit (i % 8) := by
  have hlenmsg : (messageBits msg).length = 8 * msg.size := messageBits_length msg
  have happ := List.getElem_append_left
    (as := messageBits msg)
    (bs := padding 1088 (messageBits msg).length)
    (i := i) (h' := by
      have hlen := hi
      unfold padded at hlen
      dsimp only at hlen
      omega) (by rw [hlenmsg]; exact hlt)
  have hmsg := messageBits_get msg i hlt
  exact happ.trans hmsg

/-- Above the block-boundary threshold, the multi-block selector
stream is exactly EthLib's pad10*1 padded stream of the actual
message. -/
lemma stream_eq_padded_of_ge {t : Nat → Bool} {M : Nat → Nat} {B : Nat}
    (hB : 1 ≤ B)
    (hM : ∀ b, b < 136 * B - 1 → M b < 256)
    (hge : 136 * (B - 1) ≤ lastLen (136 * B - 1) t) :
    stream t M B = padded 1088 (actual t M B) := by
  obtain ⟨c, rfl⟩ : ∃ c, B = c + 1 := ⟨B - 1, by omega⟩
  set L := lastLen (136 * (c + 1) - 1) t with hL
  have hLn : L ≤ 136 * (c + 1) - 1 := lastLen_le _ t
  have hpadlen : (padded 1088 (actual t M (c + 1))).length = 1088 * (c + 1) := by
    apply padded_length_eq (by omega)
    · rw [actual_size]; exact hge
    · rw [actual_size]; exact hLn
  apply List.ext_getElem
  · rw [stream_length, hpadlen]
  · intro i hi1 hi2
    have hi1088 : i < 1088 * (c + 1) := by
      have h := hi1
      rw [stream_length] at h
      exact h
    have hcircuit := stream_bit (t := t) (M := M) (B := c + 1) hM hi1088
    rw [hcircuit]
    set b := i / 8 with hb
    set k := i % 8 with hk
    have hk8 : k < 8 := Nat.mod_lt _ (by omega)
    have hi_eq : i = 8 * b + k := by omega
    have hb136 : b ≤ 136 * (c + 1) - 1 := by omega
    by_cases hbl : b < L
    · have hpad : (padded 1088 (actual t M (c + 1)))[i]'hi2 =
          (outB t M b).testBit k := by
        have h := padded_bit_message (actual t M (c + 1)) hi2 (by
          rw [actual_size, ← hL]; omega)
        refine h.trans ?_
        have hdata : (actual t M (c + 1)).data[b]'(by
            change b < (actual t M (c + 1)).size
            rw [actual_size, ← hL]
            omega) = UInt8.ofNat (outB t M b) := by
          simp only [actual, ← hL, List.getElem_toArray, List.getElem_map,
            List.getElem_range]
        simp only [show i / 8 = b from rfl, show i % 8 = k from rfl, hdata,
          UInt8.toNat_ofNat',
          Nat.mod_eq_of_lt (outB_lt (hM b (by omega)))]
      rw [hpad]
      unfold byteAt
      rw [if_pos (by omega)]
    · have hpad : (padded 1088 (actual t M (c + 1)))[i]'hi2 =
          (decide (i = 8 * L) || decide (i + 1 = 1088 * (c + 1))) := by
        have h := padded_bit_padding (actual t M (c + 1)) hi2 (by
          rw [actual_size, ← hL]; omega)
        rw [actual_size, ← hL, hpadlen] at h
        exact h
      rw [hpad]
      by_cases hbn : b = 136 * (c + 1) - 1
      · have hlast : byteAt t M (c + 1) b =
            128 + (if L = 136 * (c + 1) - 1 then 1 else 0) := by
          unfold byteAt
          rw [if_neg (by omega)]
          congr 1
          by_cases hLeq : L = 136 * (c + 1) - 1
          · rw [if_pos hLeq]
            have ht : t (136 * (c + 1) - 2) = true := by
              have h := lastLen_pred_true (t := t) (n := 136 * (c + 1) - 1) (by omega)
              rw [← hL, hLeq] at h
              convert h using 2 <;> omega
            rw [if_pos ht]
          · rw [if_neg hLeq]
            have ht : t (136 * (c + 1) - 2) = false := by
              apply lastLen_false (n := 136 * (c + 1) - 1) (by omega)
              rw [← hL]
              omega
            rw [if_neg (by simp [ht])]
        rw [hlast]
        interval_cases k <;> by_cases hLeq : L = 136 * (c + 1) - 1 <;>
          simp [hLeq, Nat.testBit] <;> omega
      · have hbn' : b < 136 * (c + 1) - 1 := by omega
        have hout : byteAt t M (c + 1) b = (if b = L then 1 else 0) := by
          unfold byteAt
          rw [if_pos hbn']
          by_cases hbL : b = L
          · rw [if_pos hbL, hbL]
            exact outB_at_lastLen (by rw [← hL]; omega)
          · rw [if_neg hbL]
            exact outB_above_lastLen hbn' (by rw [← hL]; omega)
        rw [hout]
        by_cases hbL : b = L
        · rw [if_pos hbL]
          have htest : (1 : Nat).testBit k = decide (k = 0) := by
            interval_cases k <;> rfl
          rw [htest]
          have h1 : (i = 8 * L) ↔ k = 0 := by omega
          have h2 : ¬ i + 1 = 1088 * (c + 1) := by omega
          simp [h1, h2]
        · rw [if_neg hbL]
          have h1 : ¬ i = 8 * L := by omega
          have h2 : ¬ i + 1 = 1088 * (c + 1) := by omega
          simp [h1, h2]

/-- Below the block-boundary threshold, the multi-block selector
stream is not EthLib's pad10*1 padded stream of any message at all:
a fixed `B`-block absorption of a short actual length leaves the
pad10*1 image entirely. -/
lemma stream_not_padded_of_lt {t : Nat → Bool} {M : Nat → Nat} {B : Nat}
    (hB : 1 ≤ B)
    (hM : ∀ b, b < 136 * B - 1 → M b < 256)
    (hlt : lastLen (136 * B - 1) t < 136 * (B - 1)) :
    ∀ msg : ByteArray, stream t M B ≠ padded 1088 msg := by
  obtain ⟨c, rfl⟩ : ∃ c, B = c + 1 := ⟨B - 1, by omega⟩
  intro msg heq
  set L := lastLen (136 * (c + 1) - 1) t with hL
  have hlen : (padded 1088 msg).length = 1088 * (c + 1) := by
    rw [← heq, stream_length]
  have hb := padded_length_bounds msg
  have hs_lo : 136 * c ≤ msg.size := by omega
  have hs_hi : msg.size ≤ 136 * (c + 1) - 1 := by omega
  -- bit `8 * msg.size`: first padding bit on the padded side
  have hpadbit : (padded 1088 msg)[8 * msg.size]'(by omega) = true := by
    have h := padded_bit_padding msg (i := 8 * msg.size) (by omega) (le_refl _)
    simp at h
    exact h
  -- same bit on the circuit side is false
  have hcircbit : (stream t M (c + 1))[8 * msg.size]'(by
      rw [stream_length]; omega) = false := by
    have h := stream_bit (t := t) (M := M) (B := c + 1) hM
      (i := 8 * msg.size) (by omega)
    rw [h]
    have hdiv : 8 * msg.size / 8 = msg.size := by omega
    have hmod : 8 * msg.size % 8 = 0 := by omega
    rw [hdiv, hmod]
    by_cases hs : msg.size < 136 * (c + 1) - 1
    · have hout : byteAt t M (c + 1) msg.size = 0 := by
        unfold byteAt
        rw [if_pos hs]
        exact outB_above_lastLen hs (by rw [← hL]; omega)
      rw [hout]
      rfl
    · have hseq : msg.size = 136 * (c + 1) - 1 := by omega
      have ht : t (136 * (c + 1) - 2) = false := by
        apply lastLen_false (n := 136 * (c + 1) - 1) (by omega)
        rw [← hL]
        omega
      have hout : byteAt t M (c + 1) msg.size = 128 := by
        unfold byteAt
        rw [if_neg (by omega), if_neg (by simp [ht])]
      rw [hout]
      rfl
  have h1 : (stream t M (c + 1))[8 * msg.size]? = some false := by
    have h := congrArg some hcircbit
    rwa [← List.getElem?_eq_getElem (by rw [stream_length]; omega)] at h
  have h2 : (padded 1088 msg)[8 * msg.size]? = some true := by
    have h := congrArg some hpadbit
    rwa [← List.getElem?_eq_getElem (by omega)] at h
  rw [heq, h2] at h1
  simp at h1


/-- **Multi-block private-length selector defect: exact block-boundary
dichotomy.** For every block count `B ≥ 1`, unary selector `t` on the
`136*B-1` byte positions of a `B`-block Keccak-256 rate absorption,
byte register `M`, and actual length `L` (one past the last true
selector bit, stated by its characterizing properties), the masking
construction's `B`-block output stream has length `1088*B` and:
it equals EthLib's pad10*1 padded stream of the actual message
**iff** `136*(B-1) ≤ L`; below that threshold it is not the padded
stream of *any* message; the selector weight is at most `L` with
equality iff the selector is a threshold; and false-selector bytes
are forced (`1` at the actual-length drop, `0` above it). The
resurrection selector `true, false, true, …, true` attains actual
length `136*B-1` with strictly smaller weight in every `B ≥ 2`.
This closes the multi-block limitation of the one-block selector
defect classification (keccak-proving #829). -/
theorem result :
    (∀ (B : Nat), 1 ≤ B → ∀ (t : Nat → Bool) (M : Nat → Nat) (L : Nat),
      (∀ b, b < 136 * B - 1 → M b < 256) →
      L ≤ 136 * B - 1 →
      (∀ b, L ≤ b → b < 136 * B - 1 → t b = false) →
      (L = 0 ∨ t (L - 1) = true) →
      (((List.range (136 * B)).map (fun b => UInt8.ofNat (if b < 136 * B - 1 then (if t b then Nat.xor (M b) (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0) else (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0)) else 128 + (if t (136 * B - 2) then 1 else 0)))).flatMap EthLib.Cryptography.Models.KeccakBits.byteBits).length = 1088 * B ∧
      (136 * (B - 1) ≤ L ↔
        (((List.range (136 * B)).map (fun b => UInt8.ofNat (if b < 136 * B - 1 then (if t b then Nat.xor (M b) (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0) else (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0)) else 128 + (if t (136 * B - 2) then 1 else 0)))).flatMap EthLib.Cryptography.Models.KeccakBits.byteBits) = EthLib.Cryptography.Models.KeccakBits.padded 1088 (⟨((List.range L).map (fun b => UInt8.ofNat (if t b then Nat.xor (M b) (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0) else (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0)))).toArray⟩ : ByteArray)) ∧
      (L < 136 * (B - 1) → ∀ msg : ByteArray,
        (((List.range (136 * B)).map (fun b => UInt8.ofNat (if b < 136 * B - 1 then (if t b then Nat.xor (M b) (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0) else (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0)) else 128 + (if t (136 * B - 2) then 1 else 0)))).flatMap EthLib.Cryptography.Models.KeccakBits.byteBits) ≠ EthLib.Cryptography.Models.KeccakBits.padded 1088 msg) ∧
      ((List.range (136 * B - 1)).filter t).length ≤ L ∧
      (((List.range (136 * B - 1)).filter t).length = L ↔ ∀ b, b < L → t b = true) ∧
      (⟨((List.range L).map (fun b => UInt8.ofNat (if t b then Nat.xor (M b) (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0) else (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0)))).toArray⟩ : ByteArray).size = L ∧
      (∀ b, b < 136 * B - 1 →
        (b = L → (if t b then Nat.xor (M b) (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0) else (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0)) = 1) ∧ (L < b → (if t b then Nat.xor (M b) (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0) else (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0)) = 0) ∧
        (t b = false → (if t b then Nat.xor (M b) (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0) else (if Bool.xor (if b = 0 then true else t (b - 1)) (t b) then 1 else 0)) = (if b = 0 then 1 else if t (b - 1) then 1 else 0)))) ∧
    (∀ B : Nat, 2 ≤ B →
      ((List.range (136 * B - 1)).filter (fun b => decide (b ≠ 1))).length
        < 136 * B - 1 ∧
      (fun b => decide (b ≠ 1)) 0 = true ∧
      (fun b => decide (b ≠ 1)) 1 = false ∧
      (fun b => decide (b ≠ 1)) (136 * B - 2) = true) := by
  constructor
  · intro B hB t M L hM hLle hLfalse hLlast
    have hLuniq : L = lastLen (136 * B - 1) t := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- L < lastLen: the last true bit is at or above L
        have hpos : 0 < lastLen (136 * B - 1) t := by omega
        have ht := lastLen_pred_true (t := t) (n := 136 * B - 1) hpos
        have hf := hLfalse (lastLen (136 * B - 1) t - 1) (by omega) (by
          have := lastLen_le (136 * B - 1) t
          omega)
        rw [ht] at hf
        simp at hf
      · -- lastLen < L: then t (L-1) is true below the bound
        rcases hLlast with h0 | ht
        · omega
        · have hle := le_lastLen (n := 136 * B - 1) (b := L - 1) (by omega) ht
          omega
    subst hLuniq
    refine ⟨stream_length t M B, ⟨?_, ?_⟩, ?_, wt_le_lastLen t _,
      ⟨threshold_of_wt_eq, wt_eq_of_threshold⟩, actual_size t M B, ?_⟩
    · intro hge
      exact stream_eq_padded_of_ge hB hM hge
    · intro heq
      by_contra hlt
      push_neg at hlt
      exact stream_not_padded_of_lt hB hM hlt (actual t M B) heq
    · intro hlt
      exact stream_not_padded_of_lt hB hM hlt
    · intro b hb
      refine ⟨?_, ?_, fun hf => outB_of_false hf⟩
      · intro hbL
        rw [hbL]
        exact outB_at_lastLen (by rw [← hbL]; exact hb)
      · intro hLb
        exact outB_above_lastLen hb hLb
  · intro B hB
    have hact : lastLen (136 * B - 1) (fun b => decide (b ≠ 1)) = 136 * B - 1 := by
      have h1 : (136 * B - 2) + 1 ≤
          lastLen (136 * B - 1) (fun b => decide (b ≠ 1)) :=
        le_lastLen (by omega) (by simp; omega)
      have h2 := lastLen_le (136 * B - 1) (fun b => decide (b ≠ 1))
      omega
    refine ⟨?_, by decide, by decide, by simp; omega⟩
    show wt (fun b => decide (b ≠ 1)) (136 * B - 1) < 136 * B - 1
    have hw := wt_le_lastLen (fun b => decide (b ≠ 1)) (136 * B - 1)
    rw [hact] at hw
    by_contra hc
    push_neg at hc
    have hweq : wt (fun b => decide (b ≠ 1)) (136 * B - 1) = 136 * B - 1 := by omega
    have hthr := threshold_of_wt_eq (t := fun b => decide (b ≠ 1))
      (n := 136 * B - 1) (by rw [hact]; exact hweq)
    have h1 := hthr 1 (by rw [hact]; omega)
    simp at h1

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
