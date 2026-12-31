import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Proofs.Hash.Keccak.Basic
import EthLib.Cryptography.Proofs.Hash.Keccak.Hasher
import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import EthLib.Base.Proofs.Bytes
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

open EthLib.Cryptography.Hash.Keccak
open EthLib.Cryptography.Hash.Keccak.Internal
open EthLib.Base (byteAtOrZero byteAtOrZero_append byteAtOrZero_extract
  byteAtOrZero_of_size_le byteAtOrZero_mk eq_of_byteAtOrZero)

namespace Contribution

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-- Capacity lanes 17..24 of a state. -/
def cap (S : State) : Fin 8 → UInt64 := fun i => S.getD (17 + i.val)

/-- Injectivity of `h.absorb` on messages of exactly `L` bytes. -/
def InjLen (h : Hasher256) (L : Nat) : Prop :=
  ∀ m1 m2 : ByteArray, m1.size = L → m2.size = L →
    h.absorb m1 = h.absorb m2 → m1 = m2

/-- Injectivity of the capacity map: first-block completions of `h`
(size `136 - h.pending.size`) are determined by the capacity lanes
of the state after absorbing them. -/
def CapInj (h : Hasher256) : Prop :=
  ∀ x1 x2 : ByteArray, x1.size = 136 - h.pending.size →
    x2.size = 136 - h.pending.size →
    cap (h.absorb x1).state = cap (h.absorb x2).state → x1 = x2

theorem byte_ext {a b : ByteArray} (hsize : a.size = b.size)
    (h : ∀ i < a.size, byteAtOrZero a i = byteAtOrZero b i) : a = b := by
  apply eq_of_byteAtOrZero hsize
  intro i
  by_cases hi : i < a.size
  · exact h i hi
  · rw [byteAtOrZero_of_size_le (Nat.le_of_not_lt hi),
      byteAtOrZero_of_size_le (by omega)]

theorem byte_append_left (a b : ByteArray) {i : Nat} (hi : i < a.size) :
    byteAtOrZero (a ++ b) i = byteAtOrZero a i := by
  rw [byteAtOrZero_append, if_pos hi]

theorem byte_append_right (a b : ByteArray) (i : Nat) :
    byteAtOrZero (a ++ b) (a.size + i) = byteAtOrZero b i := by
  rw [byteAtOrZero_append, if_neg (by omega), Nat.add_sub_cancel_left]

theorem hasher_ext {a b : Hasher256} (hs : a.state = b.state)
    (hp : a.pending = b.pending) : a = b := by
  cases a; cases b; simp_all

theorem pending_eq_empty {a : ByteArray} (h : a.size = 0) : a = ByteArray.empty := by
  apply byte_ext (by simp [h])
  intro i hi; omega

theorem absorb0 (h : Hasher256) (m : ByteArray)
    (hT : h.pending.size + m.size < 136) :
    (h.absorb m).state = h.state
    ∧ (h.absorb m).pending = (h.pending ++ m).extract 0 (h.pending ++ m).size := by
  have hc : (h.pending.size + m.size) / 136 = 0 := by omega
  constructor <;> simp [Hasher256.absorb, hc, Internal.absorbBlocks, RATE_256]

theorem absorb1 (h : Hasher256) (m : ByteArray)
    (hT : 136 ≤ h.pending.size + m.size) (hT2 : h.pending.size + m.size < 272) :
    (h.absorb m).state
      = keccakF (absorbBlock 136 h.state (laneAt (h.pending ++ m)) 0)
    ∧ (h.absorb m).pending
      = (h.pending ++ m).extract 136 (h.pending ++ m).size := by
  have hc : (h.pending.size + m.size) / 136 = 1 := by omega
  constructor <;> simp [Hasher256.absorb, hc, Internal.absorbBlocks, RATE_256]

theorem absorb2 (h : Hasher256) (m : ByteArray)
    (hT : 272 ≤ h.pending.size + m.size) (hT2 : h.pending.size + m.size < 408) :
    (h.absorb m).state
      = keccakF (absorbBlock 136
          (keccakF (absorbBlock 136 h.state (laneAt (h.pending ++ m)) 0))
          (laneAt (h.pending ++ m)) 136)
    ∧ (h.absorb m).pending
      = (h.pending ++ m).extract 272 (h.pending ++ m).size := by
  have hc : (h.pending.size + m.size) / 136 = 2 := by omega
  constructor <;> simp [Hasher256.absorb, hc, Internal.absorbBlocks, RATE_256]

theorem absorbBlock_getD (S : State) (read : Nat → UInt64) (start i : Nat)
    (hi : i < 25) :
    (absorbBlock 136 S read start).getD i
      = S.getD i ^^^ (if i < 17 then read (start + 8 * i) else 0) := by
  interval_cases i <;> rfl

theorem state_ext_getD {A B : State} (h : ∀ i < 25, A.getD i = B.getD i) : A = B := by
  apply State.ext_get
  intro i
  exact h i.val i.isLt

theorem xor_cancel_left (a b c : UInt64) (h : a ^^^ b = a ^^^ c) : b = c := by
  have h' : b ^^^ a = c ^^^ a := by
    rw [UInt64.xor_comm b a, UInt64.xor_comm c a]; exact h
  exact (UInt64.xor_left_inj a).1 h'

theorem byte_of_lane (b1 b2 : ByteArray) (s : Nat)
    (h : laneAt b1 s = laneAt b2 s) (k : Nat) (hk : k < 8) :
    byteAtOrZero b1 (s + k) = byteAtOrZero b2 (s + k) := by
  rw [← getD_bytesOfLane_laneAt b1 s k hk, ← getD_bytesOfLane_laneAt b2 s k hk, h]

/-- Equal absorbed blocks over the same state have equal block bytes. -/
theorem absorbBlock_eq_bytes {S : State} {b1 b2 : ByteArray} {s : Nat}
    (h : absorbBlock 136 S (laneAt b1) s = absorbBlock 136 S (laneAt b2) s)
    (j : Nat) (hj : j < 136) :
    byteAtOrZero b1 (s + j) = byteAtOrZero b2 (s + j) := by
  have hi : j / 8 < 17 := by omega
  have hlane : laneAt b1 (s + 8 * (j / 8)) = laneAt b2 (s + 8 * (j / 8)) := by
    have hg := congrArg (fun T : State => T.getD (j / 8)) h
    rw [absorbBlock_getD _ _ _ _ (by omega), absorbBlock_getD _ _ _ _ (by omega),
      if_pos hi, if_pos hi] at hg
    exact xor_cancel_left _ _ _ hg
  have hb := byte_of_lane b1 b2 (s + 8 * (j / 8)) hlane (j % 8) (Nat.mod_lt _ (by decide))
  rwa [show s + 8 * (j / 8) + j % 8 = s + j by omega] at hb

theorem byte_pending_extract {b : ByteArray} {k j : Nat}
    (hj : k + j < b.size) :
    byteAtOrZero (b.extract k b.size) j = byteAtOrZero b (k + j) := by
  rw [byteAtOrZero_extract, if_pos (by simp; omega)]

def blockOf (v : Nat → UInt64) : ByteArray :=
  ⟨(lanesBytes ((List.range 17).map v).toArray).toArray⟩

theorem blockOf_size (v : Nat → UInt64) : (blockOf v).size = 136 := by
  unfold blockOf
  simp [length_lanesBytes]

theorem laneAt_blockOf (v : Nat → UInt64) (i : Nat) (hi : i < 17) :
    laneAt (blockOf v) (8 * i) = v i := by
  unfold blockOf
  rw [laneAt_lanesBytes]
  simp [laneOfArray, hi]

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

theorem zeros_size (n : Nat) : (zeros n).size = n := by simp [zeros]

/-- One-block regime: `p + L ≤ 271` is always injective. -/
theorem inj_le (h : Hasher256) (L : Nat) (hL : h.pending.size + L ≤ 271) :
    InjLen h L := by
  intro m1 m2 hs1 hs2 heq
  have hbytes : ∀ j < h.pending.size + L,
      byteAtOrZero (h.pending ++ m1) j = byteAtOrZero (h.pending ++ m2) j := by
    intro j hj
    by_cases hT : h.pending.size + L < 136
    · have hp := congrArg Hasher256.pending heq
      rw [(absorb0 h m1 (by omega)).2, (absorb0 h m2 (by omega)).2] at hp
      have e1 := byte_pending_extract (b := h.pending ++ m1) (k := 0) (j := j)
        (by simp [ByteArray.size_append, hs1]; omega)
      have e2 := byte_pending_extract (b := h.pending ++ m2) (k := 0) (j := j)
        (by simp [ByteArray.size_append, hs2]; omega)
      rw [Nat.zero_add] at e1 e2
      rw [← e1, ← e2, hp]
    · have hs := congrArg Hasher256.state heq
      rw [(absorb1 h m1 (by omega) (by omega)).1,
        (absorb1 h m2 (by omega) (by omega)).1] at hs
      have hblock := keccakF_injective hs
      by_cases hj136 : j < 136
      · simpa using absorbBlock_eq_bytes hblock j hj136
      · have hp := congrArg Hasher256.pending heq
        rw [(absorb1 h m1 (by omega) (by omega)).2,
          (absorb1 h m2 (by omega) (by omega)).2] at hp
        have e1 := byte_pending_extract (b := h.pending ++ m1) (k := 136) (j := j - 136)
          (by simp [ByteArray.size_append, hs1]; omega)
        have e2 := byte_pending_extract (b := h.pending ++ m2) (k := 136) (j := j - 136)
          (by simp [ByteArray.size_append, hs2]; omega)
        rw [show 136 + (j - 136) = j by omega] at e1 e2
        rw [← e1, ← e2, hp]
  apply byte_ext (by rw [hs1, hs2])
  intro j hj
  rw [hs1] at hj
  have := hbytes (h.pending.size + j) (by omega)
  rwa [byte_append_right, byte_append_right] at this

/-- Two-block regime: injectivity is exactly capacity-map injectivity. -/
theorem two_block_iff (h : Hasher256) (hp : h.pending.size < 136) (L : Nat)
    (hL1 : 272 ≤ h.pending.size + L) (hL2 : h.pending.size + L < 408) :
    InjLen h L ↔ CapInj h := by
  constructor
  · -- Compensation: a capacity collision gives a message collision.
    intro hinj x1 x2 hx1 hx2 hcap
    set S1 := (h.absorb x1).state with hS1
    set S2 := (h.absorb x2).state with hS2
    set b1 := blockOf (fun _ => 0) with hb1
    set b2 := blockOf (fun i => S2.getD i ^^^ (S1.getD i ^^^ laneAt b1 (8 * i))) with hb2
    set t := zeros (L - (272 - h.pending.size)) with ht
    have hsize : ∀ (x b : ByteArray), x.size = 136 - h.pending.size → b.size = 136 →
        (x ++ b ++ t).size = L := by
      intro x b hx hb
      simp [ByteArray.size_append, hx, hb, ht, zeros_size]
      omega
    have habsorb : ∀ (x b : ByteArray), x.size = 136 - h.pending.size → b.size = 136 →
        h.absorb (x ++ b ++ t) = ((h.absorb x).absorb b).absorb t := by
      intro x b hx hb
      rw [← absorb_absorb h (x ++ b) t, ← absorb_absorb h x b]
    have hmid : ∀ (x b : ByteArray), x.size = 136 - h.pending.size → b.size = 136 →
        (h.absorb x).absorb b
          = ⟨keccakF (absorbBlock 136 (h.absorb x).state (laneAt b) 0),
             ByteArray.empty⟩ := by
      intro x b hx hb
      have hpend : (h.absorb x).pending = ByteArray.empty := by
        apply pending_eq_empty
        rw [size_pending_absorb, hx]
        have : h.pending.size + (136 - h.pending.size) = 136 := by omega
        rw [this]
        rfl
      apply hasher_ext
      · have h1 := (absorb1 (h.absorb x) b (by simp [hpend, hb])
          (by simp [hpend, hb])).1
        rwa [hpend, ByteArray.empty_append] at h1
      · apply pending_eq_empty
        rw [size_pending_absorb, hpend, hb]
        rfl
    have hblock : absorbBlock 136 S1 (laneAt b1) 0
        = absorbBlock 136 S2 (laneAt b2) 0 := by
      apply state_ext_getD
      intro i hi
      rw [absorbBlock_getD _ _ _ _ hi, absorbBlock_getD _ _ _ _ hi]
      by_cases hi17 : i < 17
      · rw [if_pos hi17, if_pos hi17]
        simp only [Nat.zero_add]
        rw [hb2, laneAt_blockOf (fun i => S2.getD i ^^^ (S1.getD i ^^^ laneAt b1 (8 * i))) i hi17,
          ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
      · rw [if_neg hi17, if_neg hi17]
        have hcap_i := congrFun hcap ⟨i - 17, by omega⟩
        simp only [cap, show 17 + (i - 17) = i by omega] at hcap_i
        simp only [UInt64.xor_zero]
        rw [hS1, hS2]
        exact hcap_i
    have heq : h.absorb (x1 ++ b1 ++ t) = h.absorb (x2 ++ b2 ++ t) := by
      rw [habsorb x1 b1 hx1 (blockOf_size _), habsorb x2 b2 hx2 (blockOf_size _),
        hmid x1 b1 hx1 (blockOf_size _), hmid x2 b2 hx2 (blockOf_size _),
        ← hS1, ← hS2, hblock]
    have hm := hinj _ _ (hsize x1 b1 hx1 (blockOf_size _))
      (hsize x2 b2 hx2 (blockOf_size _)) heq
    apply byte_ext (by rw [hx1, hx2])
    intro j hj
    have e1 : byteAtOrZero (x1 ++ b1 ++ t) j = byteAtOrZero x1 j :=
      (byte_append_left (x1 ++ b1) t
        (by simp [ByteArray.size_append, hx1, blockOf_size]; omega)).trans
        (byte_append_left x1 b1 hj)
    have e2 : byteAtOrZero (x2 ++ b2 ++ t) j = byteAtOrZero x2 j :=
      (byte_append_left (x2 ++ b2) t
        (by simp [ByteArray.size_append, hx2, blockOf_size]; omega)).trans
        (byte_append_left x2 b2 (by rw [hx2, ← hx1]; exact hj))
    rw [← e1, ← e2, hm]
  · -- Recovery: capacity injectivity recovers both blocks and the tail.
    intro hcap m1 m2 hs1 hs2 heq
    set x1 := m1.extract 0 (136 - h.pending.size) with hx1def
    set x2 := m2.extract 0 (136 - h.pending.size) with hx2def
    have hxsize : ∀ m : ByteArray, m.size = L →
        (m.extract 0 (136 - h.pending.size)).size = 136 - h.pending.size := by
      intro m hm
      simp [ByteArray.size_extract, hm]
      omega
    have hx1 : x1.size = 136 - h.pending.size := hxsize m1 hs1
    have hx2 : x2.size = 136 - h.pending.size := hxsize m2 hs2
    -- The first-block state of the two-block absorb is `(h.absorb x).state`.
    have hfirst : ∀ m : ByteArray, m.size = L →
        (h.absorb (m.extract 0 (136 - h.pending.size))).state
          = keccakF (absorbBlock 136 h.state (laneAt (h.pending ++ m)) 0) := by
      intro m hm
      have h1 := (absorb1 h (m.extract 0 (136 - h.pending.size))
        (by rw [hxsize m hm]; omega) (by rw [hxsize m hm]; omega)).1
      rw [h1]
      congr 1
      have hcong := absorbBlock_congr lanes_rate h.state
        (a := h.pending ++ m.extract 0 (136 - h.pending.size))
        (b := h.pending ++ m) (s := 0) (t := 0) (fun j hj => by
          have hj136 : j < 136 := hj
          simp only [Nat.zero_add]
          by_cases hjp : j < h.pending.size
          · rw [byte_append_left _ _ hjp, byte_append_left _ _ hjp]
          · have e1 : byteAtOrZero (h.pending ++ m.extract 0 (136 - h.pending.size)) j
                = byteAtOrZero m (j - h.pending.size) := by
              rw [byteAtOrZero_append, if_neg hjp, byteAtOrZero_extract,
                if_pos (by simp [hm]; omega), Nat.zero_add]
            have e2 : byteAtOrZero (h.pending ++ m) j
                = byteAtOrZero m (j - h.pending.size) := by
              rw [byteAtOrZero_append, if_neg hjp]
            rw [e1, e2])
      exact hcong
    have hstate := congrArg Hasher256.state heq
    rw [(absorb2 h m1 (by omega) (by omega)).1,
      (absorb2 h m2 (by omega) (by omega)).1,
      ← hfirst m1 hs1, ← hfirst m2 hs2] at hstate
    have hblock := keccakF_injective hstate
    have hcap_eq : cap (h.absorb x1).state = cap (h.absorb x2).state := by
      funext i
      have hg := congrArg (fun T : State => T.getD (17 + i.val)) hblock
      rw [absorbBlock_getD _ _ _ _ (by omega), absorbBlock_getD _ _ _ _ (by omega),
        if_neg (by omega), if_neg (by omega)] at hg
      simpa [cap] using hg
    have hxeq : x1 = x2 := hcap x1 x2 hx1 hx2 hcap_eq
    have hS : (h.absorb x1).state = (h.absorb x2).state := by rw [hxeq]
    rw [hS] at hblock
    apply byte_ext (by rw [hs1, hs2])
    intro j hj
    rw [hs1] at hj
    by_cases hq : h.pending.size + j < 136
    · have e1 : byteAtOrZero x1 j = byteAtOrZero m1 j := by
        rw [hx1def, byteAtOrZero_extract, if_pos (by simp [hs1]; omega), Nat.zero_add]
      have e2 : byteAtOrZero x2 j = byteAtOrZero m2 j := by
        rw [hx2def, byteAtOrZero_extract, if_pos (by simp [hs2]; omega), Nat.zero_add]
      rw [← e1, ← e2, hxeq]
    · by_cases hq2 : h.pending.size + j < 272
      · have hb := absorbBlock_eq_bytes hblock (h.pending.size + j - 136) (by omega)
        rw [show 136 + (h.pending.size + j - 136) = h.pending.size + j by omega,
          byte_append_right, byte_append_right] at hb
        exact hb
      · have hpend := congrArg Hasher256.pending heq
        rw [(absorb2 h m1 (by omega) (by omega)).2,
          (absorb2 h m2 (by omega) (by omega)).2] at hpend
        have e1 := byte_pending_extract (b := h.pending ++ m1) (k := 272)
          (j := h.pending.size + j - 272)
          (by simp [ByteArray.size_append, hs1]; omega)
        have e2 := byte_pending_extract (b := h.pending ++ m2) (k := 272)
          (j := h.pending.size + j - 272)
          (by simp [ByteArray.size_append, hs2]; omega)
        rw [show 272 + (h.pending.size + j - 272) = h.pending.size + j by omega,
          byte_append_right] at e1
        rw [show 272 + (h.pending.size + j - 272) = h.pending.size + j by omega,
          byte_append_right] at e2
        rw [← e1, ← e2, hpend]

/-- Sharpness: with at most 71 pending bytes the capacity map is never
injective (65 free bytes into 64 capacity bytes). -/
theorem cap_not_inj (h : Hasher256) (hp : h.pending.size ≤ 71) : ¬ CapInj h := by
  intro hcap
  set n := 136 - h.pending.size with hn
  have hn65 : 65 ≤ n := by omega
  -- Embed 65 free bytes into a first-block completion, rest zero.
  set xOf : (Fin 65 → UInt8) → ByteArray := fun f =>
    ⟨Array.ofFn f ++ Array.replicate (n - 65) 0⟩ with hxOf
  have hxOf_size : ∀ f, (xOf f).size = n := by
    intro f
    simp [hxOf]
    omega
  have hxOf_byte : ∀ (f : Fin 65 → UInt8) (i : Fin 65),
      byteAtOrZero (xOf f) i.val = f i := by
    intro f i
    simp only [hxOf, EthLib.Base.byteAtOrZero_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_append_left (show i.val < (Array.ofFn f).size by simp [i.isLt]),
      Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
  have hinj : Function.Injective
      (fun f : Fin 65 → UInt8 => cap (h.absorb (xOf f)).state) := by
    intro f g hfg
    have hx : xOf f = xOf g := hcap _ _ (hxOf_size f) (hxOf_size g) hfg
    funext i
    rw [← hxOf_byte f i, ← hxOf_byte g i, hx]
  have hcard := Fintype.card_le_of_injective _ hinj
  have hdom : Fintype.card (Fin 65 → UInt8) = 2 ^ 520 := by
    have h8 : Fintype.card UInt8 = 2 ^ 8 := by
      rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
    rw [Fintype.card_fun, Fintype.card_fin, h8, ← pow_mul]
  have hcod : Fintype.card (Fin 8 → UInt64) = 2 ^ 512 := by
    have h64 : Fintype.card UInt64 = 2 ^ 64 := by
      rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64]
    rw [Fintype.card_fun, Fintype.card_fin, h64, ← pow_mul]
  rw [hdom, hcod] at hcard
  have : (2 : Nat) ^ 512 < 2 ^ 520 :=
    Nat.pow_lt_pow_right (by decide) (by decide)
  omega

/-- Exact classification for arbitrary starting hashers, below three blocks.
`h.absorb ByteArray.empty` normalizes invalid pending; `p'` is its pending
size. Injective at fixed length `L < 408 - p'` iff `L + p' ≤ 271` or the
capacity map of the normalized hasher is injective; and when `p' ≤ 71` the
capacity map is never injective, so `271 - p'` is the exact threshold. -/
theorem result :
    (∀ (h : Hasher256) (L : Nat),
      L < 408 - (h.absorb ByteArray.empty).pending.size →
      (InjLen h L ↔ L + (h.absorb ByteArray.empty).pending.size ≤ 271
        ∨ CapInj (h.absorb ByteArray.empty)))
    ∧ (∀ h : Hasher256, (h.absorb ByteArray.empty).pending.size ≤ 71 →
        ¬ CapInj (h.absorb ByteArray.empty)) := by
  constructor
  · intro h L hL
    set h' := h.absorb ByteArray.empty with hh'
    have hp' : h'.pending.size < 136 := by
      rw [hh', size_pending_absorb]
      exact Nat.mod_lt _ (by decide)
    have hnorm : InjLen h L ↔ InjLen h' L := by
      constructor <;> intro hinj m1 m2 hs1 hs2 heq
      · apply hinj m1 m2 hs1 hs2
        have e : ∀ m : ByteArray, h'.absorb m = h.absorb m := by
          intro m
          rw [hh', absorb_absorb, ByteArray.empty_append]
        rw [← e m1, ← e m2]
        exact heq
      · apply hinj m1 m2 hs1 hs2
        have e : ∀ m : ByteArray, h'.absorb m = h.absorb m := by
          intro m
          rw [hh', absorb_absorb, ByteArray.empty_append]
        rw [e m1, e m2]
        exact heq
    rw [hnorm]
    by_cases hle : L + h'.pending.size ≤ 271
    · constructor
      · intro _; exact Or.inl hle
      · intro _; exact inj_le h' L (by omega)
    · have htwo : InjLen h' L ↔ CapInj h' :=
        two_block_iff h' hp' L (by omega) (by omega)
      constructor
      · intro hinj; exact Or.inr (htwo.1 hinj)
      · intro hor
        rcases hor with hle' | hcap
        · omega
        · exact htwo.2 hcap
  · intro h hp
    exact cap_not_inj _ hp

set_option maxRecDepth 1000000 in
theorem witness_cap : CapInj ⟨State.zero, zeros 135⟩ := by
  intro x1 x2 hx1 hx2 hcap
  have hs1 : x1.size = 1 := by simpa [zeros_size] using hx1
  have hs2 : x2.size = 1 := by simpa [zeros_size] using hx2
  have key : ∀ b1 b2 : UInt8,
      cap ((⟨State.zero, zeros 135⟩ : Hasher256).absorb ⟨#[b1]⟩).state
        = cap ((⟨State.zero, zeros 135⟩ : Hasher256).absorb ⟨#[b2]⟩).state
      → b1 = b2 := by
    have hnodup : (List.ofFn (fun i : Fin 256 =>
        cap ((⟨State.zero, zeros 135⟩ : Hasher256).absorb
          ⟨#[UInt8.ofNat i.val]⟩).state)).Nodup := by decide
    intro b1 b2 hb
    have hget : (List.ofFn (fun i : Fin 256 =>
          cap ((⟨State.zero, zeros 135⟩ : Hasher256).absorb
            ⟨#[UInt8.ofNat i.val]⟩).state))[⟨b1.toNat, b1.toNat_lt⟩]'(by simp)
        = (List.ofFn (fun i : Fin 256 =>
          cap ((⟨State.zero, zeros 135⟩ : Hasher256).absorb
            ⟨#[UInt8.ofNat i.val]⟩).state))[⟨b2.toNat, b2.toNat_lt⟩]'(by simp) := by
      simp only [List.getElem_ofFn]
      simpa using hb
    have hfin := (List.Nodup.getElem_inj_iff hnodup).1 hget
    have : b1.toNat = b2.toNat := congrArg Fin.val hfin
    exact UInt8.toNat_inj.1 this
  have hbyte : byteAtOrZero x1 0 = byteAtOrZero x2 0 := by
    apply key
    have e1 : x1 = ⟨#[byteAtOrZero x1 0]⟩ := by
      apply byte_ext (by simp [hs1])
      intro i hi
      rw [hs1] at hi
      interval_cases i
      simp [byteAtOrZero, hs1]
    have e2 : x2 = ⟨#[byteAtOrZero x2 0]⟩ := by
      apply byte_ext (by simp [hs2])
      intro i hi
      rw [hs2] at hi
      interval_cases i
      simp [byteAtOrZero, hs2]
    rw [← e1, ← e2]
    exact hcap
  apply byte_ext (by rw [hs1, hs2])
  intro i hi
  rw [hs1] at hi
  interval_cases i
  exact hbyte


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
