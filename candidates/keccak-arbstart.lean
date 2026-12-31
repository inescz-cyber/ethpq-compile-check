import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Proofs.Hash.Keccak.Basic
import EthLib.Cryptography.Proofs.Hash.Keccak.Hasher
import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import EthLib.Base.Proofs.Bytes
import Mathlib.Tactic

open EthLib.Cryptography.Hash.Keccak
open EthLib.Cryptography.Hash.Keccak.Internal
open EthLib.Base (byteAtOrZero)

namespace Contribution

theorem absorb0 (h : Hasher256) (m : ByteArray)
    (hT : h.pending.size + m.size < 136) :
    h.absorb m = ⟨h.state, h.pending ++ m⟩ := by
  unfold Hasher256.absorb
  have hc : (h.pending ++ m).size / RATE_256 = 0 := by
    rw [ByteArray.size_append]
    exact Nat.div_eq_of_lt (by unfold RATE_256; omega)
  rw [hc]
  simp [Internal.absorbBlocks, RATE_256]
  sorry

theorem absorb1 (h : Hasher256) (m : ByteArray)
    (hT : 136 ≤ h.pending.size + m.size) (hT2 : h.pending.size + m.size < 272) :
    (h.absorb m).state
      = keccakF (absorbBlock 136 h.state (laneAt (h.pending ++ m)) 0)
    ∧ (h.absorb m).pending
      = (h.pending ++ m).extract 136 (h.pending ++ m).size := by
  unfold Hasher256.absorb
  have hc : (h.pending ++ m).size / RATE_256 = 1 := by
    rw [ByteArray.size_append]
    unfold RATE_256
    omega
  rw [hc]
  constructor
  · simp [Internal.absorbBlocks, RATE_256]
  · simp [RATE_256]

theorem absorb2 (h : Hasher256) (m : ByteArray)
    (hT : 272 ≤ h.pending.size + m.size) (hT2 : h.pending.size + m.size < 408) :
    (h.absorb m).state
      = keccakF (absorbBlock 136
          (keccakF (absorbBlock 136 h.state (laneAt (h.pending ++ m)) 0))
          (laneAt (h.pending ++ m)) 136)
    ∧ (h.absorb m).pending
      = (h.pending ++ m).extract 272 (h.pending ++ m).size := by
  unfold Hasher256.absorb
  have hc : (h.pending ++ m).size / RATE_256 = 2 := by
    rw [ByteArray.size_append]
    unfold RATE_256
    omega
  rw [hc]
  constructor
  · simp [Internal.absorbBlocks, RATE_256]
  · simp [RATE_256]

theorem absorbBlock_getD (S : State) (read : Nat → UInt64) (start i : Nat)
    (hi : i < 25) :
    (absorbBlock 136 S read start).getD i
      = S.getD i ^^^ (if i < 17 then read (start + 8 * i) else 0) := by
  interval_cases i <;> rfl

def blockOf (v : Nat → UInt64) : ByteArray :=
  ⟨(lanesBytes ((List.range 17).map v).toArray).toArray⟩

theorem blockOf_size (v : Nat → UInt64) : (blockOf v).size = 136 := by
  simp [blockOf, lanesBytes]

theorem laneAt_blockOf (v : Nat → UInt64) (i : Nat) (hi : i < 17) :
    laneAt (blockOf v) (8 * i) = v i := by
  unfold blockOf
  rw [laneAt_lanesBytes]
  simp [laneOfArray, hi]

theorem xor_cancel (a b c : UInt64) (h : a ^^^ b = a ^^^ c) : b = c :=
  (UInt64.xor_left_inj a).1 h

theorem byte_of_lane (b1 b2 : ByteArray) (s : Nat)
    (h : laneAt b1 s = laneAt b2 s) (k : Nat) (hk : k < 8) :
    byteAtOrZero b1 (s + k) = byteAtOrZero b2 (s + k) := by
  rw [← getD_bytesOfLane_laneAt b1 s k hk, ← getD_bytesOfLane_laneAt b2 s k hk, h]

end Contribution
