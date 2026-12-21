import VCVio.Algorithms.ComplementaryChecksum.Basic
import VCVio.Algorithms.RadixEncoding
import Mathlib.Tactic

namespace Contribution

open VCVio.Algorithms VCVio.Algorithms.RadixEncoding

/-- Digit-sum recursion: the fixed-width base-`w` digit sum splits off the
least significant digit. -/
private theorem ds_succ {w : ℕ} (hw : 1 < w) :
    ∀ (len c : ℕ),
      (digitsOfBaseW (c + 1) w (len + 1)).sum ≤
        (digitsOfBaseW c w (len + 1)).sum + 1 ∧
      (w ∣ c + 1 →
        (digitsOfBaseW (c + 1) w (len + 1)).sum ≤
          (digitsOfBaseW c w (len + 1)).sum) ∧
      (¬ w ∣ c + 1 →
        (digitsOfBaseW (c + 1) w (len + 1)).sum =
          (digitsOfBaseW c w (len + 1)).sum + 1) := by
  intro len
  induction len with
  | zero =>
      intro c
      obtain ⟨hnd, hd⟩ := div_mod_succ hw c
      rw [ds_succ_len, ds_succ_len, ds_zero, ds_zero, add_zero, add_zero]
      by_cases hcase : w ∣ c + 1
      · obtain ⟨-, hmod, hcmod⟩ := hd hcase
        rw [hmod, hcmod]
        refine ⟨by omega, fun _ => by omega, fun h => absurd hcase h⟩
      · obtain ⟨-, hmod⟩ := hnd hcase
        rw [hmod]
        refine ⟨by omega, fun h => absurd h hcase, fun _ => rfl⟩
  | succ len ih =>
      intro c
      obtain ⟨hnd, hd⟩ := div_mod_succ hw c
      rw [ds_succ_len, ds_succ_len]
      by_cases hcase : w ∣ c + 1
      · obtain ⟨hdiv, hmod, hcmod⟩ := hd hcase
        obtain ⟨ih1, -, -⟩ := ih (c / w)
        rw [hdiv, hmod, hcmod]
        refine ⟨by omega, fun _ => by omega, fun h => absurd hcase h⟩
      · obtain ⟨hdiv, hmod⟩ := hnd hcase
        rw [hdiv, hmod]
        refine ⟨by omega, fun h => absurd h hcase, fun _ => by omega⟩

/-- The defect `c - digitSum c` is nondecreasing, constant exactly on each
block of `w` consecutive integers, and strictly increases across blocks. -/
private theorem defect_mono {w : ℕ} (hw : 1 < w) {len : ℕ} (hlen : 0 < len) :
    ∀ (d c : ℕ),
      c - (digitsOfBaseW c w len).sum ≤
        (c + d) - (digitsOfBaseW (c + d) w len).sum ∧
      (c / w = (c + d) / w →
        c - (digitsOfBaseW c w len).sum =
          (c + d) - (digitsOfBaseW (c + d) w len).sum) ∧
      (c / w < (c + d) / w →
        c - (digitsOfBaseW c w len).sum <
          (c + d) - (digitsOfBaseW (c + d) w len).sum) := by
  obtain ⟨len, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len ≠ 0)
  intro d
  induction d with
  | zero =>
      intro c
      simp
  | succ d ih =>
      intro c
      obtain ⟨ih1, ih2, ih3⟩ := ih (c + 1)
      have hsucc := ds_succ hw len c
      have hle_c := (ds_le hw len c).1
      have hle_c1 := (ds_le hw len (c + 1)).1
      have hle_cd := (ds_le hw len (c + 1 + d)).1
      have hdivmono : (c + 1) / w ≤ (c + 1 + d) / w :=
        Nat.div_le_div_right (by omega)
      have hdivmono_c : c / w ≤ (c + 1) / w :=
        Nat.div_le_div_right (by omega)
      have heq : c + (d + 1) = c + 1 + d := by omega
      rw [heq]
      refine ⟨by omega, ?_, ?_⟩
      · intro hfloor
        have hnd : ¬ w ∣ c + 1 := by
          intro hd
          obtain ⟨hdiv, -, -⟩ := (div_mod_succ hw c).2 hd
          omega
        have hstep := hsucc.2.2 hnd
        obtain ⟨hdiv, -⟩ := (div_mod_succ hw c).1 hnd
        have := ih2 (by omega)
        omega
      · intro hfloor
        by_cases hd : w ∣ c + 1
        · have hstep := hsucc.2.1 hd
          omega
        · have hstep := hsucc.2.2 hd
          obtain ⟨hdiv, -⟩ := (div_mod_succ hw c).1 hd
          have := ih3 (by omega)
          omega

/-- Exact signer-work frontier of the FIPS 205 WOTS+ full digit word.
The digit sum of the checksum-appended word `ComplementaryChecksum.append (fun c => digitsOfBaseW c w l2) w dig` (definitionally the pinned SLH-DSA `wotsFullDigits dig w l1 l2`) is the total number of hash
chain steps a signer performs: message digits plus checksum digits. For
every bounded payload it lies between the digit sum of the maximal checksum
`l1 * (w - 1)` and `l1 * (w - 1)` itself. The upper end is attained exactly
when the complementary checksum is a single digit (`< w`); the lower end
exactly when the checksum lies in the same block of `w` consecutive integers
as the maximal checksum. Both ends are attained, by the all-zero and the
all-top payloads. -/
theorem result {dig : List ℕ} {w l1 l2 : ℕ} (hw : 1 < w)
    (hlen : dig.length = l1) (hbound : ∀ d ∈ dig, d < w)
    (hL2 : l1 * (w - 1) < w ^ l2) :
    (digitsOfBaseW (l1 * (w - 1)) w l2).sum ≤
        (ComplementaryChecksum.append (fun c => digitsOfBaseW c w l2) w dig).sum ∧
      (ComplementaryChecksum.append (fun c => digitsOfBaseW c w l2) w dig).sum ≤ l1 * (w - 1) ∧
      ((ComplementaryChecksum.append (fun c => digitsOfBaseW c w l2) w dig).sum = l1 * (w - 1) ↔
        ComplementaryChecksum.value w dig < w) ∧
      ((ComplementaryChecksum.append (fun c => digitsOfBaseW c w l2) w dig).sum =
          (digitsOfBaseW (l1 * (w - 1)) w l2).sum ↔
        (l1 * (w - 1)) / w = ComplementaryChecksum.value w dig / w) ∧
      (ComplementaryChecksum.append (fun c => digitsOfBaseW c w l2) w (List.replicate l1 0)).sum =
        (digitsOfBaseW (l1 * (w - 1)) w l2).sum ∧
      (ComplementaryChecksum.append (fun c => digitsOfBaseW c w l2) w (List.replicate l1 (w - 1))).sum =
        l1 * (w - 1) := by
  set M := l1 * (w - 1) with hM
  set c := ComplementaryChecksum.value w dig with hc
  have hsum : c + dig.sum = M := by
    have h := ComplementaryChecksum.value_add_sum_eq w dig hbound
    rw [hlen] at h
    exact h
  have hcM : c ≤ M := by omega
  have hfull : (ComplementaryChecksum.append (fun c => digitsOfBaseW c w l2) w dig).sum =
      dig.sum + (digitsOfBaseW c w l2).sum := by
    simp [ComplementaryChecksum.append, List.sum_append, ← hc]
  have hds_c := ds_le hw l2 c
  have hds_M := ds_le hw l2 M
  have hMd : c + (M - c) = M := by omega
  obtain ⟨hmono, heqfloor, hltfloor⟩ :
      c - (digitsOfBaseW c w l2).sum ≤ M - (digitsOfBaseW M w l2).sum ∧
      (c / w = M / w →
        c - (digitsOfBaseW c w l2).sum = M - (digitsOfBaseW M w l2).sum) ∧
      (c / w < M / w →
        c - (digitsOfBaseW c w l2).sum < M - (digitsOfBaseW M w l2).sum) := by
    by_cases hM0 : M = 0
    · have hc0 : c = 0 := by omega
      simp [hM0, hc0, ds_zero]
    · have hl2 : 0 < l2 := by
        by_contra h
        have hl20 : l2 = 0 := by omega
        subst hl20
        simp at hL2
        omega
      have h := defect_mono hw hl2 (M - c) c
      rwa [hMd] at h
  have hdivmono : c / w ≤ M / w := Nat.div_le_div_right hcM
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro heq
      rw [hfull] at heq
      have hds_eq : (digitsOfBaseW c w l2).sum = c := by omega
      exact hds_c.2 hds_eq
    · intro hlt
      rw [hfull, ds_eq_of_lt hw l2 c hlt (lt_of_le_of_lt hcM hL2)]
      omega
  · constructor
    · intro heq
      rw [hfull] at heq
      by_contra hne
      have hlt : c / w < M / w := by omega
      have := hltfloor hlt
      omega
    · intro hfloor
      rw [hfull]
      have := heqfloor hfloor.symm
      omega
  · have hval : ComplementaryChecksum.value w (List.replicate l1 0) = M := by
      simp [ComplementaryChecksum.value,
        List.sum_replicate, smul_eq_mul, hM, mul_comm]
    simp [ComplementaryChecksum.append, List.sum_append, hval]
  · have hval : ComplementaryChecksum.value w (List.replicate l1 (w - 1)) = 0 := by
      simp [ComplementaryChecksum.value]
    simp [ComplementaryChecksum.append, List.sum_append, hval, ds_zero, hM,
      List.sum_replicate, smul_eq_mul, mul_comm]

end Contribution

#print axioms Contribution.result
