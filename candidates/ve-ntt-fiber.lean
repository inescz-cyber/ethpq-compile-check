import Statement.Prover.Ntt
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open LeanVM.Parameters LeanVM.Prover

/-!
# Exact fiber of the pinned additive NTT encoder, outside the envelope

Merged verified-ethereum #1161 proves encoder correctness only in the
envelope `kappa + R <= 64` and `msg.size = 2 ^ kappa`, and records that
positions `p >= 2 ^ (kappa + R)` read the `getD` default and are not
characterised.  This record characterises the pinned encoder `ntt` for
*every* `kappa`, `R`, twiddle table and message, with no hypothesis at
all: the output always has size `2 ^ (kappa + R)`; it depends on the
message only through the window `msg.getD i 0` for `i < 2 ^ kappa`
(entries at or beyond `2 ^ kappa` are silently truncated, a short
message is zero-padded, and the canonical length-`2 ^ kappa` window
message gives the same output); and this dependence is exact, since
two messages give the same output iff their windows agree.  The
converse is the invertibility of every butterfly stage
`(u, v) |-> (u + t * v, u + t * v + v)`, for arbitrary twiddles `t`.
Positions at or beyond the output size read the default `0`.
-/

namespace Contribution

private theorem getD_ofFn {n : ℕ} (f : Fin n → K) (i : ℕ) (h : i < n) :
    (Array.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  simp [Array.getD, h, Array.getElem_ofFn]

private theorem pow2_pos (n : ℕ) : 0 < 2 ^ n := by positivity

private theorem array_ext_getD {a b : Array K} (hsize : a.size = b.size)
    (h : ∀ p, p < a.size → a.getD p 0 = b.getD p 0) : a = b := by
  apply Array.ext hsize
  intro i hi1 hi2
  have := h i hi1
  simpa [Array.getD, hi1, hi2] using this

private theorem stage_size (N i : ℕ) (tw a : Array K) :
    (nttStage N i tw a).size = 2 ^ N := by
  simp [nttStage, nttStage.nttStageAt]

/-- The two entries of one butterfly pair: at `lo = b * 2^(i+1) + j` and
`hi = lo + 2^i` with `j < 2^i`, the stage writes `u + t * v` and
`u + t * v + v`, where `u = a[lo]`, `v = a[hi]`, `t = tw[b]`. -/
private theorem stage_pair {N i b j : ℕ} (tw a : Array K)
    (hj : j < 2 ^ i) (hhi : b * 2 ^ (i + 1) + j + 2 ^ i < 2 ^ N) :
    (nttStage N i tw a).getD (b * 2 ^ (i + 1) + j) 0
        = a.getD (b * 2 ^ (i + 1) + j) 0
          + tw.getD b 0 * a.getD (b * 2 ^ (i + 1) + j + 2 ^ i) 0
      ∧ (nttStage N i tw a).getD (b * 2 ^ (i + 1) + j + 2 ^ i) 0
        = a.getD (b * 2 ^ (i + 1) + j) 0
          + tw.getD b 0 * a.getD (b * 2 ^ (i + 1) + j + 2 ^ i) 0
          + a.getD (b * 2 ^ (i + 1) + j + 2 ^ i) 0 := by
  have hA : 0 < 2 ^ i := pow2_pos i
  have hB : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
  have hjB : j < 2 ^ (i + 1) := by omega
  have hjaB : j + 2 ^ i < 2 ^ (i + 1) := by omega
  -- half-table index bound: 2 * (b * 2^i + j) < hi-entry index < 2^N
  have hN : 0 < N := by
    by_contra h
    push_neg at h
    interval_cases N
    simp at hhi
  have hhalf : b * 2 ^ i + j < 2 ^ (N - 1) := by
    have h2N : 2 ^ (N - 1) * 2 = 2 ^ N := by
      rw [← pow_succ]
      congr 1
      omega
    have hmul : b * 2 ^ (i + 1) = 2 * (b * 2 ^ i) := by rw [hB]; ring
    omega
  have hdiv_lo : (b * 2 ^ (i + 1) + j) / 2 ^ (i + 1) = b := by
    rw [Nat.mul_comm b (2 ^ (i + 1)), Nat.mul_add_div, Nat.div_eq_of_lt hjB, add_zero]
    positivity
  have hmod_lo : (b * 2 ^ (i + 1) + j) % 2 ^ (i + 1) = j := by
    rw [Nat.mul_add_mod_of_lt hjB]
  have hdiv_hi : (b * 2 ^ (i + 1) + (j + 2 ^ i)) / 2 ^ (i + 1) = b := by
    rw [Nat.mul_comm b (2 ^ (i + 1)), Nat.mul_add_div, Nat.div_eq_of_lt hjaB, add_zero]
    positivity
  have hmod_hi : (b * 2 ^ (i + 1) + (j + 2 ^ i)) % 2 ^ (i + 1) = j + 2 ^ i := by
    rw [Nat.mul_add_mod_of_lt hjaB]
  have hdiv_q : (b * 2 ^ i + j) / 2 ^ i = b := by
    rw [Nat.mul_comm b (2 ^ i), Nat.mul_add_div, Nat.div_eq_of_lt hj, add_zero]
    positivity
  have hmod_q : (b * 2 ^ i + j) % 2 ^ i = j := by
    rw [Nat.mul_add_mod_of_lt hj]
  have hmod_j : j % 2 ^ i = j := Nat.mod_eq_of_lt hj
  have hmod_ja : (j + 2 ^ i) % 2 ^ i = j := by
    rw [Nat.add_mod_right, hmod_j]
  have hlo_lt : b * 2 ^ (i + 1) + j < 2 ^ N := by omega
  constructor
  · unfold nttStage nttStage.nttStageAt
    rw [getD_ofFn _ _ hlo_lt]
    simp only []
    rw [hdiv_lo, hmod_lo, hmod_j, getD_ofFn _ _ hhalf, hdiv_q, hmod_q,
      if_pos hj]
    have hidx : b * 2 ^ (i + 1) + 2 ^ i + j = b * 2 ^ (i + 1) + j + 2 ^ i := by
      ring
    rw [hidx]
  · have hhi' : b * 2 ^ (i + 1) + (j + 2 ^ i) < 2 ^ N := by omega
    have heq : b * 2 ^ (i + 1) + j + 2 ^ i = b * 2 ^ (i + 1) + (j + 2 ^ i) := by
      ring
    rw [heq]
    unfold nttStage nttStage.nttStageAt
    rw [getD_ofFn _ _ hhi']
    simp only []
    rw [hdiv_hi, hmod_hi, hmod_ja, getD_ofFn _ _ hhalf, hdiv_q, hmod_q]
    have hnot : ¬ j + 2 ^ i < 2 ^ i := by omega
    rw [if_neg hnot]
    have hidx : b * 2 ^ (i + 1) + 2 ^ i + j = b * 2 ^ (i + 1) + (j + 2 ^ i) := by
      ring
    rw [hidx, ← heq]

/-- One stage is injective on arrays of the output size, for arbitrary
twiddles: `v` is the difference of the pair entries and `u` is recovered
from the low entry. -/
private theorem stage_injective {N i : ℕ} (hiN : i < N) (tw : Array K)
    {a a' : Array K} (ha : a.size = 2 ^ N) (ha' : a'.size = 2 ^ N)
    (h : nttStage N i tw a = nttStage N i tw a') : a = a' := by
  apply array_ext_getD (by rw [ha, ha'])
  intro p hp
  rw [ha] at hp
  -- decompose p into its butterfly pair (b, j), lo or hi
  set b := p / 2 ^ (i + 1) with hb
  set r := p % 2 ^ (i + 1) with hr
  have hB : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
  have hrB : r < 2 ^ (i + 1) := Nat.mod_lt _ (pow2_pos _)
  have hp_eq : p = b * 2 ^ (i + 1) + r := by
    calc p = 2 ^ (i + 1) * (p / 2 ^ (i + 1)) + p % 2 ^ (i + 1) :=
          (Nat.div_add_mod p _).symm
      _ = b * 2 ^ (i + 1) + r := by rw [hb, hr, Nat.mul_comm]
  -- the hi index of p's pair is inside the array
  have hhi_lt : b * 2 ^ (i + 1) + r % 2 ^ i + 2 ^ i < 2 ^ N := by
    have hle : b * 2 ^ (i + 1) ≤ p := by
      rw [hb]
      exact Nat.div_mul_le_self p _
    have hk : ∃ k, 2 ^ N = 2 ^ (i + 1) * k ∧ 0 < k := by
      refine ⟨2 ^ (N - (i + 1)), ?_, pow2_pos _⟩
      rw [← pow_add]
      congr 1
      omega
    obtain ⟨k, hkN, hkpos⟩ := hk
    have hbk : b < k := by
      have hlt : 2 ^ (i + 1) * b < 2 ^ (i + 1) * k := by
        rw [← hkN]
        have : b * 2 ^ (i + 1) < 2 ^ N := lt_of_le_of_lt hle hp
        rwa [Nat.mul_comm] at this
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hmod : r % 2 ^ i < 2 ^ i := Nat.mod_lt _ (pow2_pos _)
    have h1 : b * 2 ^ (i + 1) + r % 2 ^ i + 2 ^ i
        < b * 2 ^ (i + 1) + 2 ^ (i + 1) := by omega
    have h2 : b * 2 ^ (i + 1) + 2 ^ (i + 1) ≤ 2 ^ N := by
      rw [hkN]
      have : (b + 1) * 2 ^ (i + 1) ≤ k * 2 ^ (i + 1) :=
        Nat.mul_le_mul_right _ hbk
      calc b * 2 ^ (i + 1) + 2 ^ (i + 1) = (b + 1) * 2 ^ (i + 1) := by ring
        _ ≤ k * 2 ^ (i + 1) := this
        _ = 2 ^ (i + 1) * k := by ring
    omega
  have hj : r % 2 ^ i < 2 ^ i := Nat.mod_lt _ (pow2_pos _)
  obtain ⟨hlo_a, hhi_a⟩ := stage_pair (N := N) (i := i) (b := b)
    (j := r % 2 ^ i) tw a hj hhi_lt
  obtain ⟨hlo_a', hhi_a'⟩ := stage_pair (N := N) (i := i) (b := b)
    (j := r % 2 ^ i) tw a' hj hhi_lt
  have heq_lo : (nttStage N i tw a).getD (b * 2 ^ (i + 1) + r % 2 ^ i) 0
      = (nttStage N i tw a').getD (b * 2 ^ (i + 1) + r % 2 ^ i) 0 := by
    rw [h]
  have heq_hi : (nttStage N i tw a).getD (b * 2 ^ (i + 1) + r % 2 ^ i + 2 ^ i) 0
      = (nttStage N i tw a').getD (b * 2 ^ (i + 1) + r % 2 ^ i + 2 ^ i) 0 := by
    rw [h]
  rw [hlo_a, hlo_a'] at heq_lo
  rw [hhi_a, hhi_a'] at heq_hi
  -- recover v (hi entry) then u (lo entry)
  have hv : a.getD (b * 2 ^ (i + 1) + r % 2 ^ i + 2 ^ i) 0
      = a'.getD (b * 2 ^ (i + 1) + r % 2 ^ i + 2 ^ i) 0 := by
    linear_combination heq_hi - heq_lo
  have hu : a.getD (b * 2 ^ (i + 1) + r % 2 ^ i) 0
      = a'.getD (b * 2 ^ (i + 1) + r % 2 ^ i) 0 := by
    linear_combination heq_lo - tw.getD b 0 * hv
  by_cases hrlt : r < 2 ^ i
  · have hrmod : r % 2 ^ i = r := Nat.mod_eq_of_lt hrlt
    rw [hp_eq]
    rw [hrmod] at hu
    exact hu
  · have hrmod : r % 2 ^ i = r - 2 ^ i := by
      have hr2 : r = 2 ^ i + (r - 2 ^ i) := by omega
      conv_lhs => rw [hr2]
      rw [Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have : p = b * 2 ^ (i + 1) + r % 2 ^ i + 2 ^ i := by
      rw [hp_eq, hrmod]
      omega
    rw [this]
    exact hv

private theorem go_size (tws : Array (Array K)) (κ R : ℕ) :
    ∀ (m : ℕ) (a : Array K), a.size = 2 ^ (κ + R) →
      (ntt.go tws κ R m a).size = 2 ^ (κ + R) := by
  intro m
  induction m with
  | zero => intro a ha; exact ha
  | succ m ih =>
    intro a _
    show (ntt.go tws κ R m (nttStage (κ + R) m (tws.getD m #[]) a)).size
      = 2 ^ (κ + R)
    exact ih _ (stage_size _ _ _ _)

private theorem go_injective (tws : Array (Array K)) (κ R : ℕ) :
    ∀ (m : ℕ), m ≤ κ + R → ∀ {a a' : Array K},
      a.size = 2 ^ (κ + R) → a'.size = 2 ^ (κ + R) →
      ntt.go tws κ R m a = ntt.go tws κ R m a' → a = a' := by
  intro m
  induction m with
  | zero =>
    intro _ a a' _ _ h
    exact h
  | succ m ih =>
    intro hm a a' ha ha' h
    have hstage : nttStage (κ + R) m (tws.getD m #[]) a
        = nttStage (κ + R) m (tws.getD m #[]) a' := by
      apply ih (by omega) (stage_size _ _ _ _) (stage_size _ _ _ _)
      exact h
    exact stage_injective (by omega) _ ha ha' hstage

/-- The initial repeated window array of a message. -/
private def init (κ R : ℕ) (msg : Array K) : Array K :=
  Array.ofFn (n := 2 ^ (κ + R)) fun p => msg.getD (p.val % 2 ^ κ) 0

private theorem init_size (κ R : ℕ) (msg : Array K) :
    (init κ R msg).size = 2 ^ (κ + R) := by
  simp [init]

private theorem init_getD {κ R : ℕ} {msg : Array K} {p : ℕ}
    (hp : p < 2 ^ (κ + R)) :
    (init κ R msg).getD p 0 = msg.getD (p % 2 ^ κ) 0 := by
  unfold init
  rw [getD_ofFn _ p hp]

private theorem init_eq_iff {κ R : ℕ} {msg msg' : Array K} :
    init κ R msg = init κ R msg'
      ↔ ∀ i, i < 2 ^ κ → msg.getD i 0 = msg'.getD i 0 := by
  constructor
  · intro h i hi
    have hi' : i < 2 ^ (κ + R) :=
      lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
    have := congrArg (fun a : Array K => a.getD i 0) h
    rw [init_getD hi', init_getD hi', Nat.mod_eq_of_lt hi] at this
    exact this
  · intro h
    apply array_ext_getD (by rw [init_size, init_size])
    intro p hp
    rw [init_size] at hp
    rw [init_getD hp, init_getD hp]
    exact h _ (Nat.mod_lt _ (pow2_pos κ))

private theorem ntt_eq_go (tws : Array (Array K)) (κ R : ℕ) (msg : Array K) :
    ntt tws κ R msg = ntt.go tws κ R κ (init κ R msg) := rfl

/-- **Exact fiber of the pinned additive NTT, with no envelope.**
For every `κ`, `R`, twiddle table `tws` and messages `msg`, `msg'`:
the output has size exactly `2 ^ (κ + R)` (so positions at or beyond it
read the default `0`); the output equals the output of the canonical
length-`2 ^ κ` window message `Array.ofFn (fun i => msg.getD i 0)`
(truncation beyond the window and zero-padding inside it are silent);
and two messages have the same output iff their windows
`msg.getD i 0`, `i < 2 ^ κ`, agree.  This closes the in-envelope
limitation of merged #1161 for the encoder map itself: no
`κ + R ≤ 64` and no `msg.size = 2 ^ κ` hypothesis is needed. -/
theorem result :
    ∀ (κ R : ℕ) (tws : Array (Array K)) (msg msg' : Array K),
      (ntt tws κ R msg).size = 2 ^ (κ + R)
      ∧ (∀ p, 2 ^ (κ + R) ≤ p → (ntt tws κ R msg).getD p 0 = 0)
      ∧ ntt tws κ R msg
          = ntt tws κ R (Array.ofFn (n := 2 ^ κ) fun i => msg.getD i.val 0)
      ∧ (ntt tws κ R msg = ntt tws κ R msg'
          ↔ ∀ i, i < 2 ^ κ → msg.getD i 0 = msg'.getD i 0) := by
  intro κ R tws msg msg'
  have hsize : (ntt tws κ R msg).size = 2 ^ (κ + R) := by
    rw [ntt_eq_go]
    exact go_size tws κ R κ _ (init_size κ R msg)
  refine ⟨hsize, ?_, ?_, ?_⟩
  · intro p hp
    rw [Array.getD, dif_neg (by omega : ¬ p < (ntt tws κ R msg).size)]
  · rw [ntt_eq_go, ntt_eq_go]
    congr 1
    rw [init_eq_iff]
    intro i hi
    rw [getD_ofFn _ i hi]
  · rw [ntt_eq_go, ntt_eq_go, ← init_eq_iff]
    constructor
    · intro h
      exact go_injective tws κ R κ (by omega) (init_size κ R msg)
        (init_size κ R msg') h
    · intro h
      rw [h]

#print axioms result

end Contribution
