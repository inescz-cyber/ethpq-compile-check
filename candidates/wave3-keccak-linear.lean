import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Contribution

/-- Column-parity plane of Keccak theta: `C x z`, `x` in `ZMod 5`,
`z` in `ZMod 64`, values in `ZMod 2`. -/
abbrev ParityPlane := ZMod 5 → ZMod 64 → ZMod 2

/-- Theta induced on column parities:
`(M C) x z = C x z + C (x-1) z + C (x+1) (z-1)`. -/
def Mop (C : ParityPlane) : ParityPlane := fun x z => C x z + C (x - 1) z + C (x + 1) (z - 1)

/-- Theta correction on parities, so `Mop = id + Eop` pointwise. -/
def Eop (C : ParityPlane) : ParityPlane := fun x z => C (x - 1) z + C (x + 1) (z - 1)

/-- Periodicity defect at scale `2^a`: `C x z + C x (z - 2^a)`. -/
def Pop (a : Nat) (C : ParityPlane) : ParityPlane :=
  fun x z => C x z + C x (z - ((2 ^ a : Nat) : ZMod 64))

/-- The operator `Q0` with `Pop a (Q0op a C) = Eop^[2^a] C +
Eop^[2^(a+1)] C + Eop^[3 * 2^a] C` (checked below). -/
def Q0op (a : Nat) (C : ParityPlane) : ParityPlane := fun x z =>
  C (x + 4 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
    + C (x + 2 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + 2 * ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
    + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
    + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) (z - 2 * ((2 ^ a : Nat) : ZMod 64))

/-- Inverse of the `x`-shift operator `S^s + S^(3s) + S^(4s)`,
`s = 2^a` in `ZMod 5`. -/
def Q1invop (a : Nat) (C : ParityPlane) : ParityPlane := fun x z =>
  C x z + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + 4 * ((2 ^ a : Nat) : ZMod 5)) z

/-- Remainder operator in `Q1invop a (Q0op a C) = C + Pop a (Rop a C)`. -/
def Rop (a : Nat) (C : ParityPlane) : ParityPlane := fun x z =>
  C (x + 2 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
    + C (x + 4 * ((2 ^ a : Nat) : ZMod 5)) z
    + C (x + ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
    + C (x + 2 * ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))

theorem two_ne_zero_zmod5 : (2 : ZMod 5) ≠ 0 := by decide

theorem add_self (u : ZMod 2) : u + u = 0 := by
  calc u + u = 2 * u := by ring
    _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem mul_two_zmod2 (u : ZMod 2) : u * 2 = 0 := by
  rw [mul_comm, two_mul]
  exact add_self u

theorem eq_of_add_eq_zero {u v : ZMod 2} (h : u + v = 0) : u = v := by
  calc u = (u + v) + v := by
        rw [add_assoc, add_self, add_zero]
    _ = v := by rw [h, zero_add]

theorem Mop_add (C D : ParityPlane) : Mop (C + D) = Mop C + Mop D := by
  funext x z
  simp only [Mop, Pi.add_apply]
  ring

theorem Eop_add (C D : ParityPlane) : Eop (C + D) = Eop C + Eop D := by
  funext x z
  simp only [Eop, Pi.add_apply]
  ring

theorem Pop_add (a : Nat) (C D : ParityPlane) : Pop a (C + D) = Pop a C + Pop a D := by
  funext x z
  simp only [Pop, Pi.add_apply]
  ring

theorem Q1invop_add (a : Nat) (C D : ParityPlane) :
    Q1invop a (C + D) = Q1invop a C + Q1invop a D := by
  funext x z
  simp only [Q1invop, Pi.add_apply]
  ring

theorem eq_of_add_eq_zero_par {C D : ParityPlane} (h : C + D = 0) : C = D := by
  funext x z
  have h1 := congrFun (congrFun h x) z
  simp only [Pi.add_apply, Pi.zero_apply] at h1
  exact eq_of_add_eq_zero h1

theorem iterate_add_of_add {F : ParityPlane → ParityPlane}
    (hF : ∀ C D, F (C + D) = F C + F D) (n : Nat) (C D : ParityPlane) :
    F^[n] (C + D) = F^[n] C + F^[n] D := by
  induction n generalizing C D with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, hF, ih]

theorem par_add_self (C : ParityPlane) : C + C = 0 := by
  funext x z
  simp only [Pi.add_apply, Pi.zero_apply]
  exact add_self _

/-- Frobenius for the correction: `Eop^[2^a]` is the two-tap operator
`C (x - 2^a) z + C (x + 2^a) (z - 2^a)`. -/
theorem Epow (a : Nat) (C : ParityPlane) (x : ZMod 5) (z : ZMod 64) :
    Eop^[2 ^ a] C x z
      = C (x - ((2 ^ a : Nat) : ZMod 5)) z
        + C (x + ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64)) := by
  induction a generalizing C x z with
  | zero =>
    simp only [pow_zero, Function.iterate_one, Nat.cast_one, Eop]
  | succ a ih =>
    have h2 : (2 : Nat) ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
    rw [h2, Function.iterate_add_apply, ih, ih, ih]
    have h5 : (((2 ^ a + 2 ^ a : Nat)) : ZMod 5)
        = ((2 ^ a : Nat) : ZMod 5) + ((2 ^ a : Nat) : ZMod 5) := by
      push_cast
      ring
    have h64 : (((2 ^ a + 2 ^ a : Nat)) : ZMod 64)
        = ((2 ^ a : Nat) : ZMod 64) + ((2 ^ a : Nat) : ZMod 64) := by
      push_cast
      ring
    rw [h5, h64]
    ring_nf
    simp [show (2 : ZMod 2) = 0 by decide]

/-- `Mop^[2^a] C = C + Eop^[2^a] C`. -/
theorem Mpow_eq (a : Nat) (C : ParityPlane) :
    Mop^[2 ^ a] C = C + Eop^[2 ^ a] C := by
  induction a generalizing C with
  | zero =>
    funext x z
    simp only [pow_zero, Function.iterate_one, Mop, Eop, Pi.add_apply]
    ring
  | succ a ih =>
    have h2 : (2 : Nat) ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
    rw [h2, Function.iterate_add_apply]
    calc Mop^[2 ^ a] (Mop^[2 ^ a] C)
        = Mop^[2 ^ a] (C + Eop^[2 ^ a] C) := by congr 1; exact ih C
      _ = Mop^[2 ^ a] C + Mop^[2 ^ a] (Eop^[2 ^ a] C) :=
          iterate_add_of_add Mop_add _ _ _
      _ = (C + Eop^[2 ^ a] C)
            + (Eop^[2 ^ a] C + Eop^[2 ^ a] (Eop^[2 ^ a] C)) := by
          rw [ih, ih]
      _ = C + Eop^[2 ^ a + 2 ^ a] C := by
          have hE : Eop^[2 ^ a] (Eop^[2 ^ a] C) = Eop^[2 ^ a + 2 ^ a] C := by
            rw [Function.iterate_add_apply]
          rw [hE]
          funext x z
          simp only [Pi.add_apply]
          ring_nf
          simp [show (2 : ZMod 2) = 0 by decide]

/-- `Eop^[3 * 2^a]` expanded: four taps. -/
theorem Epow_three (a : Nat) (C : ParityPlane) (x : ZMod 5) (z : ZMod 64) :
    Eop^[3 * 2 ^ a] C x z
      = C (x - 3 * ((2 ^ a : Nat) : ZMod 5)) z
        + C (x - ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64))
        + C (x + ((2 ^ a : Nat) : ZMod 5)) (z - 2 * ((2 ^ a : Nat) : ZMod 64))
        + C (x + 3 * ((2 ^ a : Nat) : ZMod 5)) (z - 3 * ((2 ^ a : Nat) : ZMod 64)) := by
  have h3 : 3 * 2 ^ a = 2 ^ a + 2 ^ (a + 1) := by ring
  rw [h3, Function.iterate_add_apply, Epow, Epow, Epow]
  have h5 : ((2 ^ (a + 1) : Nat) : ZMod 5) = 2 * ((2 ^ a : Nat) : ZMod 5) := by
    push_cast
    ring
  have h64 : ((2 ^ (a + 1) : Nat) : ZMod 64) = 2 * ((2 ^ a : Nat) : ZMod 64) := by
    push_cast
    ring
  rw [h5, h64]
  ring_nf

/-- Cube of the dyadic block `B = Mop^[2^a]`:
`B^[3] C = C + Eop^[2^a] C + Eop^[2^(a+1)] C + Eop^[3 * 2^a] C`. -/
theorem Bcube (a : Nat) (C : ParityPlane) :
    (Mop^[2 ^ a])^[3] C
      = C + Eop^[2 ^ a] C + Eop^[2 ^ (a + 1)] C + Eop^[3 * 2 ^ a] C := by
  have hB : ∀ D : ParityPlane, Mop^[2 ^ a] D = D + Eop^[2 ^ a] D :=
    fun D => Mpow_eq a D
  have h2 : (Mop^[2 ^ a])^[2] C = C + Eop^[2 ^ (a + 1)] C := by
    have : (Mop^[2 ^ a])^[2] = Mop^[2 ^ (a + 1)] := by
      rw [← Function.iterate_mul]
      congr 1
    rw [this, Mpow_eq]
  show (Mop^[2 ^ a])^[2 + 1] C = _
  rw [Function.iterate_succ_apply', h2,
    iterate_add_of_add Mop_add, hB, hB]
  have hE : Eop^[2 ^ a] (Eop^[2 ^ (a + 1)] C) = Eop^[3 * 2 ^ a] C := by
    rw [← Function.iterate_add_apply]
    congr 2
    ring
  rw [hE]
  funext x z
  simp only [Pi.add_apply]
  ring

/-- If `C` is `2^a`-periodic in `z`, the dyadic block cubed fixes it:
the three correction terms cancel in pairs. -/
theorem Bcube_fixed_of_periodic (a : Nat) (C : ParityPlane)
    (hper : ∀ x t z, C x (z + t * ((2 ^ a : Nat) : ZMod 64)) = C x z) :
    (Mop^[2 ^ a])^[3] C = C := by
  rw [Bcube]
  funext x z
  simp only [Pi.add_apply]
  rw [Epow, Epow, Epow_three]
  have hp1 : ∀ y : ZMod 5, C y (z - ((2 ^ a : Nat) : ZMod 64)) = C y z := by
    intro y
    have := hper y (-1) z
    rwa [neg_one_mul, ← sub_eq_add_neg] at this
  have hp2 : ∀ y : ZMod 5, C y (z - 2 * ((2 ^ a : Nat) : ZMod 64)) = C y z := by
    intro y
    have := hper y (-2) z
    rwa [show (-2 : ZMod 64) * ((2 ^ a : Nat) : ZMod 64)
      = - (2 * ((2 ^ a : Nat) : ZMod 64)) by ring, ← sub_eq_add_neg] at this
  have hp3 : ∀ y : ZMod 5, C y (z - 3 * ((2 ^ a : Nat) : ZMod 64)) = C y z := by
    intro y
    have := hper y (-3) z
    rwa [show (-3 : ZMod 64) * ((2 ^ a : Nat) : ZMod 64)
      = - (3 * ((2 ^ a : Nat) : ZMod 64)) by ring, ← sub_eq_add_neg] at this
  have h5 : ((2 ^ (a + 1) : Nat) : ZMod 5) = 2 * ((2 ^ a : Nat) : ZMod 5) := by
    push_cast
    ring
  have h64 : ((2 ^ (a + 1) : Nat) : ZMod 64) = 2 * ((2 ^ a : Nat) : ZMod 64) := by
    push_cast
    ring
  rw [h5, h64]
  simp only [hp1, hp2, hp3]
  ring_nf
  have hs5 : ((2 ^ a : Nat) : ZMod 5) * 5 = 0 := by
    rw [mul_comm, show (5 : ZMod 5) = 0 by decide, zero_mul]
  have e1 : ∀ y : ZMod 5, y - ((2 ^ a : Nat) : ZMod 5) * 3
      = y + ((2 ^ a : Nat) : ZMod 5) * 2 := by
    intro y
    linear_combination -hs5
  have e2 : ∀ y : ZMod 5, y + ((2 ^ a : Nat) : ZMod 5) * 3
      = y - ((2 ^ a : Nat) : ZMod 5) * 2 := by
    intro y
    linear_combination hs5
  simp only [e1, e2, mul_two_zmod2, add_zero, zero_add]
  ring_nf
  simp only [mul_two_zmod2, add_zero, zero_add]

/-- Theta on parities has period dividing 192. -/
theorem Mpow192 (C : ParityPlane) : Mop^[192] C = C := by
  have h : Mop^[192] C = (Mop^[2 ^ 6])^[3] C := by
    rw [← Function.iterate_mul, show 2 ^ 6 * 3 = 192 by norm_num]
  rw [h]
  apply Bcube_fixed_of_periodic
  intro x t z
  have h64 : ((2 ^ 6 : Nat) : ZMod 64) = 0 := by decide
  rw [h64, mul_zero, add_zero]

/-- Euclid: a point fixed by `F^[u]` and `F^[v]`, where `F^[N] = id`,
is fixed by `F^[gcd u v]`. -/
theorem iterate_fixed_gcd {F : ParityPlane → ParityPlane} {N : Nat} (hN : 0 < N)
    (hF : ∀ D, F^[N] D = D) (C : ParityPlane) :
    ∀ u v, F^[u] C = C → F^[v] C = C → F^[Nat.gcd u v] C = C := by
  have hinj : Function.Injective F := by
    apply Function.LeftInverse.injective (g := F^[N - 1])
    intro D
    have hN' : N - 1 + 1 = N := by omega
    have : F^[N - 1] (F D) = F^[N] D := by
      have h1 : F^[N - 1] (F D) = F^[N - 1 + 1] D :=
        (Function.iterate_succ_apply F (N - 1) D).symm
      rw [h1, hN']
    rw [this]
    exact hF D
  have hsub : ∀ u v, v ≤ u → F^[u] C = C → F^[v] C = C →
      F^[u - v] C = C := by
    intro u v hle hu hv
    apply hinj.iterate v
    have h1 : F^[v] (F^[u - v] C) = F^[u] C := by
      rw [← Function.iterate_add_apply, show v + (u - v) = u by omega]
    rw [h1, hu, hv]
  have hsubmul : ∀ n u v, n * v ≤ u → F^[u] C = C → F^[v] C = C →
      F^[u - n * v] C = C := by
    intro n
    induction n with
    | zero =>
      intro u v _ hu _
      simpa using hu
    | succ n ih =>
      intro u v hle hu hv
      have hle' : n * v + v ≤ u := by
        have h := hle
        rwa [Nat.succ_mul] at h
      have h1 : F^[u - n * v] C = C :=
        ih u v (by omega) hu hv
      have h2 : u - (n + 1) * v = (u - n * v) - v := by
        rw [Nat.succ_mul]
        omega
      rw [h2]
      exact hsub _ _ (by omega) h1 hv
  intro u v
  induction v using Nat.strong_induction_on generalizing u with
  | _ v ih =>
    intro hu hv
    rcases Nat.eq_zero_or_pos v with rfl | hvpos
    · simpa using hu
    · have hmod : F^[u % v] C = C := by
        have h1 : u % v = u - (u / v) * v := by
          have h := Nat.div_add_mod u v
          have h2 : (u / v) * v ≤ u := Nat.div_mul_le_self u v
          have h3 : v * (u / v) = (u / v) * v := mul_comm _ _
          omega
        rw [h1]
        exact hsubmul _ _ _ (Nat.div_mul_le_self u v) hu hv
      have hgcd : Nat.gcd u v = Nat.gcd v (u % v) := by
        rw [Nat.gcd_comm u v, Nat.gcd_rec v u, Nat.gcd_comm]
      rw [hgcd]
      exact ih (u % v) (Nat.mod_lt u hvpos) v hv hmod

/-- Periodicity from one backward step of size `2^a`. -/
theorem periodic_of_shift (a : Nat) (C : ParityPlane)
    (h : ∀ x z, C x (z - ((2 ^ a : Nat) : ZMod 64)) = C x z) :
    ∀ x t z, C x (z + t * ((2 ^ a : Nat) : ZMod 64)) = C x z := by
  have hplus : ∀ x z, C x (z + ((2 ^ a : Nat) : ZMod 64)) = C x z := by
    intro x z
    have h1 := h x (z + ((2 ^ a : Nat) : ZMod 64))
    rw [add_sub_cancel_right] at h1
    exact h1.symm
  have hnat : ∀ (n : Nat) x z,
      C x (z + (n : ZMod 64) * ((2 ^ a : Nat) : ZMod 64)) = C x z := by
    intro n
    induction n with
    | zero =>
      intro x z
      simp
    | succ n ih =>
      intro x z
      have h1 : z + ((n + 1 : Nat) : ZMod 64) * ((2 ^ a : Nat) : ZMod 64)
          = (z + (n : ZMod 64) * ((2 ^ a : Nat) : ZMod 64))
            + ((2 ^ a : Nat) : ZMod 64) := by
        push_cast
        ring
      rw [h1, hplus, ih]
  intro x t z
  obtain ⟨n, hn⟩ : ∃ n : Nat, t = (n : ZMod 64) := ⟨t.val, by simp⟩
  rw [hn]
  exact hnat n x z

/-- If the dyadic correction vanishes, `C` is `2^a`-periodic in `z`
and independent of `x`. -/
theorem E_fixed (a : Nat) (C : ParityPlane) (h : Eop^[2 ^ a] C = 0) :
    (∀ x t z, C x (z + t * ((2 ^ a : Nat) : ZMod 64)) = C x z)
      ∧ ∀ x x' z, C x z = C x' z := by
  have hT : ∀ x z, C x z
      = C (x + 2 * ((2 ^ a : Nat) : ZMod 5)) (z - ((2 ^ a : Nat) : ZMod 64)) := by
    intro x z
    have h1 : Eop^[2 ^ a] C (x + ((2 ^ a : Nat) : ZMod 5)) z = 0 := by
      rw [h]
      rfl
    rw [Epow] at h1
    have h2 : x + ((2 ^ a : Nat) : ZMod 5) - ((2 ^ a : Nat) : ZMod 5) = x := by
      ring
    have h3 : x + ((2 ^ a : Nat) : ZMod 5) + ((2 ^ a : Nat) : ZMod 5)
        = x + 2 * ((2 ^ a : Nat) : ZMod 5) := by ring
    rw [h2, h3] at h1
    exact eq_of_add_eq_zero h1
  have hTiter : ∀ (n : Nat) x z, C x z
      = C (x + (n : ZMod 5) * (2 * ((2 ^ a : Nat) : ZMod 5)))
          (z - (n : ZMod 64) * ((2 ^ a : Nat) : ZMod 64)) := by
    intro n
    induction n with
    | zero =>
      intro x z
      simp
    | succ n ih =>
      intro x z
      rw [ih, hT]
      have e1 : x + (n : ZMod 5) * (2 * ((2 ^ a : Nat) : ZMod 5))
            + 2 * ((2 ^ a : Nat) : ZMod 5)
          = x + ((n + 1 : Nat) : ZMod 5) * (2 * ((2 ^ a : Nat) : ZMod 5)) := by
        push_cast
        ring
      have e2 : z - (n : ZMod 64) * ((2 ^ a : Nat) : ZMod 64)
            - ((2 ^ a : Nat) : ZMod 64)
          = z - ((n + 1 : Nat) : ZMod 64) * ((2 ^ a : Nat) : ZMod 64) := by
        push_cast
        ring
      rw [e1, e2]
  have hshift : ∀ x z, C x (z - ((2 ^ a : Nat) : ZMod 64)) = C x z := by
    intro x z
    have h65 := hTiter 65 x z
    have hx : x + ((65 : Nat) : ZMod 5) * (2 * ((2 ^ a : Nat) : ZMod 5)) = x := by
      have : ((65 : Nat) : ZMod 5) = 0 := by decide
      rw [this]
      simp
    have hz : z - ((65 : Nat) : ZMod 64) * ((2 ^ a : Nat) : ZMod 64)
        = z - ((2 ^ a : Nat) : ZMod 64) := by
      have h64 : ((64 : Nat) : ZMod 64) = 0 := by decide
      have : ((65 : Nat) : ZMod 64) * ((2 ^ a : Nat) : ZMod 64)
          = ((2 ^ a : Nat) : ZMod 64) := by
        have h65' : ((65 : Nat) : ZMod 64)
            = ((64 : Nat) : ZMod 64) + 1 := by push_cast; ring
        rw [h65', h64]
        simp
      rw [this]
    rw [hx, hz] at h65
    exact h65.symm
  have hper := periodic_of_shift a C hshift
  refine ⟨hper, ?_⟩
  have hxstep : ∀ x z, C x z = C (x + 2 * ((2 ^ a : Nat) : ZMod 5)) z := by
    intro x z
    rw [hT x z]
    exact hshift _ z
  have hxiter : ∀ (n : Nat) x z, C x z
      = C (x + (n : ZMod 5) * (2 * ((2 ^ a : Nat) : ZMod 5))) z := by
    intro n
    induction n with
    | zero =>
      intro x z
      simp
    | succ n ih =>
      intro x z
      rw [ih, hxstep]
      have e1 : x + (n : ZMod 5) * (2 * ((2 ^ a : Nat) : ZMod 5))
            + 2 * ((2 ^ a : Nat) : ZMod 5)
          = x + ((n + 1 : Nat) : ZMod 5) * (2 * ((2 ^ a : Nat) : ZMod 5)) := by
        push_cast
        ring
      rw [e1]
  intro x x' z
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hs : (2 * ((2 ^ a : Nat) : ZMod 5)) ≠ 0 := by
    have h1 : ((2 ^ a : Nat) : ZMod 5) = (2 : ZMod 5) ^ a := by push_cast; ring
    rw [h1]
    have h2ne : (2 : ZMod 5) ≠ 0 := two_ne_zero_zmod5
    exact mul_ne_zero h2ne (pow_ne_zero a h2ne)
  set y := (x' - x) / (2 * ((2 ^ a : Nat) : ZMod 5)) with hy
  obtain ⟨n, hn⟩ : ∃ n : Nat, y = (n : ZMod 5) := ⟨y.val, by simp⟩
  have h2 := hxiter n x z
  rw [← hn] at h2
  have h3 : x + y * (2 * ((2 ^ a : Nat) : ZMod 5)) = x' := by
    rw [hy, div_mul_cancel₀ _ hs]
    ring
  rw [h3] at h2
  exact h2

/-- `Pop a` iterated `2^b` times is the defect at scale `2^(a+b)`. -/
theorem Pop_pow_two (a b : Nat) (C : ParityPlane) (x : ZMod 5) (z : ZMod 64) :
    (Pop a)^[2 ^ b] C x z
      = C x z + C x (z - ((2 ^ (a + b) : Nat) : ZMod 64)) := by
  induction b generalizing C x z with
  | zero =>
    simp only [pow_zero, Function.iterate_one, Pop, add_zero]
  | succ b ih =>
    have h2 : (2 : Nat) ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    rw [h2, Function.iterate_add_apply, ih, ih, ih]
    have h64 : ((2 ^ (a + (b + 1)) : Nat) : ZMod 64)
        = ((2 ^ (a + b) : Nat) : ZMod 64) + ((2 ^ (a + b) : Nat) : ZMod 64) := by
      have : a + (b + 1) = (a + b) + 1 := by ring
      rw [this]
      push_cast
      ring
    rw [h64]
    ring_nf
    simp [show (2 : ZMod 2) = 0 by decide]

theorem Pop64 (a : Nat) (C : ParityPlane) : (Pop a)^[64] C = 0 := by
  funext x z
  simp only [Pi.zero_apply]
  nth_rewrite 1 [show (64 : Nat) = 2 ^ 6 from rfl]
  rw [Pop_pow_two]
  have h0 : ((2 ^ (a + 6) : Nat) : ZMod 64) = 0 := by
    have h1 : (2 : Nat) ^ (a + 6) = 64 * 2 ^ a := by ring
    rw [h1, Nat.cast_mul, ZMod.natCast_self 64,
      zero_mul]
  rw [h0, sub_zero]
  exact add_self _

/-- Factorization of the cubed dyadic block through the periodicity
defect: `Pop a (Q0op a C)` is the sum of the three corrections. -/
theorem Pop_Q0 (a : Nat) (C : ParityPlane) :
    Pop a (Q0op a C)
      = Eop^[2 ^ a] C + Eop^[2 ^ (a + 1)] C + Eop^[3 * 2 ^ a] C := by
  funext x z
  simp only [Pop, Q0op, Pi.add_apply]
  rw [Epow, Epow, Epow_three]
  have h5 : ((2 ^ (a + 1) : Nat) : ZMod 5) = 2 * ((2 ^ a : Nat) : ZMod 5) := by
    push_cast
    ring
  have h64 : ((2 ^ (a + 1) : Nat) : ZMod 64) = 2 * ((2 ^ a : Nat) : ZMod 64) := by
    push_cast
    ring
  rw [h5, h64]
  ring_nf
  have hs5 : ((2 ^ a : Nat) : ZMod 5) * 5 = 0 := by
    rw [mul_comm, show (5 : ZMod 5) = 0 by decide, zero_mul]
  have e5 : ∀ y : ZMod 5, y + ((2 ^ a : Nat) : ZMod 5) * 5 = y := by
    intro y
    linear_combination hs5
  have e6 : ∀ y : ZMod 5, y + ((2 ^ a : Nat) : ZMod 5) * 6
      = y + ((2 ^ a : Nat) : ZMod 5) := by
    intro y
    linear_combination hs5
  have e7 : ∀ y : ZMod 5, y + ((2 ^ a : Nat) : ZMod 5) * 7
      = y + ((2 ^ a : Nat) : ZMod 5) * 2 := by
    intro y
    linear_combination hs5
  have e8 : ∀ y : ZMod 5, y + ((2 ^ a : Nat) : ZMod 5) * 8
      = y + ((2 ^ a : Nat) : ZMod 5) * 3 := by
    intro y
    linear_combination hs5
  have em1 : ∀ y : ZMod 5, y - ((2 ^ a : Nat) : ZMod 5)
      = y + ((2 ^ a : Nat) : ZMod 5) * 4 := by
    intro y
    linear_combination -hs5
  have em2 : ∀ y : ZMod 5, y - ((2 ^ a : Nat) : ZMod 5) * 2
      = y + ((2 ^ a : Nat) : ZMod 5) * 3 := by
    intro y
    linear_combination -hs5
  have em3 : ∀ y : ZMod 5, y - ((2 ^ a : Nat) : ZMod 5) * 3
      = y + ((2 ^ a : Nat) : ZMod 5) * 2 := by
    intro y
    linear_combination -hs5
  simp only [e5, e6, e7, e8, em1, em2, em3,
    mul_two_zmod2, add_zero, zero_add]
  ring_nf

theorem Q1inv_Q0 (a : Nat) (C : ParityPlane) :
    Q1invop a (Q0op a C) = C + Pop a (Rop a C) := by
  funext x z
  simp only [Q1invop, Q0op, Pop, Rop, Pi.add_apply]
  ring_nf
  have hs5 : ((2 ^ a : Nat) : ZMod 5) * 5 = 0 := by
    rw [mul_comm, show (5 : ZMod 5) = 0 by decide, zero_mul]
  have e5 : ∀ y : ZMod 5, y + ((2 ^ a : Nat) : ZMod 5) * 5 = y := by
    intro y
    linear_combination hs5
  have e6 : ∀ y : ZMod 5, y + ((2 ^ a : Nat) : ZMod 5) * 6
      = y + ((2 ^ a : Nat) : ZMod 5) := by
    intro y
    linear_combination hs5
  have e7 : ∀ y : ZMod 5, y + ((2 ^ a : Nat) : ZMod 5) * 7
      = y + ((2 ^ a : Nat) : ZMod 5) * 2 := by
    intro y
    linear_combination hs5
  have e8 : ∀ y : ZMod 5, y + ((2 ^ a : Nat) : ZMod 5) * 8
      = y + ((2 ^ a : Nat) : ZMod 5) * 3 := by
    intro y
    linear_combination hs5
  have em1 : ∀ y : ZMod 5, y - ((2 ^ a : Nat) : ZMod 5)
      = y + ((2 ^ a : Nat) : ZMod 5) * 4 := by
    intro y
    linear_combination -hs5
  have em2 : ∀ y : ZMod 5, y - ((2 ^ a : Nat) : ZMod 5) * 2
      = y + ((2 ^ a : Nat) : ZMod 5) * 3 := by
    intro y
    linear_combination -hs5
  have em3 : ∀ y : ZMod 5, y - ((2 ^ a : Nat) : ZMod 5) * 3
      = y + ((2 ^ a : Nat) : ZMod 5) * 2 := by
    intro y
    linear_combination -hs5
  simp only [e5, e6, e7, e8, em1, em2, em3,
    mul_two_zmod2, add_zero, zero_add]
  ring_nf
  simp only [mul_two_zmod2, add_zero, zero_add]

theorem commute_Q1inv_Pop (a : Nat) (C : ParityPlane) :
    Q1invop a (Pop a C) = Pop a (Q1invop a C) := by
  funext x z
  simp only [Q1invop, Pop]
  ring_nf

theorem commute_Rop_Mop (a : Nat) (C : ParityPlane) :
    Rop a (Mop C) = Mop (Rop a C) := by
  funext x z
  simp only [Rop, Mop]
  ring_nf

theorem commute_iterate {R F : ParityPlane → ParityPlane} (h : ∀ D, R (F D) = F (R D))
    (n : Nat) (C : ParityPlane) : R (F^[n] C) = F^[n] (R C) := by
  induction n generalizing C with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h]

/-- If the cubed dyadic block fixes `C`, then `C` is `2^a`-periodic
in `z`: the defect satisfies `Pop C = Pop^[2] (Rop C)`, iterating
gives `Pop C = Pop^[64] (...) = 0`. -/
theorem periodic_of_Bcube (a : Nat) (C : ParityPlane)
    (hC : (Mop^[2 ^ a])^[3] C = C) :
    ∀ x t z, C x (z + t * ((2 ^ a : Nat) : ZMod 64)) = C x z := by
  have key : ∀ F : ParityPlane, (Mop^[2 ^ a])^[3] F = F →
      Pop a F = (Pop a)^[2] (Rop a F) := by
    intro F hF
    have hsum : Eop^[2 ^ a] F + Eop^[2 ^ (a + 1)] F + Eop^[3 * 2 ^ a] F = 0 := by
      funext x z
      have h1 := congrFun (congrFun hF x) z
      rw [Bcube] at h1
      simp only [Pi.add_apply, Pi.zero_apply] at h1 ⊢
      linear_combination h1
    have hPQ : Pop a (Q0op a F) = 0 := by
      rw [Pop_Q0, hsum]
    have h1 : Q1invop a (Pop a (Q0op a F)) = 0 := by
      rw [hPQ]
      funext x z
      simp [Q1invop]
    rw [commute_Q1inv_Pop, Q1inv_Q0, Pop_add] at h1
    have h2 : Pop a F + Pop a (Pop a (Rop a F)) = 0 := h1
    have h3 : Pop a (Pop a (Rop a F)) = (Pop a)^[2] (Rop a F) := by
      rw [Function.iterate_succ_apply, Function.iterate_one]
    rw [h3] at h2
    exact eq_of_add_eq_zero_par h2
  have hRfixed : ∀ n : Nat, (Mop^[2 ^ a])^[3] ((Rop a)^[n] C) = (Rop a)^[n] C := by
    intro n
    have hcomm : ∀ D, (Rop a)^[n] ((Mop^[2 ^ a])^[3] D)
        = (Mop^[2 ^ a])^[3] ((Rop a)^[n] D) := by
      intro D
      have h1 : ∀ E, Rop a (Mop^[2 ^ a] E) = Mop^[2 ^ a] (Rop a E) :=
        fun E => commute_iterate (commute_Rop_Mop a) (2 ^ a) E
      have h2 : ∀ E, (Rop a)^[n] (Mop^[2 ^ a] E)
          = Mop^[2 ^ a] ((Rop a)^[n] E) :=
        fun E => (commute_iterate (fun D => (h1 D).symm) n E).symm
      exact commute_iterate h2 3 D
    rw [← hcomm, hC]
  have hiter : ∀ n : Nat, Pop a C = (Pop a)^[n + 1] ((Rop a)^[n] C) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id, zero_add, Function.iterate_one]
    | succ n ih =>
      have h1 := key ((Rop a)^[n] C) (hRfixed n)
      have h2 : (Pop a)^[n + 1] ((Rop a)^[n] C)
          = (Pop a)^[n] (Pop a ((Rop a)^[n] C)) := by
        rw [Function.iterate_add_apply]
        rfl
      have h3 : (Pop a)^[n] ((Pop a)^[2] (Rop a ((Rop a)^[n] C)))
          = (Pop a)^[n + 1 + 1] ((Rop a)^[n + 1] C) := by
        conv_rhs => rw [show (Rop a)^[n + 1] C = Rop a ((Rop a)^[n] C) from
          Function.iterate_succ_apply' _ _ _]
        rw [← Function.iterate_add_apply]
      rw [ih, h2, h1, h3]
  have hPop : Pop a C = 0 := by
    have h := hiter 63
    have h64 : (63 + 1 : Nat) = 64 := by norm_num
    rw [h64, Pop64] at h
    exact h
  apply periodic_of_shift
  intro x z
  have h1 : Pop a C x z = 0 := by
    rw [hPop]
    rfl
  simp only [Pop] at h1
  exact (eq_of_add_eq_zero h1).symm

theorem iterate_fixed_of_fixed {F : ParityPlane → ParityPlane} {C : ParityPlane} (h : F C = C) :
    ∀ n, F^[n] C = C := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h]

/-- Exact fixed-parity frontier for every power of Keccak theta:
for `k ≥ 1`, with `a = min (v₂ k) 6`, the parity plane `C` is fixed
by `M^[k]` iff `C` is `2^a`-periodic in `z`, and additionally
independent of `x` when `3 ∤ k`. Hence the fixed space has dimension
`2^a` if `3 ∤ k` and `5 * 2^a` if `3 ∣ k`. Anchored to the pinned
EthLib Keccak theta by its first-lane equation. -/
theorem result :
    let Par := ZMod 5 → ZMod 64 → ZMod 2
    let M := fun (C : ParityPlane) (x : ZMod 5) (z : ZMod 64) =>
      C x z + C (x - 1) z + C (x + 1) (z - 1)
    (∀ k : Nat, 0 < k → ∀ C : Par,
      (M^[k] C = C
        ↔ (∀ x t z, C x (z + t * ((2 ^ (min (k.factorization 2) 6) : Nat) :
              ZMod 64)) = C x z)
          ∧ (¬ 3 ∣ k → ∀ x x' z, C x z = C x' z)))
    ∧ (∀ A : EthLib.Cryptography.Hash.Keccak.State,
        (EthLib.Cryptography.Hash.Keccak.theta A).a0
          = A.a0 ^^^ ((A.a4 ^^^ A.a9 ^^^ A.a14 ^^^ A.a19 ^^^ A.a24)
              ^^^ EthLib.Cryptography.Hash.Keccak.rotl
                (A.a1 ^^^ A.a6 ^^^ A.a11 ^^^ A.a16 ^^^ A.a21) 1)) := by
  refine ⟨?_, fun A => rfl⟩
  intro k hk C
  show (Mop^[k] C = C
    ↔ (∀ x t z, C x (z + t * ((2 ^ (min (k.factorization 2) 6) : Nat) :
          ZMod 64)) = C x z)
      ∧ (¬ 3 ∣ k → ∀ x x' z, C x z = C x' z))
  set a := min (k.factorization 2) 6 with ha
  set m := k / 2 ^ a with hm
  have ha6 : a ≤ 6 := Nat.min_le_right _ _
  have h2a_dvd : 2 ^ a ∣ k :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
      (Nat.min_le_left _ _)
  have hkm : k = 2 ^ a * m := (Nat.mul_div_cancel' h2a_dvd).symm
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hkm
      omega
    · exact h0
  have hmodd : a < 6 → ¬ 2 ∣ m := by
    intro ha6' h2m
    have hfact : a = k.factorization 2 := by
      rw [ha]
      exact Nat.min_eq_left (by omega)
    have hle : a + 1 ≤ k.factorization 2 := by
      rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)]
      obtain ⟨t, ht⟩ := h2m
      use t
      rw [hkm, ht]
      ring
    omega
  have h3 : 3 ∣ k ↔ 3 ∣ m := by
    rw [hkm]
    exact (Nat.Coprime.pow_right a (by decide : Nat.Coprime 3 2)).dvd_mul_left
  have hBk : Mop^[k] C = (Mop^[2 ^ a])^[m] C := by
    conv_lhs => rw [hkm]
    rw [Function.iterate_mul]
  have hBN : ∀ D : ParityPlane, (Mop^[2 ^ a])^[3 * 2 ^ (6 - a)] D = D := by
    intro D
    have h1 : (Mop^[2 ^ a])^[3 * 2 ^ (6 - a)] D = Mop^[192] D := by
      have h2 : 2 ^ a * 2 ^ (6 - a) = 64 := by
        rw [← pow_add, show a + (6 - a) = 6 by omega]
        norm_num
      have hexp : 2 ^ a * (3 * 2 ^ (6 - a)) = 192 := by
        calc 2 ^ a * (3 * 2 ^ (6 - a)) = 3 * (2 ^ a * 2 ^ (6 - a)) := by ring
          _ = 192 := by rw [h2]
      rw [← Function.iterate_mul, hexp]
    rw [h1, Mpow192]
  constructor
  · intro hfixed
    have hBm : (Mop^[2 ^ a])^[m] C = C := by
      rw [← hBk]
      exact hfixed
    have hgcd := iterate_fixed_gcd (F := Mop^[2 ^ a])
      (N := 3 * 2 ^ (6 - a)) (by positivity) hBN C m (3 * 2 ^ (6 - a))
      hBm (hBN C)
    have hgcd_dvd_three : Nat.gcd m (3 * 2 ^ (6 - a)) ∣ 3 := by
      rcases Nat.lt_or_ge a 6 with ha6' | ha6'
      · have hcop : Nat.Coprime (Nat.gcd m (3 * 2 ^ (6 - a))) (2 ^ (6 - a)) := by
          apply Nat.Coprime.pow_right
          rw [Nat.coprime_comm]
          exact (Nat.prime_two.coprime_iff_not_dvd).mpr
            (fun h2g => hmodd ha6' (dvd_trans h2g (Nat.gcd_dvd_left _ _)))
        exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_right m (3 * 2 ^ (6 - a)))
      · have haeq : a = 6 := by omega
        rw [haeq]
        simpa using Nat.gcd_dvd_right m 3
    by_cases h3k : 3 ∣ k
    · have hgcd3 : Nat.gcd m (3 * 2 ^ (6 - a)) = 3 := by
        apply Nat.dvd_antisymm hgcd_dvd_three
        exact Nat.dvd_gcd (h3.mp h3k) (by norm_num)
      rw [hgcd3] at hgcd
      exact ⟨periodic_of_Bcube a C hgcd, fun h => absurd h3k h⟩
    · have hgcd1 : Nat.gcd m (3 * 2 ^ (6 - a)) = 1 := by
        have h1 : Nat.gcd m (3 * 2 ^ (6 - a)) = 1
            ∨ Nat.gcd m (3 * 2 ^ (6 - a)) = 3 :=
          (Nat.dvd_prime (by norm_num)).mp hgcd_dvd_three
        rcases h1 with h1 | h1
        · exact h1
        · exfalso
          apply h3k
          rw [h3]
          have : 3 ∣ m := by
            rw [← h1]
            exact Nat.gcd_dvd_left _ _
          exact this
      rw [hgcd1, Function.iterate_one] at hgcd
      have hE : Eop^[2 ^ a] C = 0 := by
        have h1 := hgcd
        rw [Mpow_eq] at h1
        funext x z
        have h2 := congrFun (congrFun h1 x) z
        simp only [Pi.add_apply, Pi.zero_apply] at h2 ⊢
        linear_combination h2
      obtain ⟨hper, hxindep⟩ := E_fixed a C hE
      exact ⟨hper, fun _ => hxindep⟩
  · rintro ⟨hper, hxindep⟩
    rw [hBk]
    by_cases h3k : 3 ∣ k
    · obtain ⟨m', hm'⟩ := h3.mp h3k
      have h1 : (Mop^[2 ^ a])^[m] C = ((Mop^[2 ^ a])^[3])^[m'] C := by
        rw [hm', Function.iterate_mul]
      rw [h1]
      exact iterate_fixed_of_fixed (Bcube_fixed_of_periodic a C hper) m'
    · have hx := hxindep h3k
      have hE : Eop^[2 ^ a] C = 0 := by
        funext x z
        rw [Epow]
        have hp : C (x + ((2 ^ a : Nat) : ZMod 5))
            (z - ((2 ^ a : Nat) : ZMod 64))
            = C (x + ((2 ^ a : Nat) : ZMod 5)) z := by
          have h1 := hper (x + ((2 ^ a : Nat) : ZMod 5)) (-1) z
          have e1 : z + (-1) * ((2 ^ a : Nat) : ZMod 64)
              = z - ((2 ^ a : Nat) : ZMod 64) := by ring
          rwa [e1] at h1
        rw [hp, hx (x - ((2 ^ a : Nat) : ZMod 5)) x z,
          hx (x + ((2 ^ a : Nat) : ZMod 5)) x z]
        simp only [Pi.zero_apply]
        exact add_self _
      have hB : Mop^[2 ^ a] C = C := by
        rw [Mpow_eq, hE, add_zero]
      exact iterate_fixed_of_fixed hB m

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
