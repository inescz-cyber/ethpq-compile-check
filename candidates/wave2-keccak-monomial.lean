import EthLib.Cryptography.Hash.Keccak
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open EthLib.Cryptography.Hash.Keccak Finset

namespace Contribution

theorem add_self_two (a : ZMod 2) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := rfl
  calc a + a = 2 * a := by ring
    _ = 0 := by rw [h]; simp

/-- Inputs to `R` independent Keccak chi rows, over GF(2). -/
abbrev Inp (R : Nat) : Type := Fin R → Fin 5 → ZMod 2

/-- One chi output bit: `x i + (1 + x (i+1)) * x (i+2)`. -/
def chiBit {R : Nat} (x : Inp R) (r : Fin R) (i : Fin 5) : ZMod 2 :=
  x r i + (1 + x r (i + 1)) * x r (i + 2)

/-- Adjacent-output difference `chi(x) i + chi(x) (i+1)` (GF(2) xor). -/
def diff {R : Nat} (x : Inp R) (r : Fin R) (i : Fin 5) : ZMod 2 :=
  chiBit x r i + chiBit x r (i + 1)

/-- Parity of one chi output row. -/
def parity {R : Nat} (x : Inp R) (r : Fin R) : ZMod 2 :=
  ∑ i, chiBit x r i

/-- The quadratic monomial in one chi output bit. -/
def mono {R : Nat} (x : Inp R) (r : Fin R) (i : Fin 5) : ZMod 2 :=
  x r (i + 1) * x r (i + 2)

/-- `f` is an affine combination of the inputs and the gates `g`:
free XOR/affine readout in the XOR-AND circuit model. -/
def InSpan {R m : Nat} (g : Fin m → Inp R → ZMod 2)
    (f : Inp R → ZMod 2) : Prop :=
  ∃ c0 : ZMod 2, ∃ cx : Fin R → Fin 5 → ZMod 2, ∃ cg : Fin m → ZMod 2,
    ∀ x, f x = c0 + (∑ r, ∑ i, cx r i * x r i) + ∑ j, cg j * g j x

/-- `f` is an affine combination of the inputs and gates before `j`. -/
def AffineBefore {R m : Nat} (g : Fin m → Inp R → ZMod 2) (j : Fin m)
    (f : Inp R → ZMod 2) : Prop :=
  ∃ c0 : ZMod 2, ∃ cx : Fin R → Fin 5 → ZMod 2, ∃ cg : Fin m → ZMod 2,
    (∀ t, j ≤ t → cg t = 0) ∧
    ∀ x, f x = c0 + (∑ r, ∑ i, cx r i * x r i) + ∑ t, cg t * g t x

/-- Every gate is the AND (product over GF(2)) of two affine
combinations of the inputs and earlier gates. Arbitrary depth,
sharing and fan-out; XOR/affine operations are free. -/
def GateValid {R m : Nat} (g : Fin m → Inp R → ZMod 2) : Prop :=
  ∀ j, ∃ A B : Inp R → ZMod 2,
    AffineBefore g j A ∧ AffineBefore g j B ∧ ∀ x, g j x = A x * B x

/-- The circuit jointly reads out every adjacent-output difference
and every row parity of the chi layer, by affine readout. -/
def Computes {R m : Nat} (g : Fin m → Inp R → ZMod 2) : Prop :=
  (∀ r i, InSpan g (fun x => diff x r i)) ∧
  ∀ r, InSpan g (fun x => parity x r)

theorem InSpan.congr {R m : Nat} {g : Fin m → Inp R → ZMod 2}
    {f h : Inp R → ZMod 2} (hf : InSpan g f) (hfh : ∀ x, f x = h x) :
    InSpan g h := by
  obtain ⟨c0, cx, cg, hf⟩ := hf
  exact ⟨c0, cx, cg, fun x => by rw [← hfh x]; exact hf x⟩

theorem inSpan_const {R m : Nat} (g : Fin m → Inp R → ZMod 2) (c : ZMod 2) :
    InSpan g (fun _ => c) := by
  refine ⟨c, 0, 0, fun x => ?_⟩
  simp

theorem inSpan_input {R m : Nat} (g : Fin m → Inp R → ZMod 2)
    (r : Fin R) (i : Fin 5) :
    InSpan g (fun x => x r i) := by
  refine ⟨0, fun s t => if s = r ∧ t = i then 1 else 0, 0, fun x => ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro t _ ht
      rw [if_neg (show ¬(r = r ∧ t = i) from fun h => ht h.2)]
      simp
    · simp
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg (show ¬(s = r ∧ t = i) from fun h => hs h.1)]
    simp
  · simp

theorem inSpan_gate {R m : Nat} (g : Fin m → Inp R → ZMod 2) (j : Fin m) :
    InSpan g (g j) := by
  refine ⟨0, 0, fun t => if t = j then 1 else 0, fun x => ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

theorem InSpan.add {R m : Nat} {g : Fin m → Inp R → ZMod 2}
    {f h : Inp R → ZMod 2} (hf : InSpan g f) (hh : InSpan g h) :
    InSpan g (fun x => f x + h x) := by
  obtain ⟨c0, cx, cg, hf⟩ := hf
  obtain ⟨d0, dx, dg, hh⟩ := hh
  refine ⟨c0 + d0, fun r i => cx r i + dx r i, fun j => cg j + dg j,
    fun x => ?_⟩
  show f x + h x = _
  rw [hf x, hh x]
  simp only [add_mul, Finset.sum_add_distrib]
  abel

/-- Parity plus two adjacent differences recover the chi bit itself:
the readout determines each row, unlike differences alone. -/
theorem chiBit_eq_parity_add_diffs {R : Nat} (x : Inp R) (r : Fin R)
    (i : Fin 5) :
    chiBit x r i = parity x r + diff x r (i + 1) + diff x r (i + 3) := by
  fin_cases i <;> simp [parity, diff, Fin.sum_univ_five] <;> ring_nf <;>
    simp [mul_two, add_self_two]

theorem mono_eq {R : Nat} (x : Inp R) (r : Fin R) (i : Fin 5) :
    mono x r i = chiBit x r i + x r i + x r (i + 2) := by
  simp only [mono, chiBit]
  ring_nf
  simp [mul_two, add_self_two]

/-- Every quadratic chi monomial is in the affine span of the
inputs and gates of any circuit computing differences plus parity. -/
theorem inSpan_mono {R m : Nat} {g : Fin m → Inp R → ZMod 2}
    (hg : Computes g) (r : Fin R) (i : Fin 5) :
    InSpan g (fun x => mono x r i) := by
  have hchi : InSpan g (fun x => chiBit x r i) := by
    apply InSpan.congr
      (((hg.2 r).add (hg.1 r (i + 1))).add (hg.1 r (i + 3)))
    intro x
    exact (chiBit_eq_parity_add_diffs x r i).symm
  apply InSpan.congr ((hchi.add (inSpan_input g r i)).add
    (inSpan_input g r (i + 2)))
  intro x
  exact (mono_eq x r i).symm

/-- Flip one input coordinate. -/
def bump {R : Nat} (x : Inp R) (r : Fin R) (i : Fin 5) : Inp R :=
  Function.update x r (Function.update (x r) i (x r i + 1))

theorem bump_apply {R : Nat} (x : Inp R) (r s : Fin R) (i t : Fin 5) :
    bump x r i s t = if s = r ∧ t = i then x r i + 1 else x s t := by
  by_cases hs : s = r
  · subst hs
    by_cases ht : t = i
    · subst ht
      simp [bump]
    · simp [bump, Function.update_apply, ht]
  · simp [bump, Function.update_apply, hs]

/-- Second finite difference in directions `(r, i+1)` and `(r, i+2)`,
evaluated at zero. This is the extraction functional for `mono r i`. -/
def Q {R : Nat} (f : Inp R → ZMod 2) (r : Fin R) (i : Fin 5) : ZMod 2 :=
  f (bump (bump 0 r (i + 1)) r (i + 2)) + f (bump 0 r (i + 1)) +
    f (bump 0 r (i + 2)) + f 0

theorem Q_add {R : Nat} (f h : Inp R → ZMod 2) (r : Fin R) (i : Fin 5) :
    Q (fun x => f x + h x) r i = Q f r i + Q h r i := by
  simp only [Q]
  abel

theorem Q_const {R : Nat} (c : ZMod 2) (r : Fin R) (i : Fin 5) :
    Q (fun _ => c) r i = 0 := by
  simp only [Q, add_assoc, add_self_two, add_zero, zero_add]

theorem Q_smul {R : Nat} (c : ZMod 2) (f : Inp R → ZMod 2)
    (r : Fin R) (i : Fin 5) :
    Q (fun x => c * f x) r i = c * Q f r i := by
  simp only [Q, mul_add]

theorem Q_sum {R : Nat} {ι : Type} [DecidableEq ι] (s : Finset ι)
    (F : ι → Inp R → ZMod 2) (r : Fin R) (i : Fin 5) :
    Q (fun x => ∑ t ∈ s, F t x) r i = ∑ t ∈ s, Q (F t) r i := by
  induction s using Finset.induction with
  | empty => simp [Q_const]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    have hfun : (fun x => ∑ t ∈ insert a s, F t x) =
        (fun x => F a x + ∑ t ∈ s, F t x) :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact Q_add _ _ r i

theorem Q_input {R : Nat} (s r : Fin R) (t i : Fin 5) :
    Q (fun x => x s t) r i = 0 := by
  by_cases hs : s = r
  · subst hs
    fin_cases i <;> fin_cases t <;>
      simp [Q, bump, Function.update_apply, add_self_two]
  · simp [Q, bump_apply, hs]

theorem Q_mono {R : Nat} (s r : Fin R) (j i : Fin 5) :
    Q (fun x => mono x s j) r i = if s = r ∧ j = i then 1 else 0 := by
  by_cases hs : s = r
  · subst hs
    fin_cases i <;> fin_cases j <;>
      simp [Q, mono, bump, Function.update_apply]
  · simp [Q, mono, bump_apply, hs]

/-- Applying the extraction functional to an affine-span
representation kills the constant and input parts. -/
theorem exists_coeff_Q {R m : Nat} {g : Fin m → Inp R → ZMod 2}
    {f : Inp R → ZMod 2} (hf : InSpan g f) :
    ∃ cg : Fin m → ZMod 2, ∀ r i, Q f r i = ∑ j, cg j * Q (g j) r i := by
  obtain ⟨c0, cx, cg, hf⟩ := hf
  refine ⟨cg, fun r i => ?_⟩
  have hfun : f = fun x => c0 + (∑ s, ∑ t, cx s t * x s t) +
      ∑ j, cg j * g j x := funext hf
  rw [hfun, Q_add, Q_add, Q_const, Q_sum]
  simp only [Q_sum, Q_smul, Q_input, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add]

/-- Lower bound: differences plus parity need at least `5R` AND
gates. The `5R` monomial extraction functionals factor the identity
through the gate coefficients, so `5R ≤ m` by rank. -/
theorem lower_bound {R m : Nat} {g : Fin m → Inp R → ZMod 2}
    (hg : Computes g) : 5 * R ≤ m := by
  have hex : ∀ u : Fin R × Fin 5, ∃ cg : Fin m → ZMod 2,
      ∀ v : Fin R × Fin 5,
        (if u = v then (1 : ZMod 2) else 0) =
          ∑ j, cg j * Q (g j) v.1 v.2 := by
    intro u
    obtain ⟨cg, hcg⟩ := exists_coeff_Q (inSpan_mono hg u.1 u.2)
    refine ⟨cg, fun v => ?_⟩
    rw [← hcg v.1 v.2, Q_mono]
    by_cases h : u = v
    · subst h
      simp
    · simp [h, show ¬(u.1 = v.1 ∧ u.2 = v.2) from
        fun hh => h (Prod.ext hh.1 hh.2)]
  choose cg hcg using hex
  have hli : LinearIndependent (ZMod 2) (fun u : Fin R × Fin 5 => cg u) := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ v
    have hcoord : ∀ j, ∑ u, μ u * cg u j = 0 := by
      intro j
      have hj := congrFun hμ j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    calc μ v = ∑ u, μ u * (if u = v then (1 : ZMod 2) else 0) := by simp
      _ = ∑ u, μ u * (∑ j, cg u j * Q (g j) v.1 v.2) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [hcg u v]
      _ = ∑ j, (∑ u, μ u * cg u j) * Q (g j) v.1 v.2 := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          ring
      _ = 0 := by simp [hcoord]
  have hcard : Fintype.card (Fin R × Fin 5) ≤ m := by
    have h := hli.fintype_card_le_finrank
    simpa using h
  simpa [Fintype.card_prod, mul_comm] using hcard

theorem affineBefore_input {R m : Nat} (g : Fin m → Inp R → ZMod 2)
    (j : Fin m) (r : Fin R) (i : Fin 5) :
    AffineBefore g j (fun x => x r i) := by
  refine ⟨0, fun s t => if s = r ∧ t = i then 1 else 0, 0,
    fun t _ => rfl, fun x => ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro t _ ht
      rw [if_neg (show ¬(r = r ∧ t = i) from fun h => ht h.2)]
      simp
    · simp
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg (show ¬(s = r ∧ t = i) from fun h => hs h.1)]
    simp
  · simp

/-- Upper bound: the `5R` chi monomials themselves are AND gates,
and differences plus parity are affine in inputs and monomials. -/
theorem upper_bound (R : Nat) :
    ∃ g : Fin (5 * R) → Inp R → ZMod 2, GateValid g ∧ Computes g := by
  classical
  let dec : Fin (5 * R) → Fin R × Fin 5 := fun j =>
    (⟨j.val / 5, by have hj := j.isLt; omega⟩, ⟨j.val % 5, by omega⟩)
  let g : Fin (5 * R) → Inp R → ZMod 2 := fun j x =>
    mono x (dec j).1 (dec j).2
  have hchi : ∀ (r : Fin R) (i : Fin 5),
      InSpan g (fun x => chiBit x r i) := by
    intro r i
    have hgate : InSpan g (fun x => mono x r i) := by
      have hidx : dec ⟨5 * r.val + i.val, by
          have hr := r.isLt
          have hi := i.isLt
          omega⟩ = (r, i) := by
        have hr := r.isLt
        have hi := i.isLt
        apply Prod.ext <;> apply Fin.ext <;> simp only [dec] <;> omega
      have h := inSpan_gate g ⟨5 * r.val + i.val, by
        have hr := r.isLt
        have hi := i.isLt
        omega⟩
      apply InSpan.congr h
      intro x
      simp only [g, hidx]
    apply InSpan.congr
      (((inSpan_input g r i).add (inSpan_input g r (i + 2))).add hgate)
    intro x
    simp only [chiBit, mono]
    ring
  refine ⟨g, ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun x => x (dec j).1 ((dec j).2 + 1),
      fun x => x (dec j).1 ((dec j).2 + 2),
      affineBefore_input g j _ _, affineBefore_input g j _ _, fun x => rfl⟩
  · intro r i
    apply InSpan.congr ((hchi r i).add (hchi r (i + 1)))
    intro x
    rfl
  · intro r
    apply InSpan.congr
      (((((hchi r 0).add (hchi r 1)).add (hchi r 2)).add (hchi r 3)).add
        (hchi r 4))
    intro x
    simp [parity, Fin.sum_univ_five]

/-- **Exact joint frontier.** Adjacent-output differences alone cost
`4R` AND gates and do not recover row parity (merged #2028). Adding
the parity of every row raises the exact cost to `5R`: parity is
exactly the missing bit, the joint readout is equivalent to the full
chi layer, and no sharing across rows helps. For the 320-row
Keccak-f[1600] chi layer the exact joint cost is `1600` AND gates,
exactly `320` above the differences-only readout. -/
theorem result :
    (∀ A : State,
      (chi A).a0 = A.a0 ^^^ (~~~A.a1 &&& A.a2)
      ∧ (chi A).a1 = A.a1 ^^^ (~~~A.a2 &&& A.a3)
      ∧ (chi A).a2 = A.a2 ^^^ (~~~A.a3 &&& A.a4)
      ∧ (chi A).a3 = A.a3 ^^^ (~~~A.a4 &&& A.a0)
      ∧ (chi A).a4 = A.a4 ^^^ (~~~A.a0 &&& A.a1))
    ∧ (∀ R : Nat,
        (∃ g : Fin (5 * R) → Inp R → ZMod 2, GateValid g ∧ Computes g)
        ∧ ∀ (m : Nat) (g : Fin m → Inp R → ZMod 2),
            GateValid g → Computes g → 5 * R ≤ m)
    ∧ (∃ g : Fin 1600 → Inp 320 → ZMod 2, GateValid g ∧ Computes g)
    ∧ (∀ (m : Nat) (g : Fin m → Inp 320 → ZMod 2),
        GateValid g → Computes g → 1600 ≤ m) :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
   fun R => ⟨upper_bound R, fun m g _ hg => lower_bound hg⟩,
   upper_bound 320,
   fun m g _ hg => lower_bound hg⟩

end Contribution

#print axioms Contribution.result
