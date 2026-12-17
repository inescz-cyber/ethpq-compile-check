import Statement.Verifier.Transcript
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Semantics

namespace Contribution

private instance : Finite UInt64 :=
  Finite.of_equiv (Fin (2 ^ 64))
    ⟨fun i => UInt64.ofNat i.val, fun w => ⟨w.toNat, w.toNat_lt⟩,
     fun i => by ext; exact UInt64.toNat_ofNat_of_lt i.isLt,
     fun w => UInt64.ofNat_toNat⟩

private instance : Finite KeccakState :=
  Finite.of_injective (fun s : KeccakState => s.get) (by
    intro a b h
    apply Vector.ext
    intro i hi
    exact congrFun h ⟨i, hi⟩)

private theorem card_uint64 : Nat.card UInt64 = 2 ^ 64 := by
  have e : UInt64 ≃ Fin (2 ^ 64) :=
    ⟨fun w => ⟨w.toNat, w.toNat_lt⟩, fun i => UInt64.ofNat i.val,
     fun w => UInt64.ofNat_toNat, fun i => by
       ext
       exact UInt64.toNat_ofNat_of_lt i.isLt⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

private theorem get_ofFn (f : Fin 25 → UInt64) (i : Fin 25) :
    (Vector.ofFn f).get i = f i := by
  show (Vector.ofFn f)[i.val] = f i
  rw [Vector.getElem_ofFn]

private theorem lane_eq_get (s : KeccakState) (i : Fin 25) :
    Keccak.lane s i.val = s.get i := by
  simp [Keccak.lane, Vector.get]

private theorem ofLane_lane (a : K) : K.ofLane a.lane = a := by
  apply BF64.toBitVec_injective
  rfl

private theorem ofLimbs_limbs (x : E) : E.ofLimbs (x.limb 0) (x.limb 1) = x := by
  apply CompPoly.Extension.Ext.ext
  intro i
  fin_cases i <;> rfl

private theorem challengeOf_eq_iff (s : KeccakState) (c : E) :
    challengeOf s = c ↔
      s.get 0 = (c.limb 0).lane ∧ s.get 1 = (c.limb 1).lane := by
  have hch : challengeOf s
      = E.ofLimbs (K.ofLane (s.get 0)) (K.ofLane (s.get 1)) := by
    simp [challengeOf, Keccak.lane, Vector.get]
  constructor
  · intro h
    rw [hch] at h
    constructor
    · have h0 := congrArg (fun x : E => (x.limb 0).lane) h
      exact h0
    · have h1 := congrArg (fun x : E => (x.limb 1).lane) h
      exact h1
  · intro h
    rw [hch, h.1, h.2, ofLane_lane, ofLane_lane, ofLimbs_limbs]

/-- Exact census of a lane projection: fixing the lanes in `T` leaves
exactly `2 ^ (64 * (25 - T.card))` states. -/
private theorem proj_card (T : Finset (Fin 25)) (v : Fin 25 → UInt64) :
    Nat.card {s : KeccakState // ∀ i ∈ T, s.get i = v i}
      = 2 ^ (64 * (25 - T.card)) := by
  have e : {s : KeccakState // ∀ i ∈ T, s.get i = v i}
      ≃ ({i : Fin 25 // i ∉ T} → UInt64) :=
    ⟨fun s i => s.1.get i.1,
     fun f => ⟨Vector.ofFn (fun i => if h : i ∈ T then v i else f ⟨i, h⟩),
      by intro i hi; rw [get_ofFn]; simp [hi]⟩,
     fun s => by
      apply Subtype.ext
      apply Vector.ext
      intro i hi
      show (Vector.ofFn _).get ⟨i, hi⟩ = s.1.get ⟨i, hi⟩
      rw [get_ofFn]
      by_cases h : ⟨i, hi⟩ ∈ T
      · simp only [h, dite_true]
        exact (s.2 ⟨i, hi⟩ h).symm
      · simp [h],
     fun f => by
      funext i
      show (Vector.ofFn _).get i.1 = f i
      rw [get_ofFn]
      simp [i.2]⟩
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, card_uint64,
    show (Finset.univ : Finset {i : Fin 25 // i ∉ T}).card = 25 - T.card by
      simp [Fintype.card_subtype_compl], ← pow_mul]

private theorem challenge_card (c : E) :
    Nat.card {s : KeccakState // challengeOf s = c} = 2 ^ 1472 := by
  have h := proj_card {0, 1}
    (fun i => if i = 0 then (c.limb 0).lane else (c.limb 1).lane)
  rw [show Nat.card {s : KeccakState // challengeOf s = c}
      = Nat.card {s : KeccakState // ∀ i ∈ ({0, 1} : Finset (Fin 25)),
          s.get i = (if i = 0 then (c.limb 0).lane else (c.limb 1).lane)} from
    Nat.card_congr (Equiv.subtypeEquivRight (fun s => by
      rw [challengeOf_eq_iff]
      constructor
      · intro h i hi
        fin_cases hi
        · simpa using h.1
        · simpa using h.2
      · intro h
        constructor
        · simpa using h 0 (by simp)
        · simpa using h 1 (by simp)))]
  rw [h]
  norm_num

private theorem challenge_lane2_card (c : E) (w : UInt64) :
    Nat.card {s : KeccakState // challengeOf s = c ∧ Keccak.lane s 2 = w}
      = 2 ^ 1408 := by
  have h := proj_card {0, 1, 2}
    (fun i => if i = 0 then (c.limb 0).lane
      else if i = 1 then (c.limb 1).lane else w)
  rw [show Nat.card {s : KeccakState // challengeOf s = c ∧ Keccak.lane s 2 = w}
      = Nat.card {s : KeccakState // ∀ i ∈ ({0, 1, 2} : Finset (Fin 25)),
          s.get i = (if i = 0 then (c.limb 0).lane
            else if i = 1 then (c.limb 1).lane else w)} from
    Nat.card_congr (Equiv.subtypeEquivRight (fun s => by
      rw [challengeOf_eq_iff, show Keccak.lane s 2 = s.get 2 from lane_eq_get s 2]
      constructor
      · intro h i hi
        fin_cases hi
        · simpa using h.1.1
        · simpa using h.1.2
        · simpa using h.2
      · intro h
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simpa using h 0 (by simp)
        · simpa using h 1 (by simp)
        · simpa using h 2 (by simp)))]
  rw [h]
  norm_num

/-- Exact fiber census of the leanVM Fiat-Shamir challenge projection,
closing the fiber-cardinality limitation of merged PR #1099. -/
theorem result :
    (∀ (T : Finset (Fin 25)) (v : Fin 25 → UInt64),
      Nat.card {s : KeccakState // ∀ i ∈ T, s.get i = v i}
        = 2 ^ (64 * (25 - T.card))) ∧
    (∀ c : E, Nat.card {s : KeccakState // challengeOf s = c} = 2 ^ 1472) ∧
    (∀ (c : E) (A : Finset UInt64),
      Nat.card {s : KeccakState // challengeOf s = c ∧ Keccak.lane s 2 ∈ A}
        = A.card * 2 ^ 1408) ∧
    Nat.card KeccakState = 2 ^ 1600 ∧
    Function.Surjective challengeOf := by
  refine ⟨proj_card, challenge_card, ?_, ?_, ?_⟩
  · intro c A
    have e : {s : KeccakState // challengeOf s = c ∧ Keccak.lane s 2 ∈ A}
        ≃ Σ w : A, {s : KeccakState // challengeOf s = c ∧ Keccak.lane s 2 = w.1} :=
      ⟨fun s => ⟨⟨Keccak.lane s.1 2, s.2.2⟩, ⟨s.1, s.2.1, rfl⟩⟩,
       fun x => ⟨x.2.1, x.2.2.1, by rw [x.2.2.2]; exact x.1.2⟩,
       fun s => rfl,
       fun x => by
        obtain ⟨⟨w, hw⟩, ⟨s, hc, hl⟩⟩ := x
        refine Sigma.ext (Subtype.ext hl) ?_
        cases hl
        exact HEq.rfl⟩
    rw [Nat.card_congr e, Nat.card_sigma]
    simp [challenge_lane2_card, Finset.sum_const]
  · have h := proj_card (∅ : Finset (Fin 25)) (fun _ => 0)
    simpa using h
  · intro c
    have h := challenge_card c
    have hpos : 0 < Nat.card {s : KeccakState // challengeOf s = c} := by
      rw [h]; positivity
    obtain ⟨⟨s, hs⟩⟩ := Nat.card_pos_iff.mp hpos
    exact ⟨s, hs⟩

end Contribution

#print axioms Contribution.result
