import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.Occupied

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

/-!
# Warm-cache occupied selection: the arbitrary-fill frontier

Pinned upstream: VCVio@de1c84d6a948a3f7f6b379d94dd4358904188b34,
`OracleComp.AcceptedScan.cachedSelection` / `scanWithAnswer`.
Upstream `cachedSelection_le_of_accepted` (and merged #5779, which
prices its coefficient) fills one cache entry with an *accepted*
word.  This file closes the fill-value frontier stated in #5779's
limitations: filling several entries at once, fills with rejected
words, and equality cases.

The mechanism is blocking.  A fresh accepted answer at an unoccupied
schedule position stops the scan at a position that is not initially
occupied, hiding every later occupied position.  Filling that entry
in advance -- with *any* word, accepted or rejected -- removes the
block: an accepted fill stops the scan at an occupied position, a
rejected fill lets the scan continue to the tail with probability
one instead of only on a fresh rejection.  So an arbitrary fill can
only increase the occupied-selection probability, provided it does
not overwrite an entry that already holds an accepted word.  That
hypothesis is exact: overwriting an accepted entry with a rejected
word drops the probability from `1` to `0` in the one-position
instance.  Filling any list of entries with accepted words is
monotone by iteration, and filling an entry outside the schedule
changes nothing.
-/

namespace Contribution

open OracleComp OracleSpec OracleComp.AcceptedScan
open scoped ENNReal

/-- Fold form of the arbitrary-fill monotonicity: if the filled entry
does not already hold an accepted word, filling it with any word can
only increase the answer probability of selecting an initially
occupied position. -/
private theorem fill_le {A X Y : Type} [DecidableEq A] [DecidableEq Y]
    [SampleableType Y] (accepted : Finset Y) (encode : X → A) (a : A)
    (v : Y) (c : QueryCache (A →ₒ Y))
    (prior : ∀ w ∈ accepted, c a ≠ some w) :
    ∀ xs : List X, (xs.map encode).Nodup →
      answerProbability accepted encode c
          (cachedSelection accepted encode c) xs ≤
        answerProbability accepted encode (c.cacheQuery a v)
          (cachedSelection accepted encode (c.cacheQuery a v)) xs := by
  intro xs
  induction xs with
  | nil => intro _; simp [answerProbability, cachedSelection]
  | cons x xs ih =>
    intro distinct
    have distinct_tail : (xs.map encode).Nodup :=
      (List.nodup_cons.mp distinct).2
    have htail := ih distinct_tail
    by_cases probe : encode x = a
    · have hafter : (c.cacheQuery a v) (encode x) = some v := by
        rw [probe]
        exact QueryCache.cacheQuery_self c a v
      by_cases hv : v ∈ accepted
      · have bound : answerProbability accepted encode c
            (cachedSelection accepted encode c) (x :: xs) ≤ 1 := by
          rw [← prEvent_scanWithAnswer accepted encode (x :: xs) distinct c]
          exact prEvent_le_one _
        refine bound.trans_eq ?_
        simp only [answerProbability, List.foldr_cons, hafter, hv, ↓reduceIte]
        exact (ite_eq_left ⟨v, hv, hafter⟩).symm
      · cases hc : c (encode x) with
        | some w =>
          have hw : w ∉ accepted := by
            intro hw
            exact prior w hw (by rw [← probe, hc])
          simp only [answerProbability, List.foldr_cons, hc, hafter, hw, hv,
            ↓reduceIte]
          exact htail
        | none =>
          have hev : ∀ y : Y, ¬ cachedSelection accepted encode c
              (some (x, y)) := by
            rintro y ⟨w, -, hcw⟩
            rw [hc] at hcw
            exact absurd hcw (by simp)
          simp only [answerProbability, List.foldr_cons, hc, hafter, hv,
            ↓reduceIte]
          have hzero : Pr{let y ← $ᵗ Y}[y ∈ accepted ∧
              cachedSelection accepted encode c (some (x, y))] = 0 := by
            simp [hev]
          rw [hzero, zero_add]
          calc Pr{let y ← $ᵗ Y}[y ∉ accepted] *
                answerProbability accepted encode c
                  (cachedSelection accepted encode c) xs
              ≤ 1 * answerProbability accepted encode (c.cacheQuery a v)
                  (cachedSelection accepted encode (c.cacheQuery a v)) xs := by
                exact mul_le_mul (prEvent_le_one _) htail bot_le bot_le
            _ = answerProbability accepted encode (c.cacheQuery a v)
                  (cachedSelection accepted encode (c.cacheQuery a v)) xs :=
                one_mul _
    · have hcache : (c.cacheQuery a v) (encode x) = c (encode x) :=
        QueryCache.cacheQuery_of_ne c v probe
      cases hc : c (encode x) with
      | some w =>
        by_cases hw : w ∈ accepted
        · simp only [answerProbability, List.foldr_cons, hc, hcache, hw,
            ↓reduceIte]
          rw [ite_eq_left ⟨w, hw, hc⟩, ite_eq_left ⟨w, hw, by rw [hcache, hc]⟩]
        · simp only [answerProbability, List.foldr_cons, hc, hcache, hw,
            ↓reduceIte]
          exact htail
      | none =>
        have hev : ∀ y : Y, ¬ cachedSelection accepted encode c
            (some (x, y)) := by
          rintro y ⟨w, -, hcw⟩
          rw [hc] at hcw
          exact absurd hcw (by simp)
        have hev' : ∀ y : Y, ¬ cachedSelection accepted encode
            (c.cacheQuery a v) (some (x, y)) := by
          rintro y ⟨w, -, hcw⟩
          rw [hcache, hc] at hcw
          exact absurd hcw (by simp)
        simp only [answerProbability, List.foldr_cons, hc, hcache]
        have hzero : Pr{let y ← $ᵗ Y}[y ∈ accepted ∧
            cachedSelection accepted encode c (some (x, y))] = 0 := by
          simp [hev]
        have hzero' : Pr{let y ← $ᵗ Y}[y ∈ accepted ∧
            cachedSelection accepted encode (c.cacheQuery a v)
              (some (x, y))] = 0 := by
          simp [hev']
        rw [hzero, hzero', zero_add, zero_add]
        exact mul_le_mul le_rfl htail bot_le bot_le

/-- Fold congruence: two caches agreeing on every schedule position
give the same answer probability, when the events agree on every
schedule position and on exhaustion. -/
private theorem answerProbability_congr_event {A X Y : Type}
    [DecidableEq Y] [SampleableType Y] (accepted : Finset Y)
    (encode : X → A) (c d : QueryCache (A →ₒ Y))
    (E F : Option (X × Y) → Prop) :
    ∀ xs : List X, (∀ x ∈ xs, c (encode x) = d (encode x)) →
      (∀ x ∈ xs, ∀ y : Y, E (some (x, y)) ↔ F (some (x, y))) →
      (E none ↔ F none) →
      answerProbability accepted encode c E xs =
        answerProbability accepted encode d F xs := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ hnone
    simp only [answerProbability, List.foldr_nil]
    by_cases hE : E none
    · have hF : F none := hnone.mp hE
      simp [hE, hF]
    · have hF : ¬ F none := fun h => hE (hnone.mpr h)
      simp [hE, hF]
  | cons x xs ih =>
    intro hagree hevent hnone
    have htail := ih (fun z hz => hagree z (List.mem_cons_of_mem x hz))
      (fun z hz => hevent z (List.mem_cons_of_mem x hz)) hnone
    have hx : c (encode x) = d (encode x) := hagree x (by simp)
    have htail' := htail
    simp only [answerProbability, List.foldr_cons] at htail' ⊢
    rw [hx, htail']
    cases hd : d (encode x) with
    | some w =>
      by_cases hw : w ∈ accepted
      · simp only [hw, ↓reduceIte]
        by_cases hE : E (some (x, w))
        · have hF : F (some (x, w)) := (hevent x (by simp) w).mp hE
          simp [hE, hF]
        · have hF : ¬ F (some (x, w)) :=
            fun h => hE ((hevent x (by simp) w).mpr h)
          simp [hE, hF]
      · simp only [hw, ↓reduceIte]
    | none =>
      have hpr : Pr{let y ← $ᵗ Y}[y ∈ accepted ∧ E (some (x, y))] =
          Pr{let y ← $ᵗ Y}[y ∈ accepted ∧ F (some (x, y))] :=
        prEvent_congr ($ᵗ Y) _ _ fun y => ⟨fun ⟨hy, hE⟩ =>
          ⟨hy, (hevent x (by simp) y).mp hE⟩, fun ⟨hy, hF⟩ =>
          ⟨hy, (hevent x (by simp) y).mpr hF⟩⟩
      simp only [hpr]

/-- The arbitrary-fill frontier of warm-cache occupied selection.

1. Filling one entry with any word, accepted or rejected, can only
   increase the probability of selecting an initially occupied
   position, provided the entry does not already hold an accepted
   word: a fresh accepted answer at an unoccupied position blocks
   later occupied positions, and any fill removes that block.
2. Filling any list of entries with accepted words is monotone.
3. Filling an entry outside the schedule changes nothing.
4. The hypothesis in (1) is exact: overwriting an accepted entry
   with a rejected word drops the probability from `1` to `0`. -/
theorem result :
    (∀ {A X Y : Type} [DecidableEq A] [DecidableEq Y] [SampleableType Y]
      (accepted : Finset Y) (encode : X → A) (xs : List X)
      (_distinct : (xs.map encode).Nodup) (c : QueryCache (A →ₒ Y))
      (a : A) (v : Y), (∀ w ∈ accepted, c a ≠ some w) →
      Pr{let z ← (simulateQ randomOracle
          (scanWithAnswer accepted encode xs)).run c}[
        cachedSelection accepted encode c z.1] ≤
      Pr{let z ← (simulateQ randomOracle
          (scanWithAnswer accepted encode xs)).run (c.cacheQuery a v)}[
        cachedSelection accepted encode (c.cacheQuery a v) z.1]) ∧
    (∀ {A X Y : Type} [DecidableEq A] [DecidableEq Y] [SampleableType Y]
      (accepted : Finset Y) (encode : X → A) (xs : List X)
      (_distinct : (xs.map encode).Nodup) (c : QueryCache (A →ₒ Y))
      (fills : List (A × Y)), (∀ p ∈ fills, p.2 ∈ accepted) →
      Pr{let z ← (simulateQ randomOracle
          (scanWithAnswer accepted encode xs)).run c}[
        cachedSelection accepted encode c z.1] ≤
      Pr{let z ← (simulateQ randomOracle
          (scanWithAnswer accepted encode xs)).run
          (fills.foldl (fun (c : QueryCache (A →ₒ Y)) (p : A × Y) =>
            c.cacheQuery p.1 p.2) c)}[
        cachedSelection accepted encode
          (fills.foldl (fun (c : QueryCache (A →ₒ Y)) (p : A × Y) =>
            c.cacheQuery p.1 p.2) c) z.1]) ∧
    (∀ {A X Y : Type} [DecidableEq A] [DecidableEq Y] [SampleableType Y]
      (accepted : Finset Y) (encode : X → A) (xs : List X)
      (_distinct : (xs.map encode).Nodup) (c : QueryCache (A →ₒ Y))
      (a : A) (v : Y), a ∉ xs.map encode →
      Pr{let z ← (simulateQ randomOracle
          (scanWithAnswer accepted encode xs)).run c}[
        cachedSelection accepted encode c z.1] =
      Pr{let z ← (simulateQ randomOracle
          (scanWithAnswer accepted encode xs)).run (c.cacheQuery a v)}[
        cachedSelection accepted encode (c.cacheQuery a v) z.1]) ∧
    (answerProbability ({true} : Finset Bool) (id : Unit → Unit)
        ((QueryCache.ofFn fun _ : Unit => some true) :
          QueryCache (Unit →ₒ Bool))
        (cachedSelection ({true} : Finset Bool) (id : Unit → Unit)
          ((QueryCache.ofFn fun _ : Unit => some true) :
            QueryCache (Unit →ₒ Bool))) [()] = 1 ∧
     answerProbability ({true} : Finset Bool) (id : Unit → Unit)
        (((QueryCache.ofFn fun _ : Unit => some true) :
          QueryCache (Unit →ₒ Bool)).cacheQuery () false)
        (cachedSelection ({true} : Finset Bool) (id : Unit → Unit)
          (((QueryCache.ofFn fun _ : Unit => some true) :
            QueryCache (Unit →ₒ Bool)).cacheQuery () false)) [()] = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A X Y _ _ _ accepted encode xs distinct c a v prior
    rw [prEvent_scanWithAnswer accepted encode xs distinct c,
      prEvent_scanWithAnswer accepted encode xs distinct (c.cacheQuery a v)]
    exact fill_le accepted encode a v c prior xs distinct
  · intro A X Y _ _ _ accepted encode xs distinct c fills hacc
    induction fills generalizing c with
    | nil => exact le_rfl
    | cons p fills ih =>
      have hstep := cachedSelection_le_of_accepted accepted encode xs distinct
        c p.1 p.2 (hacc p (by simp))
      have hrest := ih (c := c.cacheQuery p.1 p.2)
        (fun q hq => hacc q (List.mem_cons_of_mem p hq))
      exact hstep.trans hrest
  · intro A X Y _ _ _ accepted encode xs distinct c a v hout
    rw [prEvent_scanWithAnswer accepted encode xs distinct c,
      prEvent_scanWithAnswer accepted encode xs distinct (c.cacheQuery a v)]
    apply answerProbability_congr_event accepted encode c (c.cacheQuery a v)
    · intro x hx
      exact (QueryCache.cacheQuery_of_ne c v (fun h =>
        hout (List.mem_map.mpr ⟨x, hx, h⟩))).symm
    · intro x hx y
      constructor
      · rintro ⟨w, hw, hcw⟩
        exact ⟨w, hw, by
          rw [QueryCache.cacheQuery_of_ne c v (fun h =>
            hout (List.mem_map.mpr ⟨x, hx, h⟩))]
          exact hcw⟩
      · rintro ⟨w, hw, hcw⟩
        refine ⟨w, hw, ?_⟩
        rw [QueryCache.cacheQuery_of_ne c v (fun h =>
          hout (List.mem_map.mpr ⟨x, hx, h⟩))] at hcw
        exact hcw
    · exact Iff.rfl
  · constructor
    · simp [answerProbability, cachedSelection]
    · have hcache : (((QueryCache.ofFn fun _ : Unit => some true) :
            QueryCache (Unit →ₒ Bool)).cacheQuery () false)
          ((id : Unit → Unit) ()) = some false :=
        QueryCache.cacheQuery_self _ _ _
      simp [answerProbability, cachedSelection, hcache]

end Contribution

#print axioms Contribution.result
  rw [adv_advantage ℓ hℓ, sum_zeta ℓ]
end Contribution
partial def canonSize : Lean.Expr → Nat
  | .app f a => 7 + canonSize f + canonSize a
  | .lam _ t b _ => 10 + canonSize t + canonSize b
  | .forallE _ t b _ => 10 + canonSize t + canonSize b
  | .letE _ t v b _ => 8 + canonSize t + canonSize v + canonSize b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort _ => 8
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
