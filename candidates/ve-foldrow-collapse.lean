import Statement.Verifier.Whir
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-!
# Singular-collapse transport for the WHIR query-row fold

Merged verified-ethereum #2082 proves that at exact lane count the
pinned `foldRow` is a scaled multilinear evaluation iff no combiner
`c_i = alpha_i + beta_i * ofK x` equals `1`, and that on the singular
locus no single scale and full-length point represent it.  This record
gives the exact positive description on (and across) that locus, for
arbitrary combiners with no hypothesis at all: summing the table over
the singular coordinates produces a collapsed table of length
`2 ^ (number of nonsingular rounds)`, and the fold is exactly the
scaled multilinear evaluation of that collapsed table at the
nonsingular coordinates `(1 + c_i)⁻¹` with scale `∏ (1 + c_i)` over
nonsingular rounds only.  Off the locus the collapsed table is the
table itself, recovering #2082's formula; on the fully singular locus
the fold is the sum of all lanes.  The generic development is over a
characteristic-two field and is instantiated at the pinned `E`, where
`foldPairs`/`multilinearEval`/`foldLanes`/`foldRow` are definitionally
the generic folds below.
-/

namespace Contribution

/-- The affine combiner of a fold round at the query point `x`. -/
def combiner (x : K) (r : FoldRound) : E := r.alpha + r.beta * ofK x

section Generic

variable {F : Type} [Field F] [CharP F 2]

/-- One sumcheck fold of adjacent pairs at coordinate `r`. -/
def foldPairsS (r : F) : List F → List F
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairsS r rest
  | _ => []

/-- Multilinear evaluation by iterated pair folding. -/
def mleS (table point : List F) : F :=
  (point.foldl (fun cur r ↦ foldPairsS r cur) table).headD 0

/-- One WHIR lane fold with combiner `c`: adjacent `(f, g)` become
`g + c * f`. -/
def foldLanesS (c : F) : List F → List F
  | f :: g :: rest => (g + c * f) :: foldLanesS c rest
  | _ => []

/-- The generic row fold over a combiner list. -/
def foldRowS (values : List F) (cs : List F) : F :=
  (cs.foldl (fun vs c ↦ foldLanesS c vs) values).headD 0

/-- Even-indexed lanes (bit 0 clear). -/
def evens : List F → List F
  | a :: _ :: rest => a :: evens rest
  | [a] => [a]
  | [] => []

/-- Odd-indexed lanes (bit 0 set). -/
def odds : List F → List F
  | _ :: b :: rest => b :: odds rest
  | _ => []

/-- Interleave two tables lane by lane. -/
def interleave : List F → List F → List F
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => a :: b :: interleave as bs

/-- Pointwise linear combination `a * u + b * v`. -/
def linComb (u v : F) (A B : List F) : List F :=
  List.zipWith (fun a b ↦ a * u + b * v) A B

private theorem linComb_cons (u v a b : F) (A B : List F) :
    linComb u v (a :: A) (b :: B) = (a * u + b * v) :: linComb u v A B := rfl

private theorem linComb_nil (u v : F) (B : List F) :
    linComb u v [] B = [] := by cases B <;> rfl

open Classical in
/-- The nonsingular combiners, in round order. -/
noncomputable def nonsingular : List F → List F
  | [] => []
  | c :: cs => if c = 1 then nonsingular cs else c :: nonsingular cs

open Classical in
/-- How many combiners are singular (equal to `1`). -/
noncomputable def singularCount : List F → ℕ
  | [] => 0
  | c :: cs => if c = 1 then singularCount cs + 1 else singularCount cs

open Classical in
/-- The collapsed table: sum over every singular coordinate, keep the
nonsingular coordinates as table bits.  A singular first round sums
adjacent pairs; a nonsingular first round keeps bit 0 and collapses
the even and odd sub-tables over the remaining rounds. -/
noncomputable def collapseTable : List F → List F → List F
  | [], values => values
  | c :: cs, values =>
      if c = 1 then collapseTable cs (foldLanesS 1 values)
      else interleave (collapseTable cs (evens values))
        (collapseTable cs (odds values))

private theorem add_self' (a : F) : a + a = 0 := by
  rw [← two_mul, CharTwo.two_eq_zero, zero_mul]

private theorem one_add_ne_zero {c : F} (hc : c ≠ 1) : (1 : F) + c ≠ 0 := by
  intro h
  apply hc
  have h2 := congrArg (· + 1) h
  simp only [zero_add] at h2
  have h3 : (1 + c) + 1 = c := by
    calc (1 + c) + 1 = c + (1 + 1) := by ring
    _ = c := by rw [add_self']; simp
  rw [h3] at h2
  exact h2

private theorem foldPairsS_length (r : F) (t : List F) :
    (foldPairsS r t).length = t.length / 2 := by
  induction t using foldPairsS.induct with
  | case1 a b rest ih => simp [foldPairsS, ih]; omega
  | case2 t h => cases t with
    | nil => simp [foldPairsS]
    | cons a t => cases t with
      | nil => simp [foldPairsS]
      | cons b rest => exact (h a b rest rfl).elim

private theorem foldLanesS_length (c : F) (t : List F) :
    (foldLanesS c t).length = t.length / 2 := by
  induction t using foldLanesS.induct with
  | case1 f g rest ih => simp [foldLanesS, ih]; omega
  | case2 t h => cases t with
    | nil => simp [foldLanesS]
    | cons a t => cases t with
      | nil => simp [foldLanesS]
      | cons b rest => exact (h a b rest rfl).elim

private theorem evens_length (t : List F) :
    (evens t).length = (t.length + 1) / 2 := by
  induction t using evens.induct with
  | case1 a b rest ih => simp [evens, ih]; omega
  | case2 a => simp [evens]
  | case3 => simp [evens]

private theorem odds_length (t : List F) :
    (odds t).length = t.length / 2 := by
  induction t using odds.induct with
  | case1 a b rest ih => simp [odds, ih]; omega
  | case2 t h => cases t with
    | nil => simp [odds]
    | cons a t => cases t with
      | nil => simp [odds]
      | cons b rest => exact (h a b rest rfl).elim

private theorem interleave_length {A B : List F} (h : A.length = B.length) :
    (interleave A B).length = A.length + B.length := by
  induction A generalizing B with
  | nil => cases B with
    | nil => simp [interleave]
    | cons b bs => simp at h
  | cons a as ih => cases B with
    | nil => simp at h
    | cons b bs =>
        have h' : as.length = bs.length := by simpa using h
        rw [show interleave (a :: as) (b :: bs) =
          a :: b :: interleave as bs from rfl]
        simp only [List.length_cons]
        rw [ih h']; omega

private theorem foldPairsS_map_mul (s r : F) (t : List F) :
    foldPairsS r (t.map (s * ·)) = (foldPairsS r t).map (s * ·) := by
  induction t using foldPairsS.induct with
  | case1 a b rest ih =>
      simp only [List.map_cons, foldPairsS, ih]
      congr 1
      ring
  | case2 t h => cases t with
    | nil => rfl
    | cons a t => cases t with
      | nil => rfl
      | cons b rest => exact (h a b rest rfl).elim

private theorem mleS_map_mul (s : F) (t point : List F)
    (h : t.length = 2 ^ point.length) :
    mleS (t.map (s * ·)) point = s * mleS t point := by
  induction point generalizing t with
  | nil =>
      have ht : t.length = 1 := by simpa using h
      obtain ⟨a, rfl⟩ : ∃ a, t = [a] := by
        cases t with
        | nil => simp at ht
        | cons a t => cases t with
          | nil => exact ⟨a, rfl⟩
          | cons b t => simp at ht
      simp [mleS]
  | cons r point ih =>
      have hlen : (foldPairsS r t).length = 2 ^ point.length := by
        rw [foldPairsS_length, h]; simp [pow_succ]
      have e1 : mleS (t.map (s * ·)) (r :: point) =
          mleS (foldPairsS r (t.map (s * ·))) point := rfl
      have e2 : mleS t (r :: point) = mleS (foldPairsS r t) point := rfl
      rw [e1, e2, foldPairsS_map_mul, ih _ hlen]

private theorem foldLanesS_eq (c : F) (hc : c ≠ 1) (t : List F) :
    foldLanesS c t = (foldPairsS (1 + c)⁻¹ t).map ((1 + c) * ·) := by
  have h1 : (1 : F) + c ≠ 0 := one_add_ne_zero hc
  induction t using foldLanesS.induct with
  | case1 f g rest ih =>
      simp only [foldLanesS, foldPairsS, List.map_cons, ih]
      congr 1
      field_simp
      ring_nf
      simp [CharTwo.two_eq_zero]
  | case2 t h => cases t with
    | nil => rfl
    | cons a t => cases t with
      | nil => rfl
      | cons b rest => exact (h a b rest rfl).elim

private theorem foldPairsS_eq_linComb (r : F) (t : List F) :
    foldPairsS r t = linComb (1 + r) r (evens t) (odds t) := by
  induction t using foldPairsS.induct with
  | case1 a b rest ih =>
      simp only [foldPairsS, evens, odds, linComb_cons]
      rw [ih]
  | case2 t h => cases t with
    | nil => rfl
    | cons a t => cases t with
      | nil => rfl
      | cons b rest => exact (h a b rest rfl).elim

private theorem foldPairsS_interleave (r : F) :
    ∀ A B : List F, A.length = B.length →
      foldPairsS r (interleave A B) = linComb (1 + r) r A B
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      have h' : as.length = bs.length := by simpa using h
      show foldPairsS r (a :: b :: interleave as bs) = _
      simp only [foldPairsS, linComb_cons]
      rw [foldPairsS_interleave r as bs h']
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem foldLanesS_one_linComb (u v : F) :
    ∀ A B : List F, A.length = B.length →
      foldLanesS 1 (linComb u v A B) =
        linComb u v (foldLanesS 1 A) (foldLanesS 1 B)
  | a1 :: a2 :: A, b1 :: b2 :: B, h => by
      have h' : A.length = B.length := by
        simp only [List.length_cons] at h; omega
      simp only [linComb_cons, foldLanesS]
      rw [foldLanesS_one_linComb u v A B h']
      congr 1
      ring
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

private theorem evens_linComb (u v : F) :
    ∀ A B : List F, A.length = B.length →
      evens (linComb u v A B) = linComb u v (evens A) (evens B)
  | a1 :: a2 :: A, b1 :: b2 :: B, h => by
      have h' : A.length = B.length := by
        simp only [List.length_cons] at h; omega
      simp only [linComb_cons, evens]
      rw [evens_linComb u v A B h']
  | [], [], _ => rfl
  | [a], [b], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

private theorem odds_linComb (u v : F) :
    ∀ A B : List F, A.length = B.length →
      odds (linComb u v A B) = linComb u v (odds A) (odds B)
  | a1 :: a2 :: A, b1 :: b2 :: B, h => by
      have h' : A.length = B.length := by
        simp only [List.length_cons] at h; omega
      simp only [linComb_cons, odds]
      rw [odds_linComb u v A B h']
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

private theorem interleave_linComb (u v : F) :
    ∀ A B C D : List F, A.length = B.length → C.length = D.length →
      interleave (linComb u v A B) (linComb u v C D) =
        linComb u v (interleave A C) (interleave B D)
  | [], [], C, D, _, hCD => by
      cases C with
      | nil => cases D with
        | nil => rfl
        | cons d ds => simp at hCD
      | cons c cs => cases D with
        | nil => simp at hCD
        | cons d ds =>
            simp only [linComb_cons, linComb_nil, interleave]
            rw [interleave_linComb u v [] [] cs ds rfl (by simpa using hCD)]
  | a :: as, b :: bs, [], [], hAB, _ => by
      simp only [linComb_cons, linComb_nil, interleave]
      rw [interleave_linComb u v as bs [] [] (by simpa using hAB) rfl]
  | a :: as, b :: bs, c :: cs, d :: ds, hAB, hCD => by
      simp only [linComb_cons, linComb_nil, interleave]
      rw [interleave_linComb u v as bs cs ds (by simpa using hAB)
        (by simpa using hCD)]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp at h

private theorem collapseTable_linComb (u v : F) (cs : List F) :
    ∀ A B : List F, A.length = 2 ^ cs.length → B.length = 2 ^ cs.length →
      collapseTable cs (linComb u v A B) =
        linComb u v (collapseTable cs A) (collapseTable cs B) := by
  induction cs with
  | nil => intro A B _ _; rfl
  | cons c cs ih =>
      intro A B hA hB
      have hAB : A.length = B.length := by rw [hA, hB]
      by_cases hc : c = 1
      · subst hc
        have e : ∀ t : List F, collapseTable (1 :: cs) t =
            collapseTable cs (foldLanesS 1 t) := by
          intro t; simp [collapseTable]
        rw [e, e, e, foldLanesS_one_linComb u v A B hAB]
        apply ih
        · rw [foldLanesS_length, hA]; simp [pow_succ]
        · rw [foldLanesS_length, hB]; simp [pow_succ]
      · have e : ∀ t : List F, collapseTable (c :: cs) t =
            interleave (collapseTable cs (evens t))
              (collapseTable cs (odds t)) := by
          intro t; simp [collapseTable, hc]
        have hevA : (evens A).length = 2 ^ cs.length := by
          rw [evens_length, hA]; simp [pow_succ]; omega
        have hevB : (evens B).length = 2 ^ cs.length := by
          rw [evens_length, hB]; simp [pow_succ]; omega
        have hodA : (odds A).length = 2 ^ cs.length := by
          rw [odds_length, hA]; simp [pow_succ]
        have hodB : (odds B).length = 2 ^ cs.length := by
          rw [odds_length, hB]; simp [pow_succ]
        rw [e, e, e, evens_linComb u v A B hAB, odds_linComb u v A B hAB,
          ih _ _ hevA hevB, ih _ _ hodA hodB]
        apply interleave_linComb
        · rw [collapseTable_length_aux cs (evens A) hevA,
            collapseTable_length_aux cs (evens B) hevB]
        · rw [collapseTable_length_aux cs (odds A) hodA,
            collapseTable_length_aux cs (odds B) hodB]
where
  collapseTable_length_aux : ∀ (cs : List F) (t : List F),
      t.length = 2 ^ cs.length →
      (collapseTable cs t).length = 2 ^ (nonsingular cs).length := by
    intro cs
    induction cs with
    | nil => intro t ht; simpa [collapseTable, nonsingular] using ht
    | cons c cs ih =>
        intro t ht
        by_cases hc : c = 1
        · subst hc
          have hlen : (foldLanesS 1 t).length = 2 ^ cs.length := by
            rw [foldLanesS_length, ht]; simp [pow_succ]
          have e1 : collapseTable (1 :: cs) t =
              collapseTable cs (foldLanesS 1 t) := by simp [collapseTable]
          have e2 : nonsingular (1 :: cs) = nonsingular cs := by
            simp [nonsingular]
          rw [e1, e2]; exact ih _ hlen
        · have hev : (evens t).length = 2 ^ cs.length := by
            rw [evens_length, ht]; simp [pow_succ]; omega
          have hod : (odds t).length = 2 ^ cs.length := by
            rw [odds_length, ht]; simp [pow_succ]
          have e1 : collapseTable (c :: cs) t =
              interleave (collapseTable cs (evens t))
                (collapseTable cs (odds t)) := by simp [collapseTable, hc]
          have e2 : nonsingular (c :: cs) = c :: nonsingular cs := by
            simp [nonsingular, hc]
          rw [e1, e2, interleave_length (by rw [ih _ hev, ih _ hod]),
            ih _ hev, ih _ hod]
          simp [pow_succ]; ring

private theorem collapseTable_length (cs : List F) (t : List F)
    (ht : t.length = 2 ^ cs.length) :
    (collapseTable cs t).length = 2 ^ (nonsingular cs).length :=
  collapseTable_linComb.collapseTable_length_aux cs t ht

private theorem evens_map (s : F) (t : List F) :
    evens (t.map (s * ·)) = (evens t).map (s * ·) := by
  induction t using evens.induct with
  | case1 a b rest ih => simp [evens, ih]
  | case2 a => simp [evens]
  | case3 => simp [evens]

private theorem odds_map (s : F) (t : List F) :
    odds (t.map (s * ·)) = (odds t).map (s * ·) := by
  induction t using odds.induct with
  | case1 a b rest ih => simp [odds, ih]
  | case2 t h => cases t with
    | nil => rfl
    | cons a t => cases t with
      | nil => rfl
      | cons b rest => exact (h a b rest rfl).elim

private theorem interleave_map (s : F) (A B : List F) :
    interleave (A.map (s * ·)) (B.map (s * ·)) =
      (interleave A B).map (s * ·) := by
  induction A generalizing B with
  | nil => cases B with
    | nil => rfl
    | cons b bs => simp [interleave]
  | cons a as ih => cases B with
    | nil => simp [interleave]
    | cons b bs =>
        simp only [List.map_cons]
        rw [show interleave (s * a :: as.map (s * ·))
            (s * b :: bs.map (s * ·)) =
          s * a :: s * b :: interleave (as.map (s * ·)) (bs.map (s * ·))
          from rfl, ih,
          show interleave (a :: as) (b :: bs) =
            a :: b :: interleave as bs from rfl]
        simp

private theorem foldLanesS_map_mul (s c : F) (t : List F) :
    foldLanesS c (t.map (s * ·)) = (foldLanesS c t).map (s * ·) := by
  induction t using foldLanesS.induct with
  | case1 f g rest ih =>
      simp only [List.map_cons, foldLanesS, ih]
      congr 1
      ring
  | case2 t h => cases t with
    | nil => rfl
    | cons a t => cases t with
      | nil => rfl
      | cons b rest => exact (h a b rest rfl).elim

private theorem collapseTable_map_mul (s : F) (cs : List F) (t : List F) :
    collapseTable cs (t.map (s * ·)) = (collapseTable cs t).map (s * ·) := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih =>
      by_cases hc : c = 1
      · subst hc
        have e : ∀ w : List F, collapseTable (1 :: cs) w =
            collapseTable cs (foldLanesS 1 w) := by
          intro w; simp [collapseTable]
        rw [e, e, foldLanesS_map_mul, ih]
      · have e : ∀ w : List F, collapseTable (c :: cs) w =
            interleave (collapseTable cs (evens w))
              (collapseTable cs (odds w)) := by
          intro w; simp [collapseTable, hc]
        rw [e, e, evens_map, odds_map, ih, ih, interleave_map]

/-- The singular-collapse formula, generic form: for arbitrary
combiners, the fold is the scaled multilinear evaluation of the
collapsed table at the nonsingular coordinates. -/
private theorem foldRowS_collapse (cs : List F) :
    ∀ values : List F, values.length = 2 ^ cs.length →
      foldRowS values cs =
        ((nonsingular cs).map fun c ↦ 1 + c).prod *
          mleS (collapseTable cs values)
            ((nonsingular cs).map fun c ↦ (1 + c)⁻¹) := by
  induction cs with
  | nil =>
      intro values h
      have ht : values.length = 1 := by simpa using h
      obtain ⟨a, rfl⟩ : ∃ a, values = [a] := by
        cases values with
        | nil => simp at ht
        | cons a t => cases t with
          | nil => exact ⟨a, rfl⟩
          | cons b t => simp at ht
      simp [foldRowS, mleS, collapseTable, nonsingular]
  | cons c cs ih =>
      intro values h
      have hstep : foldRowS values (c :: cs) =
          foldRowS (foldLanesS c values) cs := rfl
      have hlen : (foldLanesS c values).length = 2 ^ cs.length := by
        rw [foldLanesS_length, h]; simp [pow_succ]
      by_cases hc : c = 1
      · subst hc
        have e1 : collapseTable (1 :: cs) values =
            collapseTable cs (foldLanesS 1 values) := by simp [collapseTable]
        have e2 : nonsingular (1 :: cs) = nonsingular cs := by
          simp [nonsingular]
        rw [hstep, ih _ hlen, e1, e2]
      · have e1 : collapseTable (c :: cs) values =
            interleave (collapseTable cs (evens values))
              (collapseTable cs (odds values)) := by simp [collapseTable, hc]
        have e2 : nonsingular (c :: cs) = c :: nonsingular cs := by
          simp [nonsingular, hc]
        have hev : (evens values).length = 2 ^ cs.length := by
          rw [evens_length, h]; simp [pow_succ]; omega
        have hod : (odds values).length = 2 ^ cs.length := by
          rw [odds_length, h]; simp [pow_succ]
        have hcoll_len : (collapseTable cs (evens values)).length =
            (collapseTable cs (odds values)).length := by
          rw [collapseTable_length cs _ hev, collapseTable_length cs _ hod]
        have hfp_len : (foldPairsS (1 + c)⁻¹
            (collapseTable (c :: cs) values)).length =
            2 ^ ((nonsingular cs).map fun c ↦ (1 + c)⁻¹).length := by
          rw [foldPairsS_length, collapseTable_length _ _ h, e2]
          simp [pow_succ]
        have hlen2 : ((foldPairsS (1 + c)⁻¹ values).map
            ((1 + c) * ·)).length = 2 ^ cs.length := by
          simp only [List.length_map, foldPairsS_length, h]
          simp [pow_succ]
        rw [hstep, foldLanesS_eq c hc, ih _ hlen2, collapseTable_map_mul,
          foldPairsS_eq_linComb, collapseTable_linComb _ _ cs _ _ hev hod,
          ← foldPairsS_interleave _ _ _ hcoll_len, ← e1,
          mleS_map_mul _ _ _ hfp_len, e2]
        simp only [List.map_cons, List.prod_cons]
        have emle : mleS (collapseTable (c :: cs) values)
            ((1 + c)⁻¹ :: (nonsingular cs).map fun c ↦ (1 + c)⁻¹) =
            mleS (foldPairsS (1 + c)⁻¹ (collapseTable (c :: cs) values))
              ((nonsingular cs).map fun c ↦ (1 + c)⁻¹) := rfl
        rw [emle]
        ring

private theorem interleave_evens_odds (t : List F) :
    interleave (evens t) (odds t) = t := by
  induction t using evens.induct with
  | case1 a b rest ih =>
      show interleave (a :: evens rest) (b :: odds rest) = a :: b :: rest
      rw [show interleave (a :: evens rest) (b :: odds rest) =
        a :: b :: interleave (evens rest) (odds rest) from rfl, ih]
  | case2 a => rfl
  | case3 => rfl

private theorem collapseTable_eq_self (cs : List F)
    (hc : ∀ c ∈ cs, c ≠ 1) :
    ∀ values : List F, values.length = 2 ^ cs.length →
      collapseTable cs values = values := by
  induction cs with
  | nil => intro values _; rfl
  | cons c cs ih =>
      intro values h
      have hc1 : c ≠ 1 := hc c (by simp)
      have hcs : ∀ c' ∈ cs, c' ≠ 1 := fun c' hc' ↦ hc c' (by simp [hc'])
      have hev : (evens values).length = 2 ^ cs.length := by
        rw [evens_length, h]; simp [pow_succ]; omega
      have hod : (odds values).length = 2 ^ cs.length := by
        rw [odds_length, h]; simp [pow_succ]
      have e1 : collapseTable (c :: cs) values =
          interleave (collapseTable cs (evens values))
            (collapseTable cs (odds values)) := by simp [collapseTable, hc1]
      rw [e1, ih hcs _ hev, ih hcs _ hod, interleave_evens_odds]

private theorem nonsingular_eq_self (cs : List F)
    (hc : ∀ c ∈ cs, c ≠ 1) : nonsingular cs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc1 : c ≠ 1 := hc c (by simp)
      have hcs : ∀ c' ∈ cs, c' ≠ 1 := fun c' hc' ↦ hc c' (by simp [hc'])
      simp [nonsingular, hc1, ih hcs]

private theorem sum_foldLanesS_one (t : List F) (ht : Even t.length) :
    (foldLanesS 1 t).sum = t.sum := by
  induction t using foldLanesS.induct with
  | case1 f g rest ih =>
      obtain ⟨n, hn⟩ := ht
      simp only [List.length_cons] at hn
      have hrest : Even rest.length := ⟨n - 1, by omega⟩
      simp only [foldLanesS, List.sum_cons, ih hrest]
      ring
  | case2 t h => cases t with
    | nil => rfl
    | cons a t => cases t with
      | nil =>
          obtain ⟨n, hn⟩ := ht
          simp at hn
          omega
      | cons b rest => exact (h a b rest rfl).elim

private theorem collapseTable_all_singular (cs : List F)
    (hc : ∀ c ∈ cs, c = 1) :
    ∀ values : List F, values.length = 2 ^ cs.length →
      collapseTable cs values = [values.sum] := by
  induction cs with
  | nil =>
      intro values h
      have ht : values.length = 1 := by simpa using h
      obtain ⟨a, rfl⟩ : ∃ a, values = [a] := by
        cases values with
        | nil => simp at ht
        | cons a t => cases t with
          | nil => exact ⟨a, rfl⟩
          | cons b t => simp at ht
      simp [collapseTable]
  | cons c cs ih =>
      intro values h
      have hc1 : c = 1 := hc c (by simp)
      have hcs : ∀ c' ∈ cs, c' = 1 := fun c' hc' ↦ hc c' (by simp [hc'])
      subst hc1
      have hlen : (foldLanesS 1 values).length = 2 ^ cs.length := by
        rw [foldLanesS_length, h]; simp [pow_succ]
      have e1 : collapseTable (1 :: cs) values =
          collapseTable cs (foldLanesS 1 values) := by simp [collapseTable]
      have heven : Even values.length :=
        ⟨2 ^ cs.length, by
          have h' : values.length = 2 ^ (cs.length + 1) := by
            simpa using h
          rw [h', pow_succ]; ring⟩
      rw [e1, ih hcs _ hlen, sum_foldLanesS_one values heven]

private theorem nonsingular_all_singular (cs : List F)
    (hc : ∀ c ∈ cs, c = 1) : nonsingular cs = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc1 : c = 1 := hc c (by simp)
      have hcs : ∀ c' ∈ cs, c' = 1 := fun c' hc' ↦ hc c' (by simp [hc'])
      subst hc1
      simp [nonsingular, ih hcs]

private theorem scale_ne_zero (cs : List F) :
    ((nonsingular cs).map fun c ↦ 1 + c).prod ≠ 0 := by
  induction cs with
  | nil => simp [nonsingular]
  | cons c cs ih =>
      by_cases hc : c = 1
      · subst hc
        have e2 : nonsingular (1 :: cs) = nonsingular cs := by
          simp [nonsingular]
        rw [e2]; exact ih
      · have e2 : nonsingular (c :: cs) = c :: nonsingular cs := by
          simp [nonsingular, hc]
        rw [e2]
        simp only [List.map_cons, List.prod_cons]
        exact mul_ne_zero (one_add_ne_zero hc) ih

private theorem nonsingular_length_add (cs : List F) :
    (nonsingular cs).length + singularCount cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      by_cases hc : c = 1
      · subst hc
        have e1 : nonsingular (1 :: cs) = nonsingular cs := by
          simp [nonsingular]
        have e2 : singularCount (1 :: cs) = singularCount cs + 1 := by
          simp [singularCount]
        rw [e1, e2]; simp; omega
      · have e1 : nonsingular (c :: cs) = c :: nonsingular cs := by
          simp [nonsingular, hc]
        have e2 : singularCount (c :: cs) = singularCount cs := by
          simp [singularCount, hc]
        rw [e1, e2]; simp; omega

end Generic

private theorem foldPairs_eq (r : E) : ∀ t : List E, foldPairs r t = foldPairsS r t
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      show (a * (1 + r) + b * r) :: foldPairs r rest =
        (a * (1 + r) + b * r) :: foldPairsS r rest
      rw [foldPairs_eq r rest]

private theorem mle_eq (values point : List E) :
    multilinearEval values point = mleS values point := by
  induction point generalizing values with
  | nil => rfl
  | cons r point ih =>
      have e1 : multilinearEval values (r :: point) =
          multilinearEval (foldPairs r values) point := rfl
      have e2 : mleS values (r :: point) = mleS (foldPairsS r values) point := rfl
      rw [e1, e2, foldPairs_eq, ih]

private theorem foldLanes_eq (x : K) (r : FoldRound) :
    ∀ t : List E, foldLanes x r t = foldLanesS (combiner x r) t
  | [] => rfl
  | [_] => rfl
  | f :: g :: rest => by
      show (g + combiner x r * f) :: foldLanes x r rest =
        (g + combiner x r * f) :: foldLanesS (combiner x r) rest
      rw [foldLanes_eq x r rest]

private theorem foldRow_eq (values : List E) (x : K) (rounds : List FoldRound) :
    foldRow values x rounds = foldRowS values (rounds.map (combiner x)) := by
  induction rounds generalizing values with
  | nil => rfl
  | cons r rounds ih =>
      have e1 : foldRow values x (r :: rounds) =
          foldRow (foldLanes x r values) x rounds := rfl
      have e2 : foldRowS values ((r :: rounds).map (combiner x)) =
          foldRowS (foldLanesS (combiner x r) values)
            (rounds.map (combiner x)) := rfl
      rw [e1, e2, foldLanes_eq, ih]

/-- Singular-collapse transport for the pinned WHIR row fold, with no
hypothesis on the combiners: the fold is always the scaled
multilinear evaluation of the table collapsed over the singular
coordinates, at the nonsingular coordinates only.  This is the exact
positive description on the singular locus where merged #2082 proves
no full-length scale/point representation exists, and it recovers
#2082's formula off the locus. -/
theorem result :
    ∀ (values : List E) (x : K) (rounds : List FoldRound),
      values.length = 2 ^ rounds.length →
      let cs := rounds.map (combiner x)
      (foldRow values x rounds =
          ((nonsingular cs).map fun c ↦ 1 + c).prod *
            multilinearEval (collapseTable cs values)
              ((nonsingular cs).map fun c ↦ (1 + c)⁻¹)) ∧
      ((collapseTable cs values).length =
          2 ^ (nonsingular cs).length ∧
        (nonsingular cs).length + singularCount cs = rounds.length ∧
        ((nonsingular cs).map fun c ↦ 1 + c).prod ≠ 0) ∧
      ((∀ r ∈ rounds, combiner x r = 1) →
        foldRow values x rounds = values.sum) ∧
      ((∀ r ∈ rounds, combiner x r ≠ 1) →
        collapseTable cs values = values ∧
        foldRow values x rounds =
          (rounds.map fun r ↦ 1 + combiner x r).prod *
            multilinearEval values
              (rounds.map fun r ↦ (1 + combiner x r)⁻¹)) ∧
      (∀ w : List E, w.length = 2 ^ rounds.length →
        collapseTable cs w = collapseTable cs values →
        foldRow w x rounds = foldRow values x rounds) := by
  have h2 : (2 : E) = 0 := by
    have h : algebraMap K E (2 : K) = (2 : E) := by
      rw [show (2 : K) = ((2 : ℕ) : K) by simp, map_natCast]
      simp
    rw [← h, CharTwo.two_eq_zero, map_zero]
  letI : CharP E 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  intro values x rounds hlen
  simp only []
  set cs := rounds.map (combiner x) with hcs
  have hcslen : cs.length = rounds.length := by simp [hcs]
  have hlen' : values.length = 2 ^ cs.length := by rw [hcslen]; exact hlen
  have hmain : foldRow values x rounds =
      ((nonsingular cs).map fun c ↦ 1 + c).prod *
        multilinearEval (collapseTable cs values)
          ((nonsingular cs).map fun c ↦ (1 + c)⁻¹) := by
    rw [foldRow_eq, mle_eq]
    exact foldRowS_collapse cs values hlen'
  refine ⟨hmain, ⟨collapseTable_length cs values hlen', ?_,
    scale_ne_zero cs⟩, ?_, ?_, ?_⟩
  · have h := nonsingular_length_add cs
    rw [hcslen] at h; exact h
  · intro hall
    have hall' : ∀ c ∈ cs, c = 1 := by
      intro c hc
      simp only [hcs, List.mem_map] at hc
      obtain ⟨r, hr, rfl⟩ := hc
      exact hall r hr
    rw [hmain, nonsingular_all_singular cs hall',
      collapseTable_all_singular cs hall' values hlen']
    simp [multilinearEval]
  · intro hnone
    have hnone' : ∀ c ∈ cs, c ≠ 1 := by
      intro c hc
      simp only [hcs, List.mem_map] at hc
      obtain ⟨r, hr, rfl⟩ := hc
      exact hnone r hr
    refine ⟨collapseTable_eq_self cs hnone' values hlen', ?_⟩
    rw [hmain, collapseTable_eq_self cs hnone' values hlen',
      nonsingular_eq_self cs hnone']
    congr 1
    · simp [hcs, List.map_map, Function.comp_def]
    · congr 1
      simp [hcs, List.map_map, Function.comp_def]
  · intro w hw hcoll
    have hw' : w.length = 2 ^ cs.length := by rw [hcslen]; exact hw
    have hwmain : foldRow w x rounds =
        ((nonsingular cs).map fun c ↦ 1 + c).prod *
          multilinearEval (collapseTable cs w)
            ((nonsingular cs).map fun c ↦ (1 + c)⁻¹) := by
      rw [foldRow_eq, mle_eq]
      exact foldRowS_collapse cs w hw'
    rw [hwmain, hmain, hcoll]

end Contribution

#print axioms Contribution.result
