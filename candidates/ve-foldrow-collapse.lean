import Statement.Verifier.Whir
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

set_option maxRecDepth 100000

open LeanVM.Parameters LeanVM.Protocol.Verifier

namespace Contribution

def cb (x : K) (r : FoldRound) : E := r.alpha + r.beta * ofK x

section Generic

variable {F : Type} [Field F] [CharP F 2]

def fp (r : F) : List F → List F
  | a :: b :: rest => (a * (1 + r) + b * r) :: fp r rest
  | _ => []

def mle (table point : List F) : F :=
  (point.foldl (fun cur r ↦ fp r cur) table).headD 0

def fl (c : F) : List F → List F
  | f :: g :: rest => (g + c * f) :: fl c rest
  | _ => []

def fr (values : List F) (cs : List F) : F :=
  (cs.foldl (fun vs c ↦ fl c vs) values).headD 0

def ev : List F → List F
  | a :: _ :: rest => a :: ev rest
  | [a] => [a]
  | [] => []

def od : List F → List F
  | _ :: b :: rest => b :: od rest
  | _ => []

def il : List F → List F → List F
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => a :: b :: il as bs

def lc (u v : F) (A B : List F) : List F :=
  List.zipWith (fun a b ↦ a * u + b * v) A B

private theorem linComb_cons (u v a b : F) (A B : List F) :
    lc u v (a :: A) (b :: B) = (a * u + b * v) :: lc u v A B := rfl

private theorem linComb_nil (u v : F) (B : List F) :
    lc u v [] B = [] := by cases B <;> rfl

open Classical in
noncomputable def ns : List F → List F
  | [] => []
  | c :: cs => if c = 1 then ns cs else c :: ns cs

open Classical in
noncomputable def sc : List F → ℕ
  | [] => 0
  | c :: cs => if c = 1 then sc cs + 1 else sc cs

open Classical in
noncomputable def ct : List F → List F → List F
  | [], values => values
  | c :: cs, values =>
      if c = 1 then ct cs (fl 1 values)
      else il (ct cs (ev values))
        (ct cs (od values))

private theorem addself (a : F) : a + a = 0 := by
  rw [← two_mul, CharTwo.two_eq_zero, zero_mul]

private theorem oanz {c : F} (hc : c ≠ 1) : (1 : F) + c ≠ 0 := by
  intro h
  apply hc
  have h2 := congrArg (· + 1) h
  simp only [zero_add] at h2
  have h3 : (1 + c) + 1 = c := by
    calc (1 + c) + 1 = c + (1 + 1) := by ring
    _ = c := by rw [addself]; simp
  rw [h3] at h2
  exact h2

private theorem foldPairsS_length (r : F) (t : List F) :
    (fp r t).length = t.length / 2 := by
  induction t using fp.induct with
  | case1 a b rest ih => simp [fp, ih]; omega
  | case2 t h => cases t with
    | nil => simp [fp]
    | cons a t => cases t with
      | nil => simp [fp]
      | cons b rest => exact (h a b rest rfl).elim

private theorem foldLanesS_length (c : F) (t : List F) :
    (fl c t).length = t.length / 2 := by
  induction t using fl.induct with
  | case1 f g rest ih => simp [fl, ih]; omega
  | case2 t h => cases t with
    | nil => simp [fl]
    | cons a t => cases t with
      | nil => simp [fl]
      | cons b rest => exact (h a b rest rfl).elim

private theorem evens_length (t : List F) :
    (ev t).length = (t.length + 1) / 2 := by
  induction t using ev.induct with
  | case1 a b rest ih => simp [ev, ih]; omega
  | case2 a => simp [ev]
  | case3 => simp [ev]

private theorem odds_length (t : List F) :
    (od t).length = t.length / 2 := by
  induction t using od.induct with
  | case1 a b rest ih => simp [od, ih]; omega
  | case2 t h => cases t with
    | nil => simp [od]
    | cons a t => cases t with
      | nil => simp [od]
      | cons b rest => exact (h a b rest rfl).elim

private theorem interleave_length {A B : List F} (h : A.length = B.length) :
    (il A B).length = A.length + B.length := by
  induction A generalizing B with
  | nil => cases B with
    | nil => simp [il]
    | cons b bs => simp at h
  | cons a as ih => cases B with
    | nil => simp at h
    | cons b bs =>
        have h' : as.length = bs.length := by simpa using h
        rw [show il (a :: as) (b :: bs) =
          a :: b :: il as bs from rfl]
        simp only [List.length_cons]
        rw [ih h']; omega

private theorem foldPairsS_map_mul (s r : F) (t : List F) :
    fp r (t.map (s * ·)) = (fp r t).map (s * ·) := by
  induction t using fp.induct with
  | case1 a b rest ih =>
      simp only [List.map_cons, fp, ih]
      congr 1
      ring
  | case2 t h => cases t with
    | nil => rfl
    | cons a t => cases t with
      | nil => rfl
      | cons b rest => exact (h a b rest rfl).elim

private theorem mleS_map_mul (s : F) (t point : List F)
    (h : t.length = 2 ^ point.length) :
    mle (t.map (s * ·)) point = s * mle t point := by
  induction point generalizing t with
  | nil =>
      have ht : t.length = 1 := by simpa using h
      obtain ⟨a, rfl⟩ : ∃ a, t = [a] := by
        cases t with
        | nil => simp at ht
        | cons a t => cases t with
          | nil => exact ⟨a, rfl⟩
          | cons b t => simp at ht
      simp [mle]
  | cons r point ih =>
      have hlen : (fp r t).length = 2 ^ point.length := by
        rw [foldPairsS_length, h]; simp [pow_succ]
      have e1 : mle (t.map (s * ·)) (r :: point) =
          mle (fp r (t.map (s * ·))) point := rfl
      have e2 : mle t (r :: point) = mle (fp r t) point := rfl
      rw [e1, e2, foldPairsS_map_mul, ih _ hlen]

private theorem foldLanesS_eq (c : F) (hc : c ≠ 1) (t : List F) :
    fl c t = (fp (1 + c)⁻¹ t).map ((1 + c) * ·) := by
  have h1 : (1 : F) + c ≠ 0 := oanz hc
  induction t using fl.induct with
  | case1 f g rest ih =>
      simp only [fl, fp, List.map_cons, ih]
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
    fp r t = lc (1 + r) r (ev t) (od t) := by
  induction t using fp.induct with
  | case1 a b rest ih =>
      simp only [fp, ev, od, linComb_cons]
      rw [ih]
  | case2 t h => cases t with
    | nil => rfl
    | cons a t => cases t with
      | nil => rfl
      | cons b rest => exact (h a b rest rfl).elim

private theorem foldPairsS_interleave (r : F) :
    ∀ A B : List F, A.length = B.length →
      fp r (il A B) = lc (1 + r) r A B
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      have h' : as.length = bs.length := by simpa using h
      show fp r (a :: b :: il as bs) = _
      simp only [fp, linComb_cons]
      rw [foldPairsS_interleave r as bs h']
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem foldLanesS_one_linComb (u v : F) :
    ∀ A B : List F, A.length = B.length →
      fl 1 (lc u v A B) =
        lc u v (fl 1 A) (fl 1 B)
  | a1 :: a2 :: A, b1 :: b2 :: B, h => by
      have h' : A.length = B.length := by
        simp only [List.length_cons] at h; omega
      simp only [linComb_cons, fl]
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
      ev (lc u v A B) = lc u v (ev A) (ev B)
  | a1 :: a2 :: A, b1 :: b2 :: B, h => by
      have h' : A.length = B.length := by
        simp only [List.length_cons] at h; omega
      simp only [linComb_cons, ev]
      rw [evens_linComb u v A B h']
  | [], [], _ => rfl
  | [a], [b], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

private theorem odds_linComb (u v : F) :
    ∀ A B : List F, A.length = B.length →
      od (lc u v A B) = lc u v (od A) (od B)
  | a1 :: a2 :: A, b1 :: b2 :: B, h => by
      have h' : A.length = B.length := by
        simp only [List.length_cons] at h; omega
      simp only [linComb_cons, od]
      rw [odds_linComb u v A B h']
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

private theorem interleave_linComb (u v : F) :
    ∀ A B C D : List F, A.length = B.length → C.length = D.length →
      il (lc u v A B) (lc u v C D) =
        lc u v (il A C) (il B D)
  | [], [], C, D, _, hCD => by
      cases C with
      | nil => cases D with
        | nil => rfl
        | cons d ds => simp at hCD
      | cons c cs => cases D with
        | nil => simp at hCD
        | cons d ds =>
            simp only [linComb_cons, linComb_nil, il]
  | a :: as, b :: bs, [], [], hAB, _ => by
      simp only [linComb_cons, linComb_nil, il]
  | a :: as, b :: bs, c :: cs, d :: ds, hAB, hCD => by
      simp only [linComb_cons, linComb_nil, il]
      rw [interleave_linComb u v as bs cs ds (by simpa using hAB)
        (by simpa using hCD)]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp at h

private theorem collapseTable_linComb (u v : F) (cs : List F) :
    ∀ A B : List F, A.length = 2 ^ cs.length → B.length = 2 ^ cs.length →
      ct cs (lc u v A B) =
        lc u v (ct cs A) (ct cs B) := by
  induction cs with
  | nil => intro A B _ _; rfl
  | cons c cs ih =>
      intro A B hA hB
      have hAB : A.length = B.length := by rw [hA, hB]
      by_cases hc : c = 1
      · subst hc
        have e : ∀ t : List F, ct (1 :: cs) t =
            ct cs (fl 1 t) := by
          intro t; simp [ct]
        rw [e, e, e, foldLanesS_one_linComb u v A B hAB]
        apply ih
        · rw [foldLanesS_length, hA]; simp [pow_succ]
        · rw [foldLanesS_length, hB]; simp [pow_succ]
      · have e : ∀ t : List F, ct (c :: cs) t =
            il (ct cs (ev t))
              (ct cs (od t)) := by
          intro t; simp [ct, hc]
        have hevA : (ev A).length = 2 ^ cs.length := by
          rw [evens_length, hA]; simp [pow_succ]; omega
        have hevB : (ev B).length = 2 ^ cs.length := by
          rw [evens_length, hB]; simp [pow_succ]; omega
        have hodA : (od A).length = 2 ^ cs.length := by
          rw [odds_length, hA]; simp [pow_succ]
        have hodB : (od B).length = 2 ^ cs.length := by
          rw [odds_length, hB]; simp [pow_succ]
        rw [e, e, e, evens_linComb u v A B hAB, odds_linComb u v A B hAB,
          ih _ _ hevA hevB, ih _ _ hodA hodB]
        apply interleave_linComb
        · rw [collapseTable_length_aux cs (ev A) hevA,
            collapseTable_length_aux cs (ev B) hevB]
        · rw [collapseTable_length_aux cs (od A) hodA,
            collapseTable_length_aux cs (od B) hodB]
where
  collapseTable_length_aux : ∀ (cs : List F) (t : List F),
      t.length = 2 ^ cs.length →
      (ct cs t).length = 2 ^ (ns cs).length := by
    intro cs
    induction cs with
    | nil => intro t ht; simpa [ct, ns] using ht
    | cons c cs ih =>
        intro t ht
        by_cases hc : c = 1
        · subst hc
          have hlen : (fl 1 t).length = 2 ^ cs.length := by
            rw [foldLanesS_length, ht]; simp [pow_succ]
          have e1 : ct (1 :: cs) t =
              ct cs (fl 1 t) := by simp [ct]
          have e2 : ns (1 :: cs) = ns cs := by
            simp [ns]
          rw [e1, e2]; exact ih _ hlen
        · have hev : (ev t).length = 2 ^ cs.length := by
            rw [evens_length, ht]; simp [pow_succ]; omega
          have hod : (od t).length = 2 ^ cs.length := by
            rw [odds_length, ht]; simp [pow_succ]
          have e1 : ct (c :: cs) t =
              il (ct cs (ev t))
                (ct cs (od t)) := by simp [ct, hc]
          have e2 : ns (c :: cs) = c :: ns cs := by
            simp [ns, hc]
          rw [e1, e2, interleave_length (by rw [ih _ hev, ih _ hod]),
            ih _ hev, ih _ hod]
          simp [pow_succ]; ring

private theorem collapseTable_length (cs : List F) (t : List F)
    (ht : t.length = 2 ^ cs.length) :
    (ct cs t).length = 2 ^ (ns cs).length :=
  collapseTable_linComb.collapseTable_length_aux cs t ht

private theorem evens_map (s : F) (t : List F) :
    ev (t.map (s * ·)) = (ev t).map (s * ·) := by
  induction t using ev.induct with
  | case1 a b rest ih => simp [ev, ih]
  | case2 a => simp [ev]
  | case3 => simp [ev]

private theorem odds_map (s : F) (t : List F) :
    od (t.map (s * ·)) = (od t).map (s * ·) := by
  induction t using od.induct with
  | case1 a b rest ih => simp [od, ih]
  | case2 t h => cases t with
    | nil => rfl
    | cons a t => cases t with
      | nil => rfl
      | cons b rest => exact (h a b rest rfl).elim

private theorem interleave_map (s : F) (A B : List F) :
    il (A.map (s * ·)) (B.map (s * ·)) =
      (il A B).map (s * ·) := by
  induction A generalizing B with
  | nil => cases B with
    | nil => rfl
    | cons b bs => simp [il]
  | cons a as ih => cases B with
    | nil => simp [il]
    | cons b bs =>
        simp only [List.map_cons]
        rw [show il (s * a :: as.map (s * ·))
            (s * b :: bs.map (s * ·)) =
          s * a :: s * b :: il (as.map (s * ·)) (bs.map (s * ·))
          from rfl, ih,
          show il (a :: as) (b :: bs) =
            a :: b :: il as bs from rfl]
        simp

private theorem foldLanesS_map_mul (s c : F) (t : List F) :
    fl c (t.map (s * ·)) = (fl c t).map (s * ·) := by
  induction t using fl.induct with
  | case1 f g rest ih =>
      simp only [List.map_cons, fl, ih]
      congr 1
      ring
  | case2 t h => cases t with
    | nil => rfl
    | cons a t => cases t with
      | nil => rfl
      | cons b rest => exact (h a b rest rfl).elim

private theorem collapseTable_map_mul (s : F) (cs : List F) (t : List F) :
    ct cs (t.map (s * ·)) = (ct cs t).map (s * ·) := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih =>
      by_cases hc : c = 1
      · subst hc
        have e : ∀ w : List F, ct (1 :: cs) w =
            ct cs (fl 1 w) := by
          intro w; simp [ct]
        rw [e, e, foldLanesS_map_mul, ih]
      · have e : ∀ w : List F, ct (c :: cs) w =
            il (ct cs (ev w))
              (ct cs (od w)) := by
          intro w; simp [ct, hc]
        rw [e, e, evens_map, odds_map, ih, ih, interleave_map]

private theorem foldRowS_collapse (cs : List F) :
    ∀ values : List F, values.length = 2 ^ cs.length →
      fr values cs =
        ((ns cs).map fun c ↦ 1 + c).prod *
          mle (ct cs values)
            ((ns cs).map fun c ↦ (1 + c)⁻¹) := by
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
      simp [fr, mle, ct, ns]
  | cons c cs ih =>
      intro values h
      have hstep : fr values (c :: cs) =
          fr (fl c values) cs := rfl
      have hlen : (fl c values).length = 2 ^ cs.length := by
        rw [foldLanesS_length, h]; simp [pow_succ]
      by_cases hc : c = 1
      · subst hc
        have e1 : ct (1 :: cs) values =
            ct cs (fl 1 values) := by simp [ct]
        have e2 : ns (1 :: cs) = ns cs := by
          simp [ns]
        rw [hstep, ih _ hlen, e1, e2]
      · have e1 : ct (c :: cs) values =
            il (ct cs (ev values))
              (ct cs (od values)) := by simp [ct, hc]
        have e2 : ns (c :: cs) = c :: ns cs := by
          simp [ns, hc]
        have hev : (ev values).length = 2 ^ cs.length := by
          rw [evens_length, h]; simp [pow_succ]; omega
        have hod : (od values).length = 2 ^ cs.length := by
          rw [odds_length, h]; simp [pow_succ]
        have hcoll_len : (ct cs (ev values)).length =
            (ct cs (od values)).length := by
          rw [collapseTable_length cs _ hev, collapseTable_length cs _ hod]
        have hfp_len : (fp (1 + c)⁻¹
            (ct (c :: cs) values)).length =
            2 ^ ((ns cs).map fun c ↦ (1 + c)⁻¹).length := by
          rw [foldPairsS_length, collapseTable_length _ _ h, e2]
          simp [pow_succ]
        have hlen2 : ((fp (1 + c)⁻¹ values).map
            ((1 + c) * ·)).length = 2 ^ cs.length := by
          simp only [List.length_map, foldPairsS_length, h]
          simp [pow_succ]
        rw [hstep, foldLanesS_eq c hc, ih _ hlen2, collapseTable_map_mul,
          foldPairsS_eq_linComb, collapseTable_linComb _ _ cs _ _ hev hod,
          ← foldPairsS_interleave _ _ _ hcoll_len, ← e1,
          mleS_map_mul _ _ _ hfp_len, e2]
        simp only [List.map_cons, List.prod_cons]
        have emle : mle (ct (c :: cs) values)
            ((1 + c)⁻¹ :: (ns cs).map fun c ↦ (1 + c)⁻¹) =
            mle (fp (1 + c)⁻¹ (ct (c :: cs) values))
              ((ns cs).map fun c ↦ (1 + c)⁻¹) := rfl
        rw [emle]
        ring

private theorem interleave_evens_odds (t : List F) :
    il (ev t) (od t) = t := by
  induction t using ev.induct with
  | case1 a b rest ih =>
      show il (a :: ev rest) (b :: od rest) = a :: b :: rest
      rw [show il (a :: ev rest) (b :: od rest) =
        a :: b :: il (ev rest) (od rest) from rfl, ih]
  | case2 a => rfl
  | case3 => rfl

private theorem collapseTable_eq_self (cs : List F)
    (hc : ∀ c ∈ cs, c ≠ 1) :
    ∀ values : List F, values.length = 2 ^ cs.length →
      ct cs values = values := by
  induction cs with
  | nil => intro values _; rfl
  | cons c cs ih =>
      intro values h
      have hc1 : c ≠ 1 := hc c (by simp)
      have hcs : ∀ c' ∈ cs, c' ≠ 1 := fun c' hc' ↦ hc c' (by simp [hc'])
      have hev : (ev values).length = 2 ^ cs.length := by
        rw [evens_length, h]; simp [pow_succ]; omega
      have hod : (od values).length = 2 ^ cs.length := by
        rw [odds_length, h]; simp [pow_succ]
      have e1 : ct (c :: cs) values =
          il (ct cs (ev values))
            (ct cs (od values)) := by simp [ct, hc1]
      rw [e1, ih hcs _ hev, ih hcs _ hod, interleave_evens_odds]

private theorem nonsingular_eq_self (cs : List F)
    (hc : ∀ c ∈ cs, c ≠ 1) : ns cs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc1 : c ≠ 1 := hc c (by simp)
      have hcs : ∀ c' ∈ cs, c' ≠ 1 := fun c' hc' ↦ hc c' (by simp [hc'])
      simp [ns, hc1, ih hcs]

private theorem sumfl1 (t : List F) (ht : Even t.length) :
    (fl 1 t).sum = t.sum := by
  induction t using fl.induct with
  | case1 f g rest ih =>
      obtain ⟨n, hn⟩ := ht
      simp only [List.length_cons] at hn
      have hrest : Even rest.length := ⟨n - 1, by omega⟩
      simp only [fl, List.sum_cons, ih hrest]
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
      ct cs values = [values.sum] := by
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
      simp [ct]
  | cons c cs ih =>
      intro values h
      have hc1 : c = 1 := hc c (by simp)
      have hcs : ∀ c' ∈ cs, c' = 1 := fun c' hc' ↦ hc c' (by simp [hc'])
      subst hc1
      have hlen : (fl 1 values).length = 2 ^ cs.length := by
        rw [foldLanesS_length, h]; simp [pow_succ]
      have e1 : ct (1 :: cs) values =
          ct cs (fl 1 values) := by simp [ct]
      have heven : Even values.length :=
        ⟨2 ^ cs.length, by
          have h' : values.length = 2 ^ (cs.length + 1) := by
            simpa using h
          rw [h', pow_succ]; ring⟩
      rw [e1, ih hcs _ hlen, sumfl1 values heven]

private theorem nonsingular_all_singular (cs : List F)
    (hc : ∀ c ∈ cs, c = 1) : ns cs = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc1 : c = 1 := hc c (by simp)
      have hcs : ∀ c' ∈ cs, c' = 1 := fun c' hc' ↦ hc c' (by simp [hc'])
      subst hc1
      simp [ns, ih hcs]

private theorem snz (cs : List F) :
    ((ns cs).map fun c ↦ 1 + c).prod ≠ 0 := by
  induction cs with
  | nil => simp [ns]
  | cons c cs ih =>
      by_cases hc : c = 1
      · subst hc
        have e2 : ns (1 :: cs) = ns cs := by
          simp [ns]
        rw [e2]; exact ih
      · have e2 : ns (c :: cs) = c :: ns cs := by
          simp [ns, hc]
        rw [e2]
        simp only [List.map_cons, List.prod_cons]
        exact mul_ne_zero (oanz hc) ih

private theorem nonsingular_length_add (cs : List F) :
    (ns cs).length + sc cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      by_cases hc : c = 1
      · subst hc
        have e1 : ns (1 :: cs) = ns cs := by
          simp [ns]
        have e2 : sc (1 :: cs) = sc cs + 1 := by
          simp [sc]
        rw [e1, e2]; simp; omega
      · have e1 : ns (c :: cs) = c :: ns cs := by
          simp [ns, hc]
        have e2 : sc (c :: cs) = sc cs := by
          simp [sc, hc]
        rw [e1, e2]; simp; omega

end Generic

private theorem fpeq (r : E) : ∀ t : List E, foldPairs r t = fp r t
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      show (a * (1 + r) + b * r) :: foldPairs r rest =
        (a * (1 + r) + b * r) :: fp r rest
      rw [fpeq r rest]

private theorem mleeq (values point : List E) :
    multilinearEval values point = mle values point := by
  induction point generalizing values with
  | nil => rfl
  | cons r point ih =>
      have e1 : multilinearEval values (r :: point) =
          multilinearEval (foldPairs r values) point := rfl
      have e2 : mle values (r :: point) = mle (fp r values) point := rfl
      rw [e1, e2, fpeq, ih]

private theorem fleq (x : K) (r : FoldRound) :
    ∀ t : List E, foldLanes x r t = fl (cb x r) t
  | [] => rfl
  | [_] => rfl
  | f :: g :: rest => by
      show (g + cb x r * f) :: foldLanes x r rest =
        (g + cb x r * f) :: fl (cb x r) rest
      rw [fleq x r rest]

private theorem freq (values : List E) (x : K) (rounds : List FoldRound) :
    foldRow values x rounds = fr values (rounds.map (cb x)) := by
  induction rounds generalizing values with
  | nil => rfl
  | cons r rounds ih =>
      have e1 : foldRow values x (r :: rounds) =
          foldRow (foldLanes x r values) x rounds := rfl
      have e2 : fr values ((r :: rounds).map (cb x)) =
          fr (fl (cb x r) values)
            (rounds.map (cb x)) := rfl
      rw [e1, e2, fleq, ih]

theorem result :
    ∀ (values : List E) (x : K) (rounds : List FoldRound),
      values.length = 2 ^ rounds.length →
      let cs := rounds.map (cb x)
      (foldRow values x rounds =
          ((ns cs).map fun c ↦ 1 + c).prod *
            multilinearEval (ct cs values)
              ((ns cs).map fun c ↦ (1 + c)⁻¹)) ∧
      ((ct cs values).length =
          2 ^ (ns cs).length ∧
        (ns cs).length + sc cs = rounds.length ∧
        ((ns cs).map fun c ↦ 1 + c).prod ≠ 0) ∧
      ((∀ r ∈ rounds, cb x r = 1) →
        foldRow values x rounds = values.sum) ∧
      ((∀ r ∈ rounds, cb x r ≠ 1) →
        ct cs values = values ∧
        foldRow values x rounds =
          (rounds.map fun r ↦ 1 + cb x r).prod *
            multilinearEval values
              (rounds.map fun r ↦ (1 + cb x r)⁻¹)) ∧
      (∀ w : List E, w.length = 2 ^ rounds.length →
        ct cs w = ct cs values →
        foldRow w x rounds = foldRow values x rounds) := by
  have h2 : (2 : E) = 0 := by
    have h : algebraMap K E (2 : K) = (2 : E) := by
      rw [show (2 : K) = ((2 : ℕ) : K) by simp, map_natCast]
      simp
    rw [← h, CharTwo.two_eq_zero, map_zero]
  letI : CharP E 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  intro values x rounds hlen
  simp only []
  set cs := rounds.map (cb x) with hcs
  have hcslen : cs.length = rounds.length := by simp [hcs]
  have hlen' : values.length = 2 ^ cs.length := by rw [hcslen]; exact hlen
  have hmain : foldRow values x rounds =
      ((ns cs).map fun c ↦ 1 + c).prod *
        multilinearEval (ct cs values)
          ((ns cs).map fun c ↦ (1 + c)⁻¹) := by
    rw [freq, mleeq]
    exact foldRowS_collapse cs values hlen'
  refine ⟨hmain, ⟨collapseTable_length cs values hlen', ?_,
    snz cs⟩, ?_, ?_, ?_⟩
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
        ((ns cs).map fun c ↦ 1 + c).prod *
          multilinearEval (ct cs w)
            ((ns cs).map fun c ↦ (1 + c)⁻¹) := by
      rw [freq, mleeq]
      exact foldRowS_collapse cs w hw'
    rw [hwmain, hmain, hcoll]

end Contribution

#print axioms Contribution.result
