import EthLib.Cryptography.Hash.Keccak
import EthLib.Cryptography.Hash.Keccak.State
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Contribution

abbrev St := Fin 5→Fin 5→Fin 64→Bool
abbrev W := St→Bool
abbrev Fam := Fin 5→Fin 5→Fin 64→W

def zz : St := fun _ _ _ => false
def ad (u v : St) : St := fun r x z => u r x z^^v r x z

def Af (f : W) := ∀ u v, f (fun a b c => u a b c^^v a b c) = (f u^^f v^^f (fun _ _ _ => false))

def D (f : W) (p u v : St) : Bool :=
  f p ^^ f (ad p u) ^^ f (ad p v) ^^ f (ad (ad p u) v)

def xs (k : Nat) (f : Nat → Bool) : Bool :=
  (List.range k).foldr (fun t acc => f t ^^ acc) false

theorem foldr_xor_init (l : List Nat) (f : Nat → Bool) (init : Bool) :
    l.foldr (fun t acc => f t ^^ acc) init =
      (l.foldr (fun t acc => f t ^^ acc) false ^^ init) := by
  induction l with
  | nil => cases init <;> rfl
  | cons t l ih =>
    simp only [List.foldr_cons, ih]
    cases f t <;> cases l.foldr (fun t acc => f t ^^ acc) false <;>
      cases init <;> rfl

theorem xs_succ (k : Nat) (f : Nat → Bool) :
    xs (k + 1) f = (xs k f ^^ f k) := by
  simp only [xs, List.range_succ, List.foldr_append, List.foldr_cons,
    List.foldr_nil]
  simp only [Bool.xor_false]
  exact foldr_xor_init _ _ _

theorem xs_false (k : Nat) : xs k (fun _ => false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [xs_succ, ih]; rfl

theorem xs_xor (k : Nat) (f h : Nat → Bool) :
    xs k (fun t => f t ^^ h t) = (xs k f ^^ xs k h) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xs_succ, xs_succ, xs_succ, ih]
    cases xs k f <;> cases xs k h <;> cases f k <;> cases h k <;> rfl

theorem xs_and (k : Nat) (a : Bool) (f : Nat → Bool) :
    xs k (fun t => a && f t) = (a && xs k f) := by
  induction k with
  | zero => cases a <;> rfl
  | succ k ih =>
    rw [xs_succ, xs_succ, ih]
    cases a <;> cases xs k f <;> cases f k <;> rfl

theorem xs_swap (a b : Nat) (F : Nat → Nat → Bool) :
    xs a (fun j => xs b (fun t => F t j)) =
      xs b (fun t => xs a (fun j => F t j)) := by
  induction a with
  | zero =>
    show xs 0 _ = xs b (fun t => xs 0 (fun j => F t j))
    simp only [xs, List.range_zero, List.foldr_nil]
    exact (xs_false b).symm
  | succ a ih =>
    rw [xs_succ, ih, ← xs_xor]
    congr 1
    funext t
    rw [xs_succ]

theorem xs_eq_false {k : Nat} {f : Nat → Bool}
    (h : ∀ s, s < k → f s = false) : xs k f = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xs_succ, ih (fun s hs => h s (by omega)), h k (by omega)]
    rfl

theorem xs_ind {k t : Nat} (ht : t < k) (L : Nat → Bool) :
    xs k (fun s => L s && decide (s = t)) = L t := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [xs_succ]
    by_cases h : t < k
    · rw [ih h]
      have : decide (k = t) = false := by simp [Ne.symm (Nat.ne_of_lt h)]
      rw [this]
      cases L t <;> cases L k <;> rfl
    · have htk : t = k := by omega
      subst htk
      have h1 : xs t (fun s => L s && decide (s = t)) = false := by
        apply xs_eq_false
        intro s hs
        simp [Nat.ne_of_lt hs]
      rw [h1]
      simp


theorem D_add (f h : W) (p u v : St) :
    D (fun x => f x ^^ h x) p u v = (D f p u v ^^ D h p u v) := by
  simp only [D]
  cases f p <;> cases f (ad p u) <;> cases f (ad p v) <;>
    cases f (ad (ad p u) v) <;> cases h p <;> cases h (ad p u) <;>
    cases h (ad p v) <;> cases h (ad (ad p u) v) <;> rfl

theorem D_aff {f : W} (hf : Af f) (p u v : St) :
    D f p u v = false := by
  have h1 : f (ad p u) = (f p ^^ f u ^^ f zz) := hf p u
  have h2 : f (ad p v) = (f p ^^ f v ^^ f zz) := hf p v
  have h3 : f (ad (ad p u) v) = (f (ad p u) ^^ f v ^^ f zz) := hf (ad p u) v
  simp only [D, h1, h2, h3]
  cases f p <;> cases f u <;> cases f v <;> cases f zz <;> rfl

def Dg {m : Nat} (g : Fin m → W) (j : Nat) (p u v : St) : Bool :=
  if h : j < m then D (g ⟨j, h⟩) p u v else false

theorem xs_indicator {m j : Nat} (hj : j < m) (h : Nat → Bool) :
    xs m (fun k => decide (k = j) && h k) = h j := by
  have := xs_ind hj h
  have heq : (fun k => decide (k = j) && h k) =
      (fun k => h k && decide (k = j)) := by
    funext k; cases decide (k = j) <;> cases h k <;> rfl
  rw [heq]; exact this

def bl : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bl k).map (fun l => false :: l) ++ (bl k).map (fun l => true :: l)

theorem bl_length (k : Nat) : (bl k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [bl, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem bl_mem_length {k : Nat} {l : List Bool} (h : l ∈ bl k) :
    l.length = k := by
  induction k generalizing l with
  | zero =>
    simp [bl] at h
    rw [h]; rfl
  | succ k ih =>
    simp only [bl, List.mem_append, List.mem_map] at h
    rcases h with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩ <;>
      simp [ih hl']

theorem bl_mem_of_length {k : Nat} {l : List Bool} (h : l.length = k) :
    l ∈ bl k := by
  induction k generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp h
    simp [bl, this]
  | succ k ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      have hl : l.length = k := by simpa using h
      have hmem := ih hl
      cases b <;> simp [bl, hmem]

theorem nodup_map_cons {b : Bool} {l : List (List Bool)} (h : l.Nodup) :
    (l.map (fun x => b :: x)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    exact h.1 (by rw [← (List.cons.inj hyx).2]; exact hy)

theorem bl_nodup (k : Nat) : (bl k).Nodup := by
  induction k with
  | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | succ k ih =>
    rw [bl, List.nodup_append]
    refine ⟨nodup_map_cons ih, nodup_map_cons ih, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, rfl⟩ := hb
    exact absurd (List.cons.inj hab).1 (by decide)

theorem xs_congr {k : Nat} {f h : Nat → Bool}
    (hh : ∀ s, s < k → f s = h s) : xs k f = xs k h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xs_succ, xs_succ, ih (fun s hs => hh s (by omega)),
      hh k (by omega)]


theorem dim_lower {N m : Nat} {g : Fin m → W} {f : Nat → W}
    {uu vv : Nat → St}
    (hout : ∀ s, s < N → ∃ c : Nat → Bool, ∀ t,
      D (f s) zz (uu t) (vv t) =
        xs m (fun j => c j && Dg g j zz (uu t) (vv t)))
    (hiso : ∀ s t, s < N → t < N →
      D (f s) zz (uu t) (vv t) = decide (s = t)) :
    N ≤ m := by
  by_cases hN : 0 < N
  ·
    have hex : ∀ s, ∃ c : Nat → Bool, s < N → ∀ t,
        D (f s) zz (uu t) (vv t) =
          xs m (fun j => c j && Dg g j zz (uu t) (vv t)) := by
      intro s
      by_cases hs : s < N
      · obtain ⟨c, hc⟩ := hout s hs
        exact ⟨c, fun _ => hc⟩
      · exact ⟨fun _ => false, fun h => absurd h hs⟩
    obtain ⟨cOut, hcOut⟩ : ∃ cOut : Nat → Nat → Bool, ∀ s, s < N → ∀ t,
        D (f s) (zz) (uu t) (vv t) =
          xs m (fun j => cOut s j &&
            Dg g j (zz) (uu t) (vv t)) :=
      ⟨fun s => Classical.choose (hex s),
        fun s hs => Classical.choose_spec (hex s) hs⟩
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : List Bool → List Bool, Φ = fun l =>
        (List.range (N)).map (fun t =>
          xs m (fun j => l.getD j false &&
            Dg g j (zz) (uu t) (vv t))) :=
      ⟨_, rfl⟩
    have hsub : bl (N) ⊆ (bl m).map Φ := by
      intro L hL
      have hlen : L.length = N := bl_mem_length hL
      obtain ⟨cl, hcl⟩ : ∃ cl : List Bool, cl = (List.range m).map (fun j =>
          xs (N) (fun s => L.getD s false && cOut s j)) := ⟨_, rfl⟩
      have hcl_mem : cl ∈ bl m := by
        apply bl_mem_of_length
        simp [hcl]
      refine List.mem_map.mpr ⟨cl, hcl_mem, ?_⟩
      apply List.ext_getElem
      · simp [hΦ, hlen]
      · intro t ht1 ht2
        have ht : t < N := by
          simpa [hΦ] using ht1
        have hget : (Φ cl)[t]'ht1 =
            xs m (fun j => cl.getD j false &&
              Dg g j (zz) (uu t) (vv t)) := by
          simp [hΦ, List.getElem_map, List.getElem_range]
        rw [hget]
        have hcl_get : ∀ j, j < m →
            cl.getD j false =
              xs (N) (fun s => L.getD s false && cOut s j) := by
          intro j hj
          simp [hcl, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hj]
        have step1 : xs m (fun j => cl.getD j false &&
              Dg g j (zz) (uu t) (vv t)) =
            xs m (fun j => xs (N) (fun s =>
              (L.getD s false && cOut s j) &&
                Dg g j (zz) (uu t) (vv t))) := by
          apply xs_congr
          intro j hj
          rw [hcl_get j hj]
          have heq : (fun s => (L.getD s false && cOut s j) &&
                Dg g j (zz) (uu t) (vv t)) =
              (fun s => Dg g j (zz) (uu t) (vv t) &&
                (L.getD s false && cOut s j)) := by
            funext s
            cases L.getD s false <;> cases cOut s j <;>
              cases Dg g j (zz) (uu t) (vv t) <;> rfl
          rw [heq, xs_and]
          cases Dg g j (zz) (uu t) (vv t) <;>
            cases xs (N) (fun s => L.getD s false && cOut s j) <;> rfl
        rw [step1, xs_swap]
        have step2 : xs (N) (fun s => xs m (fun j =>
              (L.getD s false && cOut s j) &&
                Dg g j (zz) (uu t) (vv t))) =
            xs (N) (fun s => L.getD s false &&
              D (f s) (zz) (uu t) (vv t)) := by
          apply xs_congr
          intro s hsN
          have heq : (fun j => (L.getD s false && cOut s j) &&
                Dg g j (zz) (uu t) (vv t)) =
              (fun j => L.getD s false &&
                (cOut s j && Dg g j (zz) (uu t) (vv t))) := by
            funext j
            cases L.getD s false <;> cases cOut s j <;>
              cases Dg g j (zz) (uu t) (vv t) <;> rfl
          rw [heq, xs_and, ← hcOut s hsN t]
        rw [step2]
        have step3 : xs (N) (fun s => L.getD s false &&
              D (f s) (zz) (uu t) (vv t)) =
            xs (N) (fun s => L.getD s false && decide (s = t)) := by
          apply xs_congr
          intro s hs
          rw [hiso s t hs ht]
        rw [step3, xs_ind ht]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2]
    have hcard := List.Nodup.length_le_of_subset (bl_nodup (N)) hsub
    rw [bl_length, List.length_map, bl_length] at hcard
    by_cases hlt : m < N
    · have h2 : 2 ^ m < 2 ^ (N) :=
        Nat.pow_lt_pow_right (by decide) hlt
      omega
    · omega
  · have : N = 0 := by omega
    omega



abbrev Pos := Fin 5×Fin 5×Fin 64

def r (s : St) (p : Pos) := s p.1 p.2.1 p.2.2

def rh (x y : Fin 5) := (0xe22751be1567773d3eb1be0ad2ac052a43900 / 64 ^ (5*x.val+y.val)) % 64

theorem rho_lt (x y : Fin 5) : rh x y < 64 := by
  have h : ∀ a b : Fin 5, rh a b < 64 := by decide
  exact h x y

theorem rho_eq_zero {x y : Fin 5} (h : rh x y = 0) : x = 0 ∧ y = 0 := by
  have h' : ∀ a b : Fin 5, rh a b = 0 → a = 0 ∧ b = 0 := by decide
  exact h' x y h

def T (p : Pos) : Pos := (Fin.ofNat 5 p.2.1.val, Fin.ofNat 5 (2 * p.1.val + 3 * p.2.1.val), Fin.ofNat 64 (p.2.2.val + rh p.1 p.2.1))

def R (q : Pos) : Pos :=
  (q.1 + q.2.1 + q.2.1 + q.2.1, q.1,
   q.2.2 + ⟨(64 - rh (q.1 + q.2.1 + q.2.1 + q.2.1) q.1) % 64,
     Nat.mod_lt _ (by decide)⟩)

theorem RT (p : Pos) : R (T p) = p := by
  obtain ⟨x, y, z⟩ := p
  have hr := rho_lt x y
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  have eT : T (x, y, z) =
      (y, 2 * x + 3 * y, Fin.ofNat 64 (z.val + rh x y)) := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> apply Fin.ext <;>
      simp only [T, Fin.val_add, Fin.val_mul, Fin.ofNat_eq_cast,
        Fin.val_natCast] <;> omega
  rw [eT]
  have hxx : (y + (2 * x + 3 * y) + (2 * x + 3 * y) +
      (2 * x + 3 * y) : Fin 5) = x := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_mul]
    omega
  refine Prod.ext hxx (Prod.ext rfl ?_)
  show Fin.ofNat 64 (z.val + rh x y) +
      ⟨(64 - rh (y + (2 * x + 3 * y) + (2 * x + 3 * y) +
        (2 * x + 3 * y)) y) % 64, Nat.mod_lt _ (by decide)⟩ = z
  rw [hxx]
  apply Fin.ext
  simp only [Fin.val_add, Fin.ofNat_eq_cast, Fin.val_natCast]
  omega

theorem T_inj {p q : Pos} (h : T p = T q) : p = q := by
  have := congrArg R h
  rwa [RT, RT] at this

def of (P A B : Pos) : W := fun s => r s P^^!(r s A)&&r s B

def cs (x y : Fin 5) (z : Fin 64) := of (x, y, z) (x+1, y, z) (x+2, y, z)

theorem D_outF (P A B : Pos) (p u v : St) :
    D (of P A B) p u v =
      ((r u A && r v B) ^^ (r v A && r u B)) := by
  simp only [D, of, ad, r]
  cases p P.1 P.2.1 P.2.2 <;> cases p A.1 A.2.1 A.2.2 <;>
    cases p B.1 B.2.1 B.2.2 <;>
    cases u P.1 P.2.1 P.2.2 <;> cases u A.1 A.2.1 A.2.2 <;>
    cases u B.1 B.2.1 B.2.2 <;>
    cases v P.1 P.2.1 P.2.2 <;> cases v A.1 A.2.1 A.2.2 <;>
    cases v B.1 B.2.1 B.2.2 <;> rfl

def e (C : Pos) : St := fun x y z => decide ((x, y, z) = C)

theorem rd_e (C A : Pos) : r (e C) A = decide (A = C) := by
  obtain ⟨a, b, c⟩ := A
  simp only [r, e, eq_comm]

def xOf (s : Nat) : Fin 5 := ⟨(s / 320) % 5, Nat.mod_lt _ (by decide)⟩
def yOf (s : Nat) : Fin 5 := ⟨(s / 64) % 5, Nat.mod_lt _ (by decide)⟩
def zOf (s : Nat) : Fin 64 := ⟨s % 64, Nat.mod_lt _ (by decide)⟩

def oxOf (t : Nat) : Fin 5 :=
  ⟨((t / 64) % 24 + 1) / 5, by
    have h := Nat.mod_lt (t / 64) (show 0 < 24 by decide); omega⟩
def oyOf (t : Nat) : Fin 5 := ⟨((t / 64) % 24 + 1) % 5, Nat.mod_lt _ (by decide)⟩
def ozOf (t : Nat) : Fin 64 := ⟨t % 64, Nat.mod_lt _ (by decide)⟩

def opos (t : Nat) : Pos := (oxOf t, oyOf t, ozOf t)

theorem std_index {s : Nat} (hs : s < 1600) :
    s = 320 * (xOf s).val + 64 * (yOf s).val + (zOf s).val := by
  simp only [xOf, yOf, zOf]
  omega

theorem orb_index {t : Nat} (ht : t < 1536) :
    t = 64 * (5 * (oxOf t).val + (oyOf t).val - 1) + (ozOf t).val ∧
    1 ≤ 5 * (oxOf t).val + (oyOf t).val := by
  simp only [oxOf, oyOf, ozOf]
  omega

theorem std_decode (x y : Fin 5) (z : Fin 64) :
    xOf (320 * x.val + 64 * y.val + z.val) = x ∧
    yOf (320 * x.val + 64 * y.val + z.val) = y ∧
    zOf (320 * x.val + 64 * y.val + z.val) = z := by
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  refine ⟨?_, ?_, ?_⟩ <;> apply Fin.ext <;>
    simp only [xOf, yOf, zOf] <;> omega

theorem orb_decode {x y : Fin 5} (z : Fin 64)
    (h1 : 1 ≤ 5 * x.val + y.val) (h2 : 5 * x.val + y.val ≤ 24) :
    oxOf (64 * (5 * x.val + y.val - 1) + z.val) = x ∧
    oyOf (64 * (5 * x.val + y.val - 1) + z.val) = y ∧
    ozOf (64 * (5 * x.val + y.val - 1) + z.val) = z := by
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  refine ⟨?_, ?_, ?_⟩ <;> apply Fin.ext <;>
    simp only [oxOf, oyOf, ozOf] <;> omega

theorem fin5_add_eq {a b c d : Fin 5} (h : a + c = b + d) :
    (a.val + c.val) % 5 = (b.val + d.val) % 5 := by
  have := congrArg Fin.val h
  simpa only [Fin.val_add] using this

theorem std_pair_key {x y x' y' : Fin 5} {z z' : Fin 64} :
    (((x + 1, y, z) : Pos) = (x' + 1, y', z') ∧
      ((x + 2, y, z) : Pos) = (x' + 2, y', z')) ∨
    (((x + 1, y, z) : Pos) = (x' + 2, y', z') ∧
      ((x + 2, y, z) : Pos) = (x' + 1, y', z')) ↔
    x = x' ∧ y = y' ∧ z = z' := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hx : x = x' := by
        have h1' : x + 1 = x' + 1 := congrArg Prod.fst h1
        have h := fin5_add_eq h1'
        have h3 := x.isLt; have h4 := x'.isLt
        apply Fin.ext; omega
      exact ⟨hx, congrArg (fun p : Pos => p.2.1) h1,
        congrArg (fun p : Pos => p.2.2) h1⟩
    · exfalso
      have h1' : x + 1 = x' + 2 := congrArg Prod.fst h1
      have h2' : x + 2 = x' + 1 := congrArg Prod.fst h2
      have ha := fin5_add_eq h1'
      have hb := fin5_add_eq h2'
      have h3 := x.isLt; have h4 := x'.isLt
      omega
  · rintro ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩

theorem lane_ne_of_orb {t : Nat} (ht : t < 1536) :
    ¬ ((oxOf t) = 0 ∧ (oyOf t) = 0) := by
  intro h
  have h2 := (orb_index ht).2
  rw [h.1, h.2] at h2
  simp at h2

theorem aff_coord (P : Pos) : Af (fun s : St => r s P) := by
  intro u v
  simp only [r]
  cases u P.1 P.2.1 P.2.2 <;> cases v P.1 P.2.1 P.2.2 <;> rfl

theorem aff_not {f : W} (hf : Af f) : Af (fun s => !(f s)) := by
  intro u v
  show (!(f (fun a b c => u a b c ^^ v a b c))) =
    (!(f u) ^^ !(f v) ^^ !(f (fun _ _ _ => false)))
  rw [hf u v]
  cases f u <;> cases f v <;> cases f (fun _ _ _ => false) <;> rfl


/-- Orbit-chi family at iterate step `k`: bit `p` reads
`s p xor ((not s (T^k p)) and s (T^(2k) p))`. -/
def coK (k : Nat) : Fam :=
  fun x y z => of (x, y, z) (T^[k] (x, y, z)) (T^[2 * k] (x, y, z))

/-- `f` is an affine function xor a combination of the gates `g j`
with `s j` holding: the readout model with free affine operations. -/
def Span {m : Nat} (g : Fin m → W) (s : Fin m → Prop) (f : W) : Prop :=
  ∃ c : Nat → Bool, ∃ a : W, Af a ∧
    (∀ j (h : j < m), c j = true → s ⟨j, h⟩) ∧
    f = (fun x => a x ^^ (List.range m).foldr
      (fun j acc => (c j && (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc)
      false)

/-- XOR-AND circuit with `m` gates computing family `F`: each gate is
the AND of two affine combinations of inputs and earlier gates. -/
def Cp1 (F : Fam) (m : Nat) : Prop :=
  ∃ g : Fin m → W,
    (∀ j, ∃ u v, g j = (fun s => u s && v s) ∧
      Span g (fun i => i.val < j.val) u ∧
      Span g (fun i => i.val < j.val) v) ∧
    (∀ x y z, Span g (fun _ => True) (F x y z))

/-- XOR-AND circuit with `m` gates computing families `F` and `H`
jointly, with arbitrary sharing. -/
def Cp (F H : Fam) (m : Nat) : Prop :=
  ∃ g : Fin m → W,
    (∀ j, ∃ u v, g j = (fun s => u s && v s) ∧
      Span g (fun i => i.val < j.val) u ∧
      Span g (fun i => i.val < j.val) v) ∧
    (∀ x y z, Span g (fun _ => True) (F x y z)) ∧
    (∀ x y z, Span g (fun _ => True) (H x y z))

/-- Output span without support restriction. -/
def SpanO {m : Nat} (g : Fin m → W) (f : W) : Prop :=
  ∃ c : Nat → Bool, ∃ a : W, Af a ∧
    f = (fun x => a x ^^ (List.range m).foldr
      (fun j acc => (c j && (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false)

theorem Span.toSpanO {m : Nat} {g : Fin m → W} {s : Fin m → Prop}
    {f : W} (hf : Span g s f) : SpanO g f := by
  obtain ⟨c, a, ha, -, hf⟩ := hf
  exact ⟨c, a, ha, hf⟩

theorem SpanO.toSpan {m : Nat} {g : Fin m → W} {f : W}
    (hf : SpanO g f) : Span g (fun _ => True) f := by
  obtain ⟨c, a, ha, hf⟩ := hf
  exact ⟨c, a, ha, fun j _ _ => trivial, hf⟩

theorem af_false : Af (fun _ => false) := fun u v => rfl

theorem aff_xor {f h : W} (hf : Af f) (hh : Af h) :
    Af (fun x => f x ^^ h x) := by
  intro u v
  show (f (fun a b c => u a b c ^^ v a b c) ^^
      h (fun a b c => u a b c ^^ v a b c)) =
    ((f u ^^ h u) ^^ (f v ^^ h v) ^^ (f (fun _ _ _ => false) ^^
      h (fun _ _ _ => false)))
  rw [hf u v, hh u v]
  cases f u <;> cases f v <;> cases f (fun _ _ _ => false) <;>
    cases h u <;> cases h v <;> cases h (fun _ _ _ => false) <;> rfl

theorem Span_aff {m : Nat} {g : Fin m → W} {s : Fin m → Prop} {f : W}
    (hf : Af f) : Span g s f := by
  refine ⟨fun _ => false, f, hf, fun j h hj => by simp at hj, ?_⟩
  funext x
  have hfold : (List.range m).foldr
      (fun j acc => ((fun _ => false) j &&
        (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false = false :=
    xs_false m
  rw [hfold]
  cases f x <;> rfl

theorem Span_gate {m : Nat} {g : Fin m → W} {s : Fin m → Prop}
    {t : Nat} (ht : t < m) (hs : s ⟨t, ht⟩) : Span g s (g ⟨t, ht⟩) := by
  refine ⟨fun j => decide (j = t), fun _ => false, af_false, ?_, ?_⟩
  · intro j hj hc
    have hjt : j = t := of_decide_eq_true hc
    subst hjt
    exact hs
  · funext x
    show g ⟨t, ht⟩ x = ((fun _ => false) x ^^ xs m
      (fun j => decide (j = t) &&
        (if h : j < m then g ⟨j, h⟩ x else false)))
    rw [xs_indicator ht, dif_pos ht]
    cases g ⟨t, ht⟩ x <;> rfl

theorem Span_add {m : Nat} {g : Fin m → W} {s : Fin m → Prop}
    {f h : W} (hf : Span g s f) (hh : Span g s h) :
    Span g s (fun x => f x ^^ h x) := by
  obtain ⟨c1, a1, ha1, hs1, rfl⟩ := hf
  obtain ⟨c2, a2, ha2, hs2, rfl⟩ := hh
  refine ⟨fun j => c1 j ^^ c2 j, fun x => a1 x ^^ a2 x, aff_xor ha1 ha2,
    ?_, ?_⟩
  · intro j hj hc
    cases h1 : c1 j <;> cases h2 : c2 j <;> simp [h1, h2] at hc
    · exact hs2 j hj h2
    · exact hs1 j hj h1
  · funext x
    have hfold : (List.range m).foldr
        (fun j acc => ((fun j => c1 j ^^ c2 j) j &&
          (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false =
        ((List.range m).foldr
          (fun j acc => (c1 j &&
            (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false ^^
        (List.range m).foldr
          (fun j acc => (c2 j &&
            (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false) := by
      have h1 : xs m (fun j => (c1 j ^^ c2 j) &&
            (if h : j < m then g ⟨j, h⟩ x else false)) =
          (xs m (fun j => c1 j &&
              (if h : j < m then g ⟨j, h⟩ x else false)) ^^
            xs m (fun j => c2 j &&
              (if h : j < m then g ⟨j, h⟩ x else false))) := by
        rw [← xs_xor]
        apply xs_congr
        intro j _
        cases c1 j <;> cases c2 j <;>
          cases (if h : j < m then g ⟨j, h⟩ x else false) <;> rfl
      exact h1
    rw [hfold]
    show ((a1 x ^^ (List.range m).foldr
        (fun j acc => (c1 j &&
          (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false) ^^
      (a2 x ^^ (List.range m).foldr
        (fun j acc => (c2 j &&
          (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false)) =
      ((a1 x ^^ a2 x) ^^ ((List.range m).foldr
        (fun j acc => (c1 j &&
          (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false ^^
        (List.range m).foldr
        (fun j acc => (c2 j &&
          (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false))
    cases a1 x <;> cases a2 x <;>
      cases (List.range m).foldr
        (fun j acc => (c1 j &&
          (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false <;>
      cases (List.range m).foldr
        (fun j acc => (c2 j &&
          (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false <;> rfl

theorem D_foldr {m : Nat} (g : Fin m → W) (c : Nat → Bool)
    (l : List Nat) (u v : St) :
    D (fun x => l.foldr
        (fun j acc => (c j &&
          (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false)
        zz u v =
      l.foldr (fun j acc => (c j && Dg g j zz u v) ^^ acc) false := by
  induction l with
  | nil => simp [D]
  | cons j l ih =>
    simp only [List.foldr_cons]
    show D (fun x => (fun x => c j &&
            (if h : j < m then g ⟨j, h⟩ x else false)) x ^^
          (fun x => l.foldr
            (fun j acc => (c j &&
              (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false) x)
        zz u v = _
    rw [D_add, ih]
    congr 1
    cases hc : c j with
    | false => simp [D, hc]
    | true =>
      by_cases hj : j < m
      · show D (fun x => (if h : j < m then g ⟨j, h⟩ x else false)) zz u v =
          (true && Dg g j zz u v)
        simp only [dif_pos hj]
        simp [Dg, hj]
      · show D (fun x => (if h : j < m then g ⟨j, h⟩ x else false)) zz u v =
          (true && Dg g j zz u v)
        simp only [dif_neg hj]
        simp [D, Dg, hj]

theorem Span_D {m : Nat} {g : Fin m → W} {s : Fin m → Prop} {f : W}
    (hf : Span g s f) :
    ∃ c : Nat → Bool, ∀ u v,
      D f zz u v = xs m (fun j => c j && Dg g j zz u v) := by
  obtain ⟨c, a, ha, -, rfl⟩ := hf
  refine ⟨c, fun u v => ?_⟩
  show D (fun x => a x ^^ (List.range m).foldr
      (fun j acc => (c j &&
        (if h : j < m then g ⟨j, h⟩ x else false)) ^^ acc) false) zz u v = _
  rw [D_add, D_aff ha, D_foldr]
  show (false ^^ (List.range m).foldr
      (fun j acc => (c j && Dg g j zz u v) ^^ acc) false) =
    (List.range m).foldr
      (fun j acc => (c j && Dg g j zz u v) ^^ acc) false
  cases (List.range m).foldr
      (fun j acc => (c j && Dg g j zz u v) ^^ acc) false <;> rfl

theorem gate_spec_gen {m : Nat} (g : Fin m → W) (P Q : Nat → Pos)
    (N : Nat)
    (hg : ∀ j, g j = if j.val < N then
      (fun s => !(r s (P j.val)) && r s (Q j.val)) else fun _ => false) :
    ∀ j, ∃ u v, g j = (fun s => u s && v s) ∧
      Span g (fun i => i.val < j.val) u ∧
      Span g (fun i => i.val < j.val) v := by
  intro j
  rw [hg j]
  by_cases hj : j.val < N
  · rw [if_pos hj]
    exact ⟨fun s => !(r s (P j.val)), fun s => r s (Q j.val), rfl,
      Span_aff (aff_not (aff_coord _)), Span_aff (aff_coord _)⟩
  · rw [if_neg hj]
    exact ⟨fun _ => false, fun _ => false, by funext s; rfl,
      Span_aff af_false, Span_aff af_false⟩

theorem span_out {m : Nat} {g : Fin m → W} {t : Nat} (ht : t < m)
    (P Q R : Pos)
    (hgate : g ⟨t, ht⟩ = (fun s => !(r s P) && r s Q)) :
    Span g (fun _ => True) (of R P Q) := by
  have heq : of R P Q = (fun s => r s R ^^ g ⟨t, ht⟩ s) := by
    funext s
    rw [hgate]
    rfl
  rw [heq]
  exact Span_add (Span_aff (aff_coord R)) (Span_gate ht trivial)

theorem span_out_aff {m : Nat} {g : Fin m → W} {t : Nat} (ht : t < m)
    {a : W} (ha : Af a) :
    Span g (fun _ => True) (fun s => a s ^^ g ⟨t, ht⟩ s) :=
  Span_add (Span_aff ha) (Span_gate ht trivial)

/-- Lane map of rho-pi: `(x, y) ↦ (y, 2x + 3y)`. -/
def L (p : Fin 5 × Fin 5) : Fin 5 × Fin 5 := (p.2, 2 * p.1 + 3 * p.2)

/-- Accumulated rho rotation offset along `k` rho-pi steps from lane
`(x, y)`. -/
def sh : Nat → Fin 5 → Fin 5 → Nat
  | 0, _, _ => 0
  | k + 1, x, y => sh k x y + rh (L^[k] (x, y)).1 (L^[k] (x, y)).2

theorem Tk_eq (k : Nat) (x y : Fin 5) (z : Fin 64) :
    T^[k] (x, y, z) =
      ((L^[k] (x, y)).1, (L^[k] (x, y)).2,
        z + ⟨sh k x y % 64, Nat.mod_lt _ (by decide)⟩) := by
  induction k with
  | zero =>
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    apply Fin.ext
    simp [sh]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hL : L^[k + 1] (x, y) = L (L^[k] (x, y)) :=
      Function.iterate_succ_apply' L k (x, y)
    apply Prod.ext
    · show Fin.ofNat 5 (L^[k] (x, y)).2.val = (L^[k + 1] (x, y)).1
      rw [hL]
      apply Fin.ext
      simp only [L, Fin.ofNat_eq_cast, Fin.val_natCast]
      have h2 := (L^[k] (x, y)).2.isLt
      omega
    · apply Prod.ext
      · show Fin.ofNat 5 (2 * (L^[k] (x, y)).1.val +
            3 * (L^[k] (x, y)).2.val) = (L^[k + 1] (x, y)).2
        rw [hL]
        apply Fin.ext
        simp only [L, Fin.val_add, Fin.val_mul, Fin.ofNat_eq_cast, Fin.val_natCast]
        have h1 := (L^[k] (x, y)).1.isLt
        have h2 := (L^[k] (x, y)).2.isLt
        omega
      · show Fin.ofNat 64 ((z + ⟨sh k x y % 64,
              Nat.mod_lt _ (by decide)⟩).val +
            rh (L^[k] (x, y)).1 (L^[k] (x, y)).2) =
          z + ⟨sh (k + 1) x y % 64, Nat.mod_lt _ (by decide)⟩
        apply Fin.ext
        simp only [Fin.val_add, Fin.ofNat_eq_cast, Fin.val_natCast, sh]
        have hr := rho_lt (L^[k] (x, y)).1 (L^[k] (x, y)).2
        have hz := z.isLt
        omega

theorem L24 (x y : Fin 5) : L^[24] (x, y) = (x, y) := by
  have h : ∀ a b : Fin 5, L^[24] (a, b) = (a, b) := by decide
  exact h x y

theorem sh24 (x y : Fin 5) :
    (x = 0 ∧ y = 0 → sh 24 x y = 0) ∧
    (¬ (x = 0 ∧ y = 0) → sh 24 x y = 680) := by
  have h : ∀ a b : Fin 5,
      (a = 0 ∧ b = 0 → sh 24 a b = 0) ∧
      (¬ (a = 0 ∧ b = 0) → sh 24 a b = 680) := by decide
  exact h x y

theorem lane_fixed_r (x y : Fin 5) (r : Fin 24)
    (h : L^[r.val] (x, y) = (x, y)) : x = 0 ∧ y = 0 ∨ r = 0 := by
  have hd : ∀ a b : Fin 5, ∀ s : Fin 24,
      L^[s.val] (a, b) = (a, b) → a = 0 ∧ b = 0 ∨ s = 0 := by decide
  exact hd x y r h

theorem sh_add (a b : Nat) (x y : Fin 5) :
    sh (a + b) x y =
      sh a x y + sh b (L^[a] (x, y)).1 (L^[a] (x, y)).2 := by
  induction b with
  | zero => simp [sh]
  | succ b ih =>
    have e1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [e1]
    show sh (a + b) x y + rh (L^[a + b] (x, y)).1 (L^[a + b] (x, y)).2 =
      sh a x y + (sh b (L^[a] (x, y)).1 (L^[a] (x, y)).2 +
        rh (L^[b] ((L^[a] (x, y)).1, (L^[a] (x, y)).2)).1
          (L^[b] ((L^[a] (x, y)).1, (L^[a] (x, y)).2)).2)
    have e2 : L^[a + b] (x, y) =
        L^[b] ((L^[a] (x, y)).1, (L^[a] (x, y)).2) := by
      rw [Nat.add_comm a b, Function.iterate_add_apply]
    rw [ih, e2]
    omega

theorem L24_mul (q : Nat) (x y : Fin 5) : L^[24 * q] (x, y) = (x, y) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have e : 24 * (q + 1) = 24 + 24 * q := by ring
    rw [e, Function.iterate_add_apply, ih, L24]

theorem sh_24_mul (q : Nat) {x y : Fin 5} (h : ¬ (x = 0 ∧ y = 0)) :
    sh (24 * q) x y = 680 * q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have e : 24 * (q + 1) = 24 * q + 24 := by ring
    rw [e, sh_add, ih, L24_mul, (sh24 x y).2 h]
    ring

theorem sh_24_mul_zero (q : Nat) {x y : Fin 5} (h : x = 0 ∧ y = 0) :
    sh (24 * q) x y = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have e : 24 * (q + 1) = 24 * q + 24 := by ring
    rw [e, sh_add, ih, L24_mul, (sh24 x y).1 h]

theorem Tk_id_of_dvd192 {k : Nat} (hk : ∃ q, k = 192 * q) (p : Pos) :
    T^[k] p = p := by
  obtain ⟨q, rfl⟩ := hk
  obtain ⟨x, y, z⟩ := p
  have e : 192 * q = 24 * (8 * q) := by ring
  rw [e, Tk_eq, L24_mul]
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  show z + ⟨sh (24 * (8 * q)) x y % 64, Nat.mod_lt _ (by decide)⟩ = z
  by_cases hxy : x = 0 ∧ y = 0
  · rw [sh_24_mul_zero _ hxy]
    apply Fin.ext
    simp
  · rw [sh_24_mul _ hxy]
    apply Fin.ext
    simp only [Fin.val_add]
    have hz := z.isLt
    omega

theorem Tk_eq_self_imp {k : Nat} {p : Pos}
    (hp : ¬ (p.1 = 0 ∧ p.2.1 = 0)) (h : T^[k] p = p) :
    ∃ q, k = 192 * q := by
  obtain ⟨x, y, z⟩ := p
  rw [Tk_eq] at h
  have hlane : L^[k] (x, y) = (x, y) :=
    Prod.ext (congrArg (fun q : Pos => q.1) h)
      (congrArg (fun q : Pos => q.2.1) h)
  have hz : z + ⟨sh k x y % 64, Nat.mod_lt _ (by decide)⟩ = z :=
    congrArg (fun q : Pos => q.2.2) h
  have hkmod : k % 24 = 0 := by
    have e : k = k % 24 + 24 * (k / 24) := by omega
    have h2 : L^[k % 24] (x, y) = (x, y) := by
      have : L^[k] (x, y) = L^[k % 24] (x, y) := by
        conv_lhs => rw [e]
        rw [Function.iterate_add_apply, L24_mul]
      rw [this] at hlane
      exact hlane
    rcases lane_fixed_r x y ⟨k % 24, Nat.mod_lt _ (by decide)⟩ h2 with
      hfixed | hr
    · exact absurd hfixed hp
    · have := congrArg Fin.val hr
      simpa using this
  obtain ⟨q, hkq⟩ : ∃ q, k = 24 * q := ⟨k / 24, by omega⟩
  subst hkq
  rw [sh_24_mul q hp] at hz
  have hval := congrArg Fin.val hz
  simp only [Fin.val_add] at hval
  have hz64 := z.isLt
  have h8 : q % 8 = 0 := by omega
  exact ⟨q / 8, by omega⟩

theorem T96_eq {x y : Fin 5} {z : Fin 64} (h : ¬ (x = 0 ∧ y = 0)) :
    T^[96] (x, y, z) = (x, y, z + 32) := by
  have e : (96 : Nat) = 24 * 4 := rfl
  rw [e, Tk_eq, L24_mul, sh_24_mul 4 h]
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  apply Fin.ext
  simp only [Fin.val_add]
  have hz := z.isLt
  omega

theorem T_fixed_lane (k : Nat) (z : Fin 64) :
    T^[k] ((0, 0, z) : Pos) = (0, 0, z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    show Fin.ofNat 64 (z.val + rh 0 0) = z
    have hr : rh (0 : Fin 5) (0 : Fin 5) = 0 := rfl
    rw [hr]
    apply Fin.ext
    simp only [Fin.ofNat_eq_cast, Fin.val_natCast]
    have hz := z.isLt
    omega

theorem T_inj_iter (k : Nat) : Function.Injective T^[k] := by
  induction k with
  | zero =>
    rw [Function.iterate_zero]
    exact Function.injective_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (show Function.Injective T from fun a b hab => T_inj hab).comp ih

theorem L_inj : Function.Injective L := by
  intro p q h
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  have h1 : y = y' := congrArg Prod.fst h
  have h2 : 2 * x + 3 * y = 2 * x' + 3 * y' := congrArg Prod.snd h
  have hd : ∀ a b c : Fin 5, 2 * a + 3 * b = 2 * c + 3 * b → a = c := by
    decide
  exact Prod.ext (hd x y' x' (by rw [h1] at h2; exact h2)) h1

theorem L_inj_iter (k : Nat) : Function.Injective L^[k] := by
  induction k with
  | zero =>
    rw [Function.iterate_zero]
    exact Function.injective_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact L_inj.comp ih

theorem lane0_Tk {k : Nat} {p : Pos}
    (hp : ¬ (p.1 = 0 ∧ p.2.1 = 0)) :
    ¬ ((T^[k] p).1 = 0 ∧ (T^[k] p).2.1 = 0) := by
  obtain ⟨x, y, z⟩ := p
  intro hcon
  apply hp
  rw [Tk_eq] at hcon
  have hlane : L^[k] (x, y) = (0, 0) := Prod.ext hcon.1 hcon.2
  have hzero : ∀ k, L^[k] ((0, 0) : Fin 5 × Fin 5) = (0, 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      decide
  have hxy : (x, y) = (0, 0) := L_inj_iter k (hlane.trans (hzero k).symm)
  exact ⟨congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩

theorem coK_fixed (k : Nat) (z : Fin 64) :
    coK k 0 0 z = (fun s => r s (0, 0, z)) := by
  funext s
  show of (0, 0, z) (T^[k] (0, 0, z)) (T^[2 * k] (0, 0, z)) s = r s (0, 0, z)
  rw [T_fixed_lane, T_fixed_lane]
  show (r s (0, 0, z) ^^ !(r s (0, 0, z)) && r s (0, 0, z)) = r s (0, 0, z)
  cases r s (0, 0, z) <;> rfl

theorem coK_class96 (q : Nat) : coK (192 * q + 96) = coK 96 := by
  funext x y z
  show of (x, y, z) (T^[192 * q + 96] (x, y, z))
      (T^[2 * (192 * q + 96)] (x, y, z)) =
    of (x, y, z) (T^[96] (x, y, z)) (T^[2 * 96] (x, y, z))
  have h1 : T^[192 * q + 96] (x, y, z) = T^[96] (x, y, z) := by
    rw [Function.iterate_add_apply, Tk_id_of_dvd192 ⟨q, rfl⟩]
  have h2 : T^[2 * (192 * q + 96)] (x, y, z) = T^[2 * 96] (x, y, z) := by
    have e1 : 2 * (192 * q + 96) = 192 * (2 * q + 1) := by ring
    have e2 : 2 * 96 = 192 * 1 := rfl
    rw [e1, e2, Tk_id_of_dvd192 ⟨2 * q + 1, rfl⟩,
      Tk_id_of_dvd192 ⟨1, rfl⟩]
  rw [h1, h2]

theorem coK_class0 (q : Nat) : coK (192 * q) = coK 0 := by
  funext x y z
  show of (x, y, z) (T^[192 * q] (x, y, z)) (T^[2 * (192 * q)] (x, y, z)) =
    of (x, y, z) (T^[0] (x, y, z)) (T^[2 * 0] (x, y, z))
  have h1 : T^[192 * q] (x, y, z) = T^[0] (x, y, z) := by
    rw [Tk_id_of_dvd192 ⟨q, rfl⟩]
    rfl
  have h2 : T^[2 * (192 * q)] (x, y, z) = T^[2 * 0] (x, y, z) := by
    have e1 : 2 * (192 * q) = 192 * (2 * q) := by ring
    rw [e1, Tk_id_of_dvd192 ⟨2 * q, rfl⟩]
    rfl
  rw [h1, h2]

theorem opos_inj {s t : Nat} (hs : s < 1536) (ht : t < 1536)
    (h : opos s = opos t) : s = t := by
  have hx : oxOf s = oxOf t := congrArg Prod.fst h
  have hy : oyOf s = oyOf t := congrArg (fun q : Pos => q.2.1) h
  have hz : ozOf s = ozOf t := congrArg (fun q : Pos => q.2.2) h
  have hsi := (orb_index hs).1
  have hti := (orb_index ht).1
  have hxv := congrArg Fin.val hx
  have hyv := congrArg Fin.val hy
  have hzv := congrArg Fin.val hz
  omega

theorem pair_ne_gen {k : Nat}
    (hk : ∀ p, ¬ (p.1 = 0 ∧ p.2.1 = 0) → T^[k] p ≠ p)
    {p : Pos} (hp : ¬ (p.1 = 0 ∧ p.2.1 = 0)) :
    T^[k] p ≠ T^[2 * k] p := by
  intro h
  apply hk p hp
  have e : T^[2 * k] p = T^[k] (T^[k] p) := by
    rw [show 2 * k = k + k by ring, Function.iterate_add_apply]
  rw [e] at h
  exact (T_inj_iter k h).symm

theorem pair_key_gen {k : Nat}
    (hk2 : ∀ p, ¬ (p.1 = 0 ∧ p.2.1 = 0) → T^[2 * k] p ≠ p)
    {p q : Pos} (hp : ¬ (p.1 = 0 ∧ p.2.1 = 0))
    (hq : ¬ (q.1 = 0 ∧ q.2.1 = 0)) :
    (T^[k] p = T^[k] q ∧ T^[2 * k] p = T^[2 * k] q) ∨
    (T^[k] p = T^[2 * k] q ∧ T^[2 * k] p = T^[k] q) ↔ p = q := by
  have e : ∀ r : Pos, T^[2 * k] r = T^[k] (T^[k] r) := by
    intro r
    rw [show 2 * k = k + k by ring, Function.iterate_add_apply]
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
    · exact T_inj_iter k h1
    · exfalso
      rw [e q] at h1
      rw [e p] at h2
      have hpq : p = T^[k] q := T_inj_iter k h1
      have hqp : T^[k] p = q := T_inj_iter k h2
      apply hk2 q hq
      rw [e q, ← hpq, hqp]
  · intro h
    subst h
    exact Or.inl ⟨rfl, rfl⟩

theorem lower_gen {k : Nat}
    (hk : ∀ p, ¬ (p.1 = 0 ∧ p.2.1 = 0) → T^[k] p ≠ p)
    (hk2 : ∀ p, ¬ (p.1 = 0 ∧ p.2.1 = 0) → T^[2 * k] p ≠ p)
    {m : Nat} (h : Cp1 (coK k) m) : 1536 ≤ m := by
  obtain ⟨g, -, hout⟩ := h
  apply dim_lower (g := g)
    (f := fun t => of (opos t) (T^[k] (opos t)) (T^[2 * k] (opos t)))
    (uu := fun t => e (T^[k] (opos t)))
    (vv := fun t => e (T^[2 * k] (opos t)))
  · intro s _
    obtain ⟨c, hc⟩ := Span_D (hout (oxOf s) (oyOf s) (ozOf s))
    exact ⟨c, fun t => hc _ _⟩
  · intro s t hs ht
    rw [D_outF, rd_e, rd_e, rd_e, rd_e]
    have hp : ¬ ((opos s).1 = 0 ∧ (opos s).2.1 = 0) := by
      intro hcon
      exact lane_ne_of_orb hs hcon
    have hq : ¬ ((opos t).1 = 0 ∧ (opos t).2.1 = 0) := by
      intro hcon
      exact lane_ne_of_orb ht hcon
    by_cases hst : s = t
    · subst hst
      have hne := pair_ne_gen hk hp
      rw [decide_eq_true rfl, decide_eq_true rfl, decide_eq_true rfl,
        decide_eq_false hne, decide_eq_false (Ne.symm hne)]
      rfl
    · rw [decide_eq_false hst]
      have hkey : ¬ ((T^[k] (opos s) = T^[k] (opos t) ∧
            T^[2 * k] (opos s) = T^[2 * k] (opos t)) ∨
          (T^[k] (opos s) = T^[2 * k] (opos t) ∧
            T^[2 * k] (opos s) = T^[k] (opos t))) := by
        intro hcon
        apply hst
        exact opos_inj hs ht ((pair_key_gen hk2 hp hq).mp hcon)
      by_cases h1 : T^[k] (opos s) = T^[k] (opos t) <;>
        by_cases h2 : T^[2 * k] (opos s) = T^[2 * k] (opos t) <;>
        by_cases h3 : T^[k] (opos s) = T^[2 * k] (opos t) <;>
        by_cases h4 : T^[2 * k] (opos s) = T^[k] (opos t) <;>
        first
          | (exfalso; exact hkey (Or.inl ⟨h1, h2⟩))
          | (exfalso; exact hkey (Or.inr ⟨h3, h4⟩))
          | (first | rw [decide_eq_true h1] | rw [decide_eq_false h1])
            (first | rw [decide_eq_true h2] | rw [decide_eq_false h2])
            (first | rw [decide_eq_true h3] | rw [decide_eq_false h3])
            (first | rw [decide_eq_true h4] | rw [decide_eq_false h4])
            rfl

theorem upper_gen {k m : Nat} (h : 1536 ≤ m) : Cp1 (coK k) m := by
  refine ⟨fun j => if j.val < 1536 then
      (fun s => !(r s (T^[k] (opos j.val))) &&
        r s (T^[2 * k] (opos j.val))) else fun _ => false,
    gate_spec_gen _ (fun t => T^[k] (opos t)) (fun t => T^[2 * k] (opos t))
      1536 (fun j => rfl), ?_⟩
  intro x y z
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    rw [coK_fixed]
    exact Span_aff (aff_coord _)
  · have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    have h1 : 1 ≤ 5 * x.val + y.val := by
      cases Nat.eq_zero_or_pos (5 * x.val + y.val) with
      | inl h0 =>
        exfalso
        apply hxy
        constructor <;> apply Fin.ext <;> simp only [Fin.val_zero] <;> omega
      | inr hpos => exact hpos
    have h2 : 5 * x.val + y.val ≤ 24 := by omega
    have ht : 64 * (5 * x.val + y.val - 1) + z.val < 1536 := by omega
    have htM : 64 * (5 * x.val + y.val - 1) + z.val < m := by omega
    have hgate : (fun j : Fin m => if j.val < 1536 then
          (fun s => !(r s (T^[k] (opos j.val))) &&
            r s (T^[2 * k] (opos j.val))) else fun _ => false)
        ⟨64 * (5 * x.val + y.val - 1) + z.val, htM⟩ =
        (fun s => !(r s (T^[k] (x, y, z))) &&
          r s (T^[2 * k] (x, y, z))) := by
      show (if 64 * (5 * x.val + y.val - 1) + z.val < 1536 then
          (fun s => !(r s (T^[k]
              (opos (64 * (5 * x.val + y.val - 1) + z.val)))) &&
            r s (T^[2 * k]
              (opos (64 * (5 * x.val + y.val - 1) + z.val)))) else
          fun _ => false) = _
      rw [ite_eq_left ht]
      obtain ⟨h3, h4, h5⟩ := orb_decode z h1 h2
      have hopos : opos (64 * (5 * x.val + y.val - 1) + z.val) = (x, y, z) :=
        Prod.ext h3 (Prod.ext h4 h5)
      rw [hopos]
    exact span_out htM (T^[k] (x, y, z)) (T^[2 * k] (x, y, z)) (x, y, z)
      hgate

def ox32 (t : Nat) : Fin 5 :=
  ⟨((t / 32) % 24 + 1) / 5, by
    have h := Nat.mod_lt (t / 32) (show 0 < 24 by decide); omega⟩

def oy32 (t : Nat) : Fin 5 :=
  ⟨((t / 32) % 24 + 1) % 5, Nat.mod_lt _ (by decide)⟩

def oz32 (t : Nat) : Fin 64 := ⟨t % 32, by have := Nat.mod_lt t (show 0 < 32 by decide); omega⟩

def opos32 (t : Nat) : Pos := (ox32 t, oy32 t, oz32 t)

theorem orb32_index {t : Nat} (ht : t < 768) :
    t = 32 * (5 * (ox32 t).val + (oy32 t).val - 1) + (oz32 t).val ∧
    1 ≤ 5 * (ox32 t).val + (oy32 t).val ∧ (oz32 t).val < 32 := by
  simp only [ox32, oy32, oz32]
  omega

theorem orb32_decode {x y : Fin 5} {z : Fin 64}
    (h1 : 1 ≤ 5 * x.val + y.val) (h2 : 5 * x.val + y.val ≤ 24)
    (hz : z.val < 32) :
    opos32 (32 * (5 * x.val + y.val - 1) + z.val) = (x, y, z) := by
  have hx := x.isLt; have hy := y.isLt
  apply Prod.ext
  · apply Fin.ext
    simp only [opos32, ox32]
    omega
  · apply Prod.ext
    · apply Fin.ext
      simp only [opos32, oy32]
      omega
    · apply Fin.ext
      simp only [opos32, oz32]
      omega

theorem lane_ne32 {t : Nat} (ht : t < 768) :
    ¬ ((opos32 t).1 = 0 ∧ (opos32 t).2.1 = 0) := by
  intro hcon
  have h2 := (orb32_index ht).2.1
  have hx : ox32 t = 0 := hcon.1
  have hy : oy32 t = 0 := hcon.2
  rw [hx, hy] at h2
  simp at h2

theorem opos32_inj {s t : Nat} (hs : s < 768) (ht : t < 768)
    (h : opos32 s = opos32 t) : s = t := by
  have hx : ox32 s = ox32 t := congrArg Prod.fst h
  have hy : oy32 s = oy32 t := congrArg (fun q : Pos => q.2.1) h
  have hz : oz32 s = oz32 t := congrArg (fun q : Pos => q.2.2) h
  have hsi := (orb32_index hs).1
  have hti := (orb32_index ht).1
  have hxv := congrArg Fin.val hx
  have hyv := congrArg Fin.val hy
  have hzv := congrArg Fin.val hz
  omega

theorem lower_96 {m : Nat} (h : Cp1 (coK 96) m) : 768 ≤ m := by
  obtain ⟨g, -, hout⟩ := h
  apply dim_lower (g := g)
    (f := fun t => of (opos32 t) (T^[96] (opos32 t)) (T^[2 * 96] (opos32 t)))
    (uu := fun t => e (T^[96] (opos32 t)))
    (vv := fun t => e (T^[2 * 96] (opos32 t)))
  · intro s _
    obtain ⟨c, hc⟩ := Span_D (hout (ox32 s) (oy32 s) (oz32 s))
    exact ⟨c, fun t => hc _ _⟩
  · intro s t hs ht
    rw [D_outF, rd_e, rd_e, rd_e, rd_e]
    have hp := lane_ne32 hs
    have hq := lane_ne32 ht
    have h192 : ∀ p : Pos, T^[2 * 96] p = p := by
      intro p
      have e : 2 * 96 = 192 * 1 := rfl
      rw [e]
      exact Tk_id_of_dvd192 ⟨1, rfl⟩ p
    have hne : T^[96] (opos32 s) ≠ T^[2 * 96] (opos32 s) := by
      rw [h192]
      intro heq
      have hz1 : (oz32 s).val < 32 := (orb32_index hs).2.2
      have hT : T^[96] (opos32 s) = (ox32 s, oy32 s, oz32 s + 32) :=
        T96_eq hp
      rw [hT] at heq
      have hcomp : oz32 s + 32 = oz32 s :=
        congrArg (fun q : Pos => q.2.2) heq
      have hval := congrArg Fin.val hcomp
      simp only [Fin.val_add] at hval
      omega
    by_cases hst : s = t
    · subst hst
      rw [decide_eq_true rfl, decide_eq_true rfl, decide_eq_true rfl,
        decide_eq_false hne, decide_eq_false (Ne.symm hne)]
      rfl
    · rw [decide_eq_false hst]
      have hkey : ¬ ((T^[96] (opos32 s) = T^[96] (opos32 t) ∧
            T^[2 * 96] (opos32 s) = T^[2 * 96] (opos32 t)) ∨
          (T^[96] (opos32 s) = T^[2 * 96] (opos32 t) ∧
            T^[2 * 96] (opos32 s) = T^[96] (opos32 t))) := by
        rintro (⟨-, h2⟩ | ⟨h1, -⟩)
        · rw [h192, h192] at h2
          exact hst (opos32_inj hs ht h2)
        · rw [h192] at h1
          have hz1 : (oz32 s).val < 32 := (orb32_index hs).2.2
          have hz2 : (oz32 t).val < 32 := (orb32_index ht).2.2
          have hT : T^[96] (opos32 s) = (ox32 s, oy32 s, oz32 s + 32) :=
            T96_eq hp
          rw [hT] at h1
          have hcomp : oz32 s + 32 = oz32 t :=
            congrArg (fun q : Pos => q.2.2) h1
          have hval := congrArg Fin.val hcomp
          simp only [Fin.val_add] at hval
          omega
      by_cases h1 : T^[96] (opos32 s) = T^[96] (opos32 t) <;>
        by_cases h2 : T^[2 * 96] (opos32 s) = T^[2 * 96] (opos32 t) <;>
        by_cases h3 : T^[96] (opos32 s) = T^[2 * 96] (opos32 t) <;>
        by_cases h4 : T^[2 * 96] (opos32 s) = T^[96] (opos32 t) <;>
        first
          | (exfalso; exact hkey (Or.inl ⟨h1, h2⟩))
          | (exfalso; exact hkey (Or.inr ⟨h3, h4⟩))
          | (first | rw [decide_eq_true h1] | rw [decide_eq_false h1])
            (first | rw [decide_eq_true h2] | rw [decide_eq_false h2])
            (first | rw [decide_eq_true h3] | rw [decide_eq_false h3])
            (first | rw [decide_eq_true h4] | rw [decide_eq_false h4])
            rfl

theorem upper_96 {m : Nat} (h : 768 ≤ m) : Cp1 (coK 96) m := by
  refine ⟨fun j => if j.val < 768 then
      (fun s => !(r s (T^[96] (opos32 j.val))) &&
        r s (T^[2 * 96] (opos32 j.val))) else fun _ => false,
    gate_spec_gen _ (fun t => T^[96] (opos32 t))
      (fun t => T^[2 * 96] (opos32 t)) 768 (fun j => rfl), ?_⟩
  intro x y z
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    rw [coK_fixed]
    exact Span_aff (aff_coord _)
  · have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    have h1 : 1 ≤ 5 * x.val + y.val := by
      cases Nat.eq_zero_or_pos (5 * x.val + y.val) with
      | inl h0 =>
        exfalso
        apply hxy
        constructor <;> apply Fin.ext <;> simp only [Fin.val_zero] <;> omega
      | inr hpos => exact hpos
    have h2 : 5 * x.val + y.val ≤ 24 := by omega
    by_cases hz32 : z.val < 32
    · have ht : 32 * (5 * x.val + y.val - 1) + z.val < 768 := by omega
      have htM : 32 * (5 * x.val + y.val - 1) + z.val < m := by omega
      have hgate : (fun j : Fin m => if j.val < 768 then
            (fun s => !(r s (T^[96] (opos32 j.val))) &&
              r s (T^[2 * 96] (opos32 j.val))) else fun _ => false)
          ⟨32 * (5 * x.val + y.val - 1) + z.val, htM⟩ =
          (fun s => !(r s (T^[96] (x, y, z))) &&
            r s (T^[2 * 96] (x, y, z))) := by
        show (if 32 * (5 * x.val + y.val - 1) + z.val < 768 then
            (fun s => !(r s (T^[96]
                (opos32 (32 * (5 * x.val + y.val - 1) + z.val)))) &&
              r s (T^[2 * 96]
                (opos32 (32 * (5 * x.val + y.val - 1) + z.val)))) else
            fun _ => false) = _
        rw [ite_eq_left ht, orb32_decode h1 h2 hz32]
      exact span_out htM (T^[96] (x, y, z)) (T^[2 * 96] (x, y, z))
        (x, y, z) hgate
    · -- representative with z - 32; output = coordinate xor its gate
      set w : Fin 64 := ⟨z.val - 32, by omega⟩ with hw
      have hw32 : w.val < 32 := by simp [hw]; omega
      have ht : 32 * (5 * x.val + y.val - 1) + w.val < 768 := by omega
      have htM : 32 * (5 * x.val + y.val - 1) + w.val < m := by omega
      have hgate : (fun j : Fin m => if j.val < 768 then
            (fun s => !(r s (T^[96] (opos32 j.val))) &&
              r s (T^[2 * 96] (opos32 j.val))) else fun _ => false)
          ⟨32 * (5 * x.val + y.val - 1) + w.val, htM⟩ =
          (fun s => !(r s (x, y, z)) && r s (x, y, w)) := by
        show (if 32 * (5 * x.val + y.val - 1) + w.val < 768 then
            (fun s => !(r s (T^[96]
                (opos32 (32 * (5 * x.val + y.val - 1) + w.val)))) &&
              r s (T^[2 * 96]
                (opos32 (32 * (5 * x.val + y.val - 1) + w.val)))) else
            fun _ => false) = _
        rw [ite_eq_left ht, orb32_decode h1 h2 hw32]
        have e1 : T^[96] (x, y, w) = (x, y, z) := by
          rw [T96_eq hxy]
          refine Prod.ext rfl ?_
          refine Prod.ext rfl ?_
          apply Fin.ext
          simp only [Fin.val_add, hw]
          omega
        have e2 : T^[2 * 96] (x, y, w) = (x, y, w) := by
          have e : 2 * 96 = 192 * 1 := rfl
          rw [e]
          exact Tk_id_of_dvd192 ⟨1, rfl⟩ _
        rw [e1, e2]
      have heq : coK 96 x y z =
          (fun s => r s (x, y, w) ^^
            (fun j : Fin m => if j.val < 768 then
              (fun s => !(r s (T^[96] (opos32 j.val))) &&
                r s (T^[2 * 96] (opos32 j.val))) else fun _ => false)
              ⟨32 * (5 * x.val + y.val - 1) + w.val, htM⟩ s) := by
        funext s
        rw [hgate]
        show of (x, y, z) (T^[96] (x, y, z)) (T^[2 * 96] (x, y, z)) s = _
        have e1 : T^[96] (x, y, z) = (x, y, w) := by
          rw [T96_eq hxy]
          refine Prod.ext rfl ?_
          refine Prod.ext rfl ?_
          apply Fin.ext
          simp only [Fin.val_add, hw]
          omega
        have e2 : T^[2 * 96] (x, y, z) = (x, y, z) := by
          have e : 2 * 96 = 192 * 1 := rfl
          rw [e]
          exact Tk_id_of_dvd192 ⟨1, rfl⟩ _
        rw [e1, e2]
        show (r s (x, y, z) ^^ !(r s (x, y, w)) && r s (x, y, z)) =
          (r s (x, y, w) ^^ (!(r s (x, y, z)) && r s (x, y, w)))
        cases r s (x, y, z) <;> cases r s (x, y, w) <;> rfl
      rw [heq]
      exact span_out_aff htM (aff_coord (x, y, w))

theorem upper_0 (m : Nat) : Cp1 (coK 0) m := by
  refine ⟨fun _ => fun _ => false,
    gate_spec_gen _ (fun _ => (0, 0, 0)) (fun _ => (0, 0, 0)) 0
      (fun j => by simp), ?_⟩
  intro x y z
  have heq : coK 0 x y z = (fun s => r s (x, y, z)) := by
    funext s
    show of (x, y, z) (T^[0] (x, y, z)) (T^[2 * 0] (x, y, z)) s =
      r s (x, y, z)
    show (r s (x, y, z) ^^ !(r s (x, y, z)) && r s (x, y, z)) =
      r s (x, y, z)
    cases r s (x, y, z) <;> rfl
  rw [heq]
  exact Span_aff (aff_coord _)

theorem own_class (k m : Nat) :
    ((∃ q, k = 192 * q) → (Cp1 (coK k) m ↔ 0 ≤ m)) ∧
    ((∃ q, k = 192 * q + 96) → (Cp1 (coK k) m ↔ 768 ≤ m)) ∧
    ((¬ ∃ q, k = 192 * q) ∧ (¬ ∃ q, k = 192 * q + 96) →
      (Cp1 (coK k) m ↔ 1536 ≤ m)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q, rfl⟩
    rw [coK_class0]
    exact ⟨fun _ => Nat.zero_le m, fun _ => upper_0 m⟩
  · rintro ⟨q, rfl⟩
    rw [coK_class96]
    exact ⟨lower_96, upper_96⟩
  · rintro ⟨hnot1, hnot2⟩
    have hk : ∀ p, ¬ (p.1 = 0 ∧ p.2.1 = 0) → T^[k] p ≠ p := by
      intro p hp h
      exact hnot1 (Tk_eq_self_imp hp h)
    have hk2 : ∀ p, ¬ (p.1 = 0 ∧ p.2.1 = 0) → T^[2 * k] p ≠ p := by
      intro p hp h
      obtain ⟨q, hq⟩ := Tk_eq_self_imp hp h
      have hcase : (∃ a, k = 192 * a) ∨ (∃ a, k = 192 * a + 96) := by
        by_cases hq2 : q % 2 = 0
        · exact Or.inl ⟨q / 2, by omega⟩
        · exact Or.inr ⟨q / 2, by omega⟩
      rcases hcase with hcase | hcase
      · exact hnot1 hcase
      · exact hnot2 hcase
    exact ⟨lower_gen hk hk2, upper_gen⟩

theorem hk8 : ∀ p, ¬ (p.1 = 0 ∧ p.2.1 = 0) → T^[8] p ≠ p := by
  intro p hp h
  obtain ⟨q, hq⟩ := Tk_eq_self_imp hp h
  omega

theorem hk16 : ∀ p, ¬ (p.1 = 0 ∧ p.2.1 = 0) → T^[2 * 8] p ≠ p := by
  intro p hp h
  obtain ⟨q, hq⟩ := Tk_eq_self_imp hp h
  omega

/-- Enumeration of the 1472 orbit-chi_8 outputs whose monomial pair is
not already a standard chi pair: all non-fixed lanes except `(4, 3)`,
whose 64 pairs are exactly standard pairs. -/
def opos8 (t : Nat) : Pos := opos (if t < 1408 then t else t + 64)

def pairA8 (s : Nat) : Pos :=
  if s < 1600 then (xOf s + 1, yOf s, zOf s)
  else T^[8] (opos8 (s - 1600))

def pairB8 (s : Nat) : Pos :=
  if s < 1600 then (xOf s + 2, yOf s, zOf s)
  else T^[2 * 8] (opos8 (s - 1600))

def posOf8 (s : Nat) : Pos :=
  if s < 1600 then (xOf s, yOf s, zOf s) else opos8 (s - 1600)

def out8 (s : Nat) : W := of (posOf8 s) (pairA8 s) (pairB8 s)

theorem opos8_lane {t : Nat} (ht : t < 1472) :
    ¬ ((opos8 t).1 = 4 ∧ (opos8 t).2.1 = 3) ∧
    ¬ ((opos8 t).1 = 0 ∧ (opos8 t).2.1 = 0) := by
  set t' := if t < 1408 then t else t + 64 with ht'
  have ht'lt : t' < 1536 := by
    by_cases h : t < 1408 <;> simp [ht', h] <;> omega
  have ht'ne : ¬ (1408 ≤ t' ∧ t' < 1472) := by
    by_cases h : t < 1408 <;> simp [ht', h] <;> omega
  have hidx : 5 * (oxOf t').val + (oyOf t').val = t' / 64 + 1 := by
    simp only [oxOf, oyOf]
    omega
  constructor
  · intro hcon
    apply ht'ne
    have h1 : (oxOf t').val = 4 := congrArg Fin.val hcon.1
    have h2 : (oyOf t').val = 3 := congrArg Fin.val hcon.2
    omega
  · intro hcon
    have h1 : (oxOf t').val = 0 := congrArg Fin.val hcon.1
    have h2 : (oyOf t').val = 0 := congrArg Fin.val hcon.2
    omega

theorem opos8_inj {s t : Nat} (hs : s < 1472) (ht : t < 1472)
    (h : opos8 s = opos8 t) : s = t := by
  have hs' : (if s < 1408 then s else s + 64) < 1536 := by
    by_cases hc : s < 1408 <;> simp [hc] <;> omega
  have ht' : (if t < 1408 then t else t + 64) < 1536 := by
    by_cases hc : t < 1408 <;> simp [hc] <;> omega
  have heq := opos_inj hs' ht' h
  by_cases h1 : s < 1408 <;> by_cases h2 : t < 1408 <;>
    simp [h1, h2] at heq <;> omega

theorem L8_eq (a b : Fin 5) : L^[8] (a, b) = (a + 4 * b, 3 * a + 3 * b) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem L16_eq (a b : Fin 5) : L^[16] (a, b) = (3 * a + b, 2 * a + b) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem cross8_core (a b x y : Fin 5)
    (hlane : (a + 4 * b = x + 1 ∧ 3 * a + 3 * b = y ∧
        3 * a + b = x + 2 ∧ 2 * a + b = y) ∨
      (a + 4 * b = x + 2 ∧ 3 * a + 3 * b = y ∧
        3 * a + b = x + 1 ∧ 2 * a + b = y))
    (hsh : sh 8 a b % 64 = sh 16 a b % 64) : a = 4 ∧ b = 3 := by
  have hval : (a.val = 1 ∧ b.val = 2) ∨ (a.val = 4 ∧ b.val = 3) := by
    have ha := a.isLt; have hb := b.isLt
    have hx := x.isLt; have hy := y.isLt
    rcases hlane with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      · have e1 := congrArg Fin.val h1
        have e2 := congrArg Fin.val h2
        have e3 := congrArg Fin.val h3
        have e4 := congrArg Fin.val h4
        simp only [Fin.val_add, Fin.val_mul] at e1 e2 e3 e4
        omega
  rcases hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have e1 : sh 8 1 2 % 64 = 20 := by decide
    have e2 : sh 16 1 2 % 64 = 40 := by decide
    have ha' : a = 1 := Fin.ext ha
    have hb' : b = 2 := Fin.ext hb
    subst ha'; subst hb'
    omega
  · exact ⟨Fin.ext ha, Fin.ext hb⟩

set_option maxHeartbeats 800000 in
theorem cross8 {p : Pos} {x y : Fin 5} {z : Fin 64}
    (h : (T^[8] p = (x + 1, y, z) ∧ T^[2 * 8] p = (x + 2, y, z)) ∨
      (T^[8] p = (x + 2, y, z) ∧ T^[2 * 8] p = (x + 1, y, z))) :
    p.1 = 4 ∧ p.2.1 = 3 := by
  obtain ⟨a, b, c⟩ := p
  have e16 : (2 * 8 : Nat) = 16 := rfl
  rw [e16] at h
  simp only [Tk_eq] at h
  have hsh : sh 8 a b % 64 = sh 16 a b % 64 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · have hz1 := congrArg (fun q : Pos => q.2.2) h1
        have hz2 := congrArg (fun q : Pos => q.2.2) h2
        have hv1 := congrArg Fin.val hz1
        have hv2 := congrArg Fin.val hz2
        simp only [Fin.val_add] at hv1 hv2
        have hc := c.isLt
        have hz64 := z.isLt
        omega
  show a = 4 ∧ b = 3
  have hlane : (a + 4 * b = x + 1 ∧ 3 * a + 3 * b = y ∧
        3 * a + b = x + 2 ∧ 2 * a + b = y) ∨
      (a + 4 * b = x + 2 ∧ 3 * a + 3 * b = y ∧
        3 * a + b = x + 1 ∧ 2 * a + b = y) := by
    have e8 := L8_eq a b
    have e16 := L16_eq a b
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩ <;>
        · first
          | (have hh := congrArg (fun q : Pos => q.1) h1
             dsimp only at hh; rw [e8] at hh; exact hh)
          | (have hh := congrArg (fun q : Pos => q.2.1) h1
             dsimp only at hh; rw [e8] at hh; exact hh)
          | (have hh := congrArg (fun q : Pos => q.1) h2
             dsimp only at hh; rw [e16] at hh; exact hh)
          | (have hh := congrArg (fun q : Pos => q.2.1) h2
             dsimp only at hh; rw [e16] at hh; exact hh)
    · refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;>
        · first
          | (have hh := congrArg (fun q : Pos => q.1) h1
             dsimp only at hh; rw [e8] at hh; exact hh)
          | (have hh := congrArg (fun q : Pos => q.2.1) h1
             dsimp only at hh; rw [e8] at hh; exact hh)
          | (have hh := congrArg (fun q : Pos => q.1) h2
             dsimp only at hh; rw [e16] at hh; exact hh)
          | (have hh := congrArg (fun q : Pos => q.2.1) h2
             dsimp only at hh; rw [e16] at hh; exact hh)
  exact cross8_core a b x y hlane hsh

theorem pair_ne8 {s : Nat} (hs : s < 3072) : pairA8 s ≠ pairB8 s := by
  by_cases h : s < 1600
  · simp only [pairA8, pairB8, ite_eq_left h]
    intro heq
    have h1 : xOf s + 1 = xOf s + 2 := congrArg Prod.fst heq
    have h2 := fin5_add_eq h1
    have h3 := (xOf s).isLt
    omega
  · simp only [pairA8, pairB8, ite_eq_right h]
    have ht : s - 1600 < 1472 := by omega
    exact pair_ne_gen hk8 (opos8_lane ht).2

set_option maxHeartbeats 800000 in
theorem pair_key8 {s t : Nat} (hs : s < 3072) (ht : t < 3072) :
    (pairA8 s = pairA8 t ∧ pairB8 s = pairB8 t) ∨
    (pairA8 s = pairB8 t ∧ pairB8 s = pairA8 t) ↔ s = t := by
  by_cases hs1 : s < 1600 <;> by_cases ht1 : t < 1600
  · simp only [pairA8, pairB8, ite_eq_left hs1, ite_eq_left ht1]
    constructor
    · intro h
      obtain ⟨hx, hy, hz⟩ := std_pair_key.mp h
      rw [std_index hs1, std_index ht1, hx, hy, hz]
    · intro h
      subst h
      exact Or.inl ⟨rfl, rfl⟩
  · simp only [pairA8, pairB8, ite_eq_left hs1, ite_eq_right ht1]
    set p := opos8 (t - 1600) with hp
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exfalso
      · have key : p.1 = 4 ∧
            p.2.1 = 3 :=
          @cross8 p (xOf s) (yOf s) (zOf s)
            (Or.inl ⟨h1.symm, h2.symm⟩)
        rw [hp] at key
        exact (opos8_lane (show t - 1600 < 1472 by omega)).1 key
      · have key : p.1 = 4 ∧
            p.2.1 = 3 :=
          @cross8 p (xOf s) (yOf s) (zOf s)
            (Or.inr ⟨h2.symm, h1.symm⟩)
        rw [hp] at key
        exact (opos8_lane (show t - 1600 < 1472 by omega)).1 key
    · intro h
      omega
  · simp only [pairA8, pairB8, ite_eq_right hs1, ite_eq_left ht1]
    set p := opos8 (s - 1600) with hp
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exfalso
      · have key : p.1 = 4 ∧
            p.2.1 = 3 :=
          @cross8 p (xOf t) (yOf t) (zOf t)
            (Or.inl ⟨h1, h2⟩)
        rw [hp] at key
        exact (opos8_lane (show s - 1600 < 1472 by omega)).1 key
      · have key : p.1 = 4 ∧
            p.2.1 = 3 :=
          @cross8 p (xOf t) (yOf t) (zOf t)
            (Or.inr ⟨h1, h2⟩)
        rw [hp] at key
        exact (opos8_lane (show s - 1600 < 1472 by omega)).1 key
    · intro h
      omega
  · simp only [pairA8, pairB8, ite_eq_right hs1, ite_eq_right ht1]
    constructor
    · intro h
      have hp := (opos8_lane (show s - 1600 < 1472 by omega)).2
      have hq := (opos8_lane (show t - 1600 < 1472 by omega)).2
      have heq : opos8 (s - 1600) = opos8 (t - 1600) :=
        (pair_key_gen hk16 hp hq).mp h
      have := opos8_inj (show s - 1600 < 1472 by omega)
        (show t - 1600 < 1472 by omega) heq
      omega
    · intro h
      subst h
      exact Or.inl ⟨rfl, rfl⟩

theorem isolation8 {s t : Nat} (hs : s < 3072) (ht : t < 3072) :
    D (out8 s) zz (e (pairA8 t)) (e (pairB8 t)) = decide (s = t) := by
  rw [out8, D_outF, rd_e, rd_e, rd_e, rd_e]
  by_cases hst : s = t
  · subst hst
    have hne := pair_ne8 hs
    rw [decide_eq_true rfl, decide_eq_true rfl, decide_eq_true rfl,
      decide_eq_false hne, decide_eq_false (Ne.symm hne)]
    rfl
  · rw [decide_eq_false hst]
    have hkey : ¬ ((pairA8 s = pairA8 t ∧ pairB8 s = pairB8 t) ∨
        (pairA8 s = pairB8 t ∧ pairB8 s = pairA8 t)) :=
      fun h => hst ((pair_key8 hs ht).mp h)
    by_cases h1 : pairA8 s = pairA8 t <;> by_cases h2 : pairB8 s = pairB8 t <;>
      by_cases h3 : pairA8 s = pairB8 t <;> by_cases h4 : pairB8 s = pairA8 t <;>
      first
        | (exfalso; exact hkey (Or.inl ⟨h1, h2⟩))
        | (exfalso; exact hkey (Or.inr ⟨h3, h4⟩))
        | (first | rw [decide_eq_true h1] | rw [decide_eq_false h1])
          (first | rw [decide_eq_true h2] | rw [decide_eq_false h2])
          (first | rw [decide_eq_true h3] | rw [decide_eq_false h3])
          (first | rw [decide_eq_true h4] | rw [decide_eq_false h4])
          rfl

theorem lower_joint8 {m : Nat} (h : Cp cs (coK 8) m) : 3072 ≤ m := by
  obtain ⟨g, -, hout1, hout2⟩ := h
  apply dim_lower (g := g) (f := out8)
    (uu := fun t => e (pairA8 t)) (vv := fun t => e (pairB8 t))
  · intro s hs
    by_cases h1 : s < 1600
    · have heq : out8 s = cs (xOf s) (yOf s) (zOf s) := by
        show of (posOf8 s) (pairA8 s) (pairB8 s) = _
        simp only [posOf8, pairA8, pairB8, ite_eq_left h1]
        rfl
      rw [heq]
      obtain ⟨c, hc⟩ := Span_D (hout1 (xOf s) (yOf s) (zOf s))
      exact ⟨c, fun t => hc _ _⟩
    · have heq : out8 s =
          coK 8 (opos8 (s - 1600)).1 (opos8 (s - 1600)).2.1
            (opos8 (s - 1600)).2.2 := by
        show of (posOf8 s) (pairA8 s) (pairB8 s) = _
        simp only [posOf8, pairA8, pairB8, ite_eq_right h1]
        rfl
      rw [heq]
      obtain ⟨c, hc⟩ := Span_D (hout2 _ _ _)
      exact ⟨c, fun t => hc _ _⟩
  · intro s t hs ht
    exact isolation8 hs ht

theorem T8_43 (z : Fin 64) : T^[8] ((4, 3, z) : Pos) = (1, 1, z + 20) := by
  rw [Tk_eq]
  have hL : L^[8] ((4, 3) : Fin 5 × Fin 5) = (1, 1) := by decide
  have hsh : sh 8 4 3 % 64 = 20 := by decide
  rw [hL]
  apply Prod.ext rfl
  apply Prod.ext rfl
  apply Fin.ext
  simp only [Fin.val_add, hsh]

theorem T16_43 (z : Fin 64) :
    T^[2 * 8] ((4, 3, z) : Pos) = (0, 1, z + 20) := by
  have e16 : (2 * 8 : Nat) = 16 := rfl
  rw [e16, Tk_eq]
  have hL : L^[16] ((4, 3) : Fin 5 × Fin 5) = (0, 1) := by decide
  have hsh : sh 16 4 3 % 64 = 20 := by decide
  rw [hL]
  apply Prod.ext rfl
  apply Prod.ext rfl
  apply Fin.ext
  simp only [Fin.val_add, hsh]

theorem upper_joint8 {m : Nat} (h : 3072 ≤ m) : Cp cs (coK 8) m := by
  refine ⟨fun j => if j.val < 3072 then
      (fun s => !(r s (pairA8 j.val)) && r s (pairB8 j.val))
      else fun _ => false,
    gate_spec_gen _ pairA8 pairB8 3072 (fun j => rfl), ?_, ?_⟩
  · intro x y z
    have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    have ht : 320 * x.val + 64 * y.val + z.val < 3072 := by omega
    have htM : 320 * x.val + 64 * y.val + z.val < m := by omega
    have hgate : (fun j : Fin m => if j.val < 3072 then
          (fun s => !(r s (pairA8 j.val)) && r s (pairB8 j.val))
          else fun _ => false)
        ⟨320 * x.val + 64 * y.val + z.val, htM⟩ =
        (fun s => !(r s (x + 1, y, z)) && r s (x + 2, y, z)) := by
      show (if 320 * x.val + 64 * y.val + z.val < 3072 then
          (fun s => !(r s (pairA8 (320 * x.val + 64 * y.val + z.val))) &&
            r s (pairB8 (320 * x.val + 64 * y.val + z.val))) else
          fun _ => false) = _
      rw [ite_eq_left ht]
      obtain ⟨h1, h2, h3⟩ := std_decode x y z
      have hlt : 320 * x.val + 64 * y.val + z.val < 1600 := by omega
      simp only [pairA8, pairB8, ite_eq_left hlt, h1, h2, h3]
    exact span_out htM (x + 1, y, z) (x + 2, y, z) (x, y, z) hgate
  · intro x y z
    by_cases hxy : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [coK_fixed]
      exact Span_aff (aff_coord _)
    · by_cases h43 : x = 4 ∧ y = 3
      · obtain ⟨rfl, rfl⟩ := h43
        -- the 64 exceptional pairs are standard pairs at (4, 1, z + 20)
        have hz := z.isLt
        have hs0 : 320 * (4 : Fin 5).val + 64 * (1 : Fin 5).val +
            (z + 20).val < 3072 := by
          have h1 : (z + 20).val < 64 := (z + 20).isLt
          omega
        have hs0M : 320 * (4 : Fin 5).val + 64 * (1 : Fin 5).val +
            (z + 20).val < m := by omega
        have hgate : (fun j : Fin m => if j.val < 3072 then
              (fun s => !(r s (pairA8 j.val)) && r s (pairB8 j.val))
              else fun _ => false)
            ⟨320 * (4 : Fin 5).val + 64 * (1 : Fin 5).val + (z + 20).val,
              hs0M⟩ =
            (fun s => !(r s (0, 1, z + 20)) && r s (1, 1, z + 20)) := by
          show (if 320 * (4 : Fin 5).val + 64 * (1 : Fin 5).val +
                (z + 20).val < 3072 then
              (fun s => !(r s (pairA8
                  (320 * (4 : Fin 5).val + 64 * (1 : Fin 5).val +
                    (z + 20).val))) &&
                r s (pairB8
                  (320 * (4 : Fin 5).val + 64 * (1 : Fin 5).val +
                    (z + 20).val))) else fun _ => false) = _
          rw [ite_eq_left hs0]
          obtain ⟨h1, h2, h3⟩ := std_decode (4 : Fin 5) (1 : Fin 5) (z + 20)
          have hlt : 320 * (4 : Fin 5).val + 64 * (1 : Fin 5).val +
              (z + 20).val < 1600 := by
            have h4 : (z + 20).val < 64 := (z + 20).isLt
            omega
          simp only [pairA8, pairB8, ite_eq_left hlt, h1, h2, h3]
          have e1 : (4 : Fin 5) + 1 = 0 := by decide
          have e2 : (4 : Fin 5) + 2 = 1 := by decide
          rw [e1, e2]
        have heq : coK 8 4 3 z =
            (fun s => (r s (4, 3, z) ^^ r s (0, 1, z + 20) ^^
                r s (1, 1, z + 20)) ^^
              (fun j : Fin m => if j.val < 3072 then
                (fun s => !(r s (pairA8 j.val)) && r s (pairB8 j.val))
                else fun _ => false)
                ⟨320 * (4 : Fin 5).val + 64 * (1 : Fin 5).val +
                  (z + 20).val, hs0M⟩ s) := by
          funext s
          rw [hgate]
          show of (4, 3, z) (T^[8] (4, 3, z)) (T^[2 * 8] (4, 3, z)) s = _
          rw [T8_43, T16_43]
          show (r s (4, 3, z) ^^ !(r s (1, 1, z + 20)) &&
              r s (0, 1, z + 20)) =
            ((r s (4, 3, z) ^^ r s (0, 1, z + 20) ^^ r s (1, 1, z + 20)) ^^
              (!(r s (0, 1, z + 20)) && r s (1, 1, z + 20)))
          cases r s (4, 3, z) <;> cases r s (0, 1, z + 20) <;>
            cases r s (1, 1, z + 20) <;> rfl
        rw [heq]
        exact span_out_aff hs0M
          (aff_xor (aff_xor (aff_coord _) (aff_coord _)) (aff_coord _))
      · have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
        have h1 : 1 ≤ 5 * x.val + y.val := by
          cases Nat.eq_zero_or_pos (5 * x.val + y.val) with
          | inl h0 =>
            exfalso
            apply hxy
            constructor <;> apply Fin.ext <;>
              simp only [Fin.val_zero] <;> omega
          | inr hpos => exact hpos
        have h2 : 5 * x.val + y.val ≤ 24 := by omega
        set t' := 64 * (5 * x.val + y.val - 1) + z.val with ht'
        set t := if t' < 1408 then t' else t' - 64 with htdef
        have ht'lt : t' < 1536 := by omega
        have ht'ne : ¬ (1408 ≤ t' ∧ t' < 1472) := by
          intro hcon
          apply h43
          have hx4 : x.val = 4 := by omega
          have hy3 : y.val = 3 := by omega
          exact ⟨Fin.ext hx4, Fin.ext hy3⟩
        have htlt : t < 1472 := by
          by_cases hc : t' < 1408 <;> simp [htdef, hc] <;> omega
        have hgateIdx : 1600 + t < 3072 := by omega
        have hgateIdxM : 1600 + t < m := by omega
        have hopos8 : opos8 t = (x, y, z) := by
          have e1 : (if t < 1408 then t else t + 64) = t' := by
            by_cases hc : t' < 1408
            · have ht1 : t = t' := by simp [htdef, hc]
              simp [ht1, hc]
            · have ht1 : t = t' - 64 := by simp [htdef, hc]
              have ht2 : ¬ t < 1408 := by omega
              simp [ht2]
              omega
          show opos (if t < 1408 then t else t + 64) = (x, y, z)
          rw [e1]
          obtain ⟨h3, h4, h5⟩ := orb_decode z h1 h2
          exact Prod.ext h3 (Prod.ext h4 h5)
        have hgate : (fun j : Fin m => if j.val < 3072 then
              (fun s => !(r s (pairA8 j.val)) && r s (pairB8 j.val))
              else fun _ => false) ⟨1600 + t, hgateIdxM⟩ =
            (fun s => !(r s (T^[8] (x, y, z))) &&
              r s (T^[2 * 8] (x, y, z))) := by
          show (if 1600 + t < 3072 then
              (fun s => !(r s (pairA8 (1600 + t))) &&
                r s (pairB8 (1600 + t))) else fun _ => false) = _
          rw [ite_eq_left hgateIdx]
          have hge : ¬ (1600 + t < 1600) := by omega
          have hsub : 1600 + t - 1600 = t := by omega
          simp only [pairA8, pairB8, ite_eq_right hge, hsub, hopos8]
        exact span_out hgateIdxM (T^[8] (x, y, z)) (T^[2 * 8] (x, y, z))
          (x, y, z) hgate

/-- Circuit computing two families `F 0` and `F 1` jointly. -/
def Cp2 (F : Fin 2 → Fam) (m : Nat) : Prop :=
  ∃ g : Fin m → W,
    (∀ j, ∃ u v, g j = (fun s => u s && v s) ∧
      Span g (fun i => i.val < j.val) u ∧
      Span g (fun i => i.val < j.val) v) ∧
    (∀ i x y z, SpanO g (F i x y z))

theorem cp2_const_iff {F : Fam} {m : Nat} :
    Cp2 (fun _ => F) m ↔ Cp1 F m := by
  constructor
  · rintro ⟨g, hgate, hout⟩
    exact ⟨g, hgate, fun x y z => (hout 0 x y z).toSpan⟩
  · rintro ⟨g, hgate, hout⟩
    exact ⟨g, hgate, fun _ x y z => (hout x y z).toSpanO⟩

theorem cp2_joint_iff {m : Nat} :
    Cp2 (fun i => if i = 0 then cs else coK 8) m ↔ Cp cs (coK 8) m := by
  constructor
  · rintro ⟨g, hgate, hout⟩
    refine ⟨g, hgate, fun x y z => ?_, fun x y z => ?_⟩
    · exact (hout 0 x y z).toSpan
    · exact (hout 1 x y z).toSpan
  · rintro ⟨g, hgate, hout1, hout2⟩
    refine ⟨g, hgate, ?_⟩
    intro i x y z
    by_cases hi : i = 0
    · subst hi
      exact (hout1 x y z).toSpanO
    · have hi1 : i = 1 := by
        apply Fin.ext
        have h1 := i.isLt
        have h2 : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
        omega
      subst hi1
      exact (hout2 x y z).toSpanO

/-- Bit view of an EthLib state: lane `(x, y)`, bit `z`. -/
def eb (A : EthLib.Cryptography.Hash.Keccak.State) : St :=
  fun x y z =>
    (EthLib.Cryptography.Hash.Keccak.State.get A
      (EthLib.Cryptography.Hash.Keccak.laneIndex x y)).toBitVec.getLsbD z.val

/-- The standard chi family `cs` priced jointly below is exactly the
pinned EthLib `chi` layer, bit by bit. -/
theorem cs_ethlib (A : EthLib.Cryptography.Hash.Keccak.State)
    (x y : Fin 5) (z : Fin 64) :
    cs x y z (eb A) =
      eb (EthLib.Cryptography.Hash.Keccak.chi A) x y z := by
  have h : EthLib.Cryptography.Hash.Keccak.State.get
        (EthLib.Cryptography.Hash.Keccak.chi A)
        (EthLib.Cryptography.Hash.Keccak.laneIndex x y) =
      EthLib.Cryptography.Hash.Keccak.State.get A
          (EthLib.Cryptography.Hash.Keccak.laneIndex x y) ^^^
        (~~~EthLib.Cryptography.Hash.Keccak.State.get A
            (EthLib.Cryptography.Hash.Keccak.laneIndex (x + 1) y) &&&
          EthLib.Cryptography.Hash.Keccak.State.get A
            (EthLib.Cryptography.Hash.Keccak.laneIndex (x + 2) y)) := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    interval_cases x <;> interval_cases y <;> rfl
  simp only [cs, of, r, eb, h]
  simp [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not]

theorem cs_ethlib0 (A : EthLib.Cryptography.Hash.Keccak.State) :
    (EthLib.Cryptography.Hash.Keccak.chi A).a0 =
      A.a0 ^^^ (~~~A.a1 &&& A.a2) := by
  cases A
  rfl
/-- Exact AND frontier for orbit-chi at every rho-pi iterate step.

`Bf` is the type of Boolean functions of the 1600-bit state, `RhoPi` is
the FIPS 202 rho-pi bit permutation (lane `(x, y)` moves to
`(y, 2x + 3y)`, bit `z` rotates by the rho offset of the source
lane, encoded in the hexadecimal constant), and `Circ F m` says an
XOR-AND circuit with `m` gates computes both families `F 0` and
`F 1`: each gate is the AND of two affine combinations of the
inputs and earlier gates, and every output bit is an affine
combination of the inputs and the gates (arbitrary depth, sharing
and fan-out, affine operations free).  In the span expressions,
`a` ranges over affine functions and `c` selects gates.

The orbit-chi_k bit at `p` is
`s p xor ((not s (T^k p)) and s (T^(2k) p))`.  For every `k` and
`m`, orbit-chi_k alone is computable iff `0 ≤ m` when
`k ≡ 0 (mod 192)` (the readout is linear), iff `768 ≤ m` when
`k ≡ 96 (mod 192)` (the antipodal collapse: pairs repeat, exactly
half price), and iff `1536 ≤ m` otherwise.  Jointly with the
standard chi layer, orbit-chi_8 is computable iff `3072 ≤ m`:
exactly 64 of its monomial pairs are standard chi pairs (the lane
`(4, 3)` outputs), so sharing saves exactly 64 gates against the
`1600 + 1536` separate price.  The last conjunct anchors the
standard family to the pinned EthLib `chi` on its first row. -/
theorem result :
    let Bf := (Fin 5 → Fin 5 → Fin 64 → Bool) → Bool
    let SpanB := (fun (m : Nat) (g : Fin m → Bf) (b : Nat) (f : Bf) =>
      ∃ c : Nat → Bool, ∃ a : Bf,
        (∀ u v, a (fun i j l => u i j l ^^ v i j l) =
          (a u ^^ a v ^^ a (fun _ _ _ => false))) ∧
        (∀ j' (h : j' < m), c j' = true → j' < b) ∧
        f = (fun x => a x ^^ (List.range m).foldr
          (fun j' acc => (c j' && (if h : j' < m then g ⟨j', h⟩ x else false)) ^^ acc)
          false))
    let RhoPi := (fun p : Fin 5 × Fin 5 × Fin 64 => (Fin.ofNat 5 p.2.1.val, Fin.ofNat 5 (2 * p.1.val + 3 * p.2.1.val), Fin.ofNat 64 (p.2.2.val + (0xe22751be1567773d3eb1be0ad2ac052a43900 / 64 ^ (5 * p.1.val + p.2.1.val)) % 64)))
    let Circ := (fun (F : Fin 2 → Fin 5 → Fin 5 → Fin 64 → Bf) (m : Nat) =>
      ∃ g : Fin m → Bf,
        (∀ j, ∃ u v, g j = (fun s => u s && v s) ∧
          SpanB m g j.val u ∧ SpanB m g j.val v) ∧
        (∀ i x y z, SpanB m g m (F i x y z)))
    (∀ k m, Circ (fun _ => (fun x y z s => let a := (RhoPi^[k] (x, y, z)); let b := (RhoPi^[2 * k] (x, y, z)); s x y z ^^ (!(s a.1 a.2.1 a.2.2) && s b.1 b.2.1 b.2.2))) m ↔
      ((∃ q, k = 192 * q) ∧ 0 ≤ m) ∨
      ((∃ q, k = 192 * q + 96) ∧ 768 ≤ m) ∨
      ((¬ ∃ q, k = 192 * q) ∧ (¬ ∃ q, k = 192 * q + 96) ∧
        1536 ≤ m)) ∧
    (∀ m, Circ (fun i => if i = 0 then (fun x y z s => s x y z ^^ (!(s (x + 1) y z) && s (x + 2) y z)) else (fun x y z s => let a := (RhoPi^[8] (x, y, z)); let b := (RhoPi^[2 * 8] (x, y, z)); s x y z ^^ (!(s a.1 a.2.1 a.2.2) && s b.1 b.2.1 b.2.2))) m ↔ 3072 ≤ m) ∧
    (∀ A : EthLib.Cryptography.Hash.Keccak.State,
      (EthLib.Cryptography.Hash.Keccak.chi A).a0 =
        A.a0 ^^^ (~~~A.a1 &&& A.a2)) := by
  refine ⟨fun k m => ?_, fun m => ?_, fun A => cs_ethlib0 A⟩
  · have h := own_class k m
    constructor
    · rintro ⟨g, hgate, hout⟩
      have hc : Cp1 (coK k) m := by
        refine ⟨g, fun j => ?_, fun x y z => ?_⟩
        · obtain ⟨u, v, hgu, ⟨c1, a1, ha1, hs1, hf1⟩,
            ⟨c2, a2, ha2, hs2, hf2⟩⟩ := hgate j
          exact ⟨u, v, hgu, ⟨c1, a1, ha1, hs1, hf1⟩,
            ⟨c2, a2, ha2, hs2, hf2⟩⟩
        · obtain ⟨c, a, ha, -, hf⟩ := hout 0 x y z
          exact ⟨c, a, ha, fun j' hj _ => by first | exact hj | trivial, hf⟩
      by_cases h0 : ∃ q, k = 192 * q
      · exact Or.inl ⟨h0, (h.1 h0).mp hc⟩
      · by_cases h96 : ∃ q, k = 192 * q + 96
        · exact Or.inr (Or.inl ⟨h96, (h.2.1 h96).mp hc⟩)
        · exact Or.inr (Or.inr ⟨h0, h96, (h.2.2 ⟨h0, h96⟩).mp hc⟩)
    · intro hR
      have hc : Cp1 (coK k) m := by
        rcases hR with ⟨h0, hm⟩ | ⟨h96, hm⟩ | ⟨h0, h96, hm⟩
        · exact (h.1 h0).mpr hm
        · exact (h.2.1 h96).mpr hm
        · exact (h.2.2 ⟨h0, h96⟩).mpr hm
      obtain ⟨g, hgate, hout⟩ := hc
      refine ⟨g, fun j => ?_, fun i x y z => ?_⟩
      · obtain ⟨u, v, hgu, ⟨c1, a1, ha1, hs1, hf1⟩,
          ⟨c2, a2, ha2, hs2, hf2⟩⟩ := hgate j
        exact ⟨u, v, hgu, ⟨c1, a1, ha1, hs1, hf1⟩,
          ⟨c2, a2, ha2, hs2, hf2⟩⟩
      · obtain ⟨c, a, ha, -, hf⟩ := hout x y z
        exact ⟨c, a, ha, fun j' hj _ => by first | exact hj | trivial, hf⟩
  · constructor
    · rintro ⟨g, hgate, hout⟩
      have hc : Cp cs (coK 8) m := by
        refine ⟨g, fun j => ?_, fun x y z => ?_, fun x y z => ?_⟩
        · obtain ⟨u, v, hgu, ⟨c1, a1, ha1, hs1, hf1⟩,
            ⟨c2, a2, ha2, hs2, hf2⟩⟩ := hgate j
          exact ⟨u, v, hgu, ⟨c1, a1, ha1, hs1, hf1⟩,
            ⟨c2, a2, ha2, hs2, hf2⟩⟩
        · obtain ⟨c, a, ha, -, hf⟩ := hout 0 x y z
          exact ⟨c, a, ha, fun j' hj _ => by first | exact hj | trivial, hf⟩
        · obtain ⟨c, a, ha, -, hf⟩ := hout 1 x y z
          exact ⟨c, a, ha, fun j' hj _ => by first | exact hj | trivial, hf⟩
      exact lower_joint8 hc
    · intro hm
      obtain ⟨g, hgate, hout1, hout2⟩ := upper_joint8 hm
      refine ⟨g, fun j => ?_, fun i x y z => ?_⟩
      · obtain ⟨u, v, hgu, ⟨c1, a1, ha1, hs1, hf1⟩,
          ⟨c2, a2, ha2, hs2, hf2⟩⟩ := hgate j
        exact ⟨u, v, hgu, ⟨c1, a1, ha1, hs1, hf1⟩,
          ⟨c2, a2, ha2, hs2, hf2⟩⟩
      · by_cases hi : i = 0
        · subst hi
          obtain ⟨c, a, ha, -, hf⟩ := hout1 x y z
          exact ⟨c, a, ha, fun j' hj _ => by first | exact hj | trivial, hf⟩
        · have hi1 : i = 1 := by
            apply Fin.ext
            have h1 := i.isLt
            have h2 : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
            omega
          subst hi1
          obtain ⟨c, a, ha, -, hf⟩ := hout2 x y z
          exact ⟨c, a, ha, fun j' hj _ => by first | exact hj | trivial, hf⟩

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
open Lean in
partial def exprStats : Expr → Nat × Nat × Nat
  | .app f a => let (x,y,z) := exprStats f; let (x2,y2,z2) := exprStats a
      (x + x2 + 1, y + y2, z + z2)
  | .lam _ t b _ => let (x,y,z) := exprStats t; let (x2,y2,z2) := exprStats b
      (x + x2 + 1, y + y2, z + z2)
  | .forallE _ t b _ => let (x,y,z) := exprStats t; let (x2,y2,z2) := exprStats b
      (x + x2 + 1, y + y2, z + z2)
  | .letE _ t v b _ => let (x,y,z) := exprStats t; let (x2,y2,z2) := exprStats v
      let (x3,y3,z3) := exprStats b; (x + x2 + x3 + 1, y + y2 + y3, z + z2 + z3)
  | .const n _ => (1, 1, n.toString.length)
  | .proj _ _ e => let (x,y,z) := exprStats e; (x + 1, y, z)
  | .mdata _ e => exprStats e
  | _ => (1, 0, 0)
open Lean Elab Command in
elab "#canon_size" n:ident : command => do
  let env ← getEnv
  match env.find? n.getId with
  | some info =>
      logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
      logInfo m!"CANON_STATS nodes/consts/constbytes {exprStats info.type}"
      match info.type with
      | .letE _ _ v1 (.letE _ _ v2 (.letE _ _ v3 (.letE _ _ v4 body _) _) _) _ =>
          logInfo m!"CANON_LETS W {canonSize v1} SP {canonSize v2} T {canonSize v3} CP {canonSize v4} BODY {canonSize body}"
          match body with
          | .app (.app _ own) rest =>
              logInfo m!"CANON_BODY own {canonSize own} rest {canonSize rest}"
              match rest with
              | .app (.app _ joint) anchor =>
                  logInfo m!"CANON_BODY joint {canonSize joint} anchor {canonSize anchor}"
              | _ => logInfo "CANON_BODY rest none"
          | _ => logInfo "CANON_BODY none"
      | _ => logInfo "CANON_PART none"
  | none => logError m!"not found {n.getId}"
#canon_size Contribution.result
