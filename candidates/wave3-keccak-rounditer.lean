import EthLib.Cryptography.Proofs.Models.KeccakBits
import Mathlib.Tactic

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Contribution

open EthLib.Cryptography.Models.KeccakBits

/-- The pinned EthLib bit-model Keccak state. -/
abbrev St := EthLib.Cryptography.Models.KeccakBits.State

/-- Bitwise XOR of two states. -/
def xorS (A D : St) : St := fun x y z => Bool.xor (A x y z) (D x y z)

/-- A direction supported on the slice `z = 0`. -/
def SliceDir (D : St) : Prop := ∀ x y z, z ≠ 0 → D x y z = false

/-- Directional derivative of a Boolean state function. -/
def deriv (D : St) (f : St → Bool) : St → Bool :=
  fun A => Bool.xor (f (xorS A D)) (f A)

/-- Slice-degree at most `n`: every `(n+1)`-fold derivative along
slice-supported directions vanishes. Degree `0` means invariant
under every slice-supported shift. -/
def DegS : Nat → (St → Bool) → Prop
  | 0, f => ∀ D, SliceDir D → ∀ A, deriv D f A = false
  | n + 1, f => ∀ D, SliceDir D → DegS n (deriv D f)

theorem xorS_comm (A D : St) : xorS A D = xorS D A := by
  funext x y z
  simp only [xorS]
  cases A x y z <;> cases D x y z <;> rfl

theorem xorS_assoc (A D E : St) : xorS (xorS A D) E = xorS A (xorS D E) := by
  funext x y z
  simp only [xorS]
  cases A x y z <;> cases D x y z <;> cases E x y z <;> rfl

theorem degS_succ {n : Nat} {f : St → Bool} (h : DegS n f) :
    DegS (n + 1) f := by
  induction n generalizing f with
  | zero =>
    intro D hD E hE A
    have h1 : deriv D f (xorS A E) = false := h D hD _
    have h2 : deriv D f A = false := h D hD _
    show Bool.xor (deriv D f (xorS A E)) (deriv D f A) = false
    simp [h1, h2]
  | succ n ih =>
    intro D hD
    exact ih (h D hD)

theorem degS_mono {m n : Nat} (hmn : m ≤ n) {f : St → Bool}
    (h : DegS m f) : DegS n f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact h
  | succ n ih =>
    by_cases hm : m ≤ n
    · exact degS_succ (ih hm)
    · have hm' : m = n + 1 := by omega
      subst hm'
      exact h

theorem degS_xor {n : Nat} {f g : St → Bool} (hf : DegS n f)
    (hg : DegS n g) : DegS n (fun A => Bool.xor (f A) (g A)) := by
  induction n generalizing f g with
  | zero =>
    intro D hD A
    have h1 := hf D hD A
    have h2 := hg D hD A
    simp only [deriv] at h1 h2 ⊢
    cases hf1 : f (xorS A D) <;> cases hg1 : g (xorS A D) <;>
      cases hf2 : f A <;> cases hg2 : g A <;> simp_all
  | succ n ih =>
    intro D hD
    have heq : deriv D (fun A => Bool.xor (f A) (g A)) =
        fun A => Bool.xor (deriv D f A) (deriv D g A) := by
      funext A
      simp only [deriv]
      cases f (xorS A D) <;> cases g (xorS A D) <;> cases f A <;>
        cases g A <;> rfl
    rw [heq]
    exact ih (hf D hD) (hg D hD)

theorem degS_const (n : Nat) (c : Bool) : DegS n (fun _ => c) := by
  induction n with
  | zero =>
    intro D _ A
    simp [deriv]
  | succ n ih => exact degS_succ ih

theorem degS_not {n : Nat} {f : St → Bool} (hf : DegS n f) :
    DegS n (fun A => !f A) := by
  have heq : (fun A => !f A) = fun A => Bool.xor true (f A) := by
    funext A
    cases f A <;> rfl
  rw [heq]
  exact degS_xor (degS_const n true) hf

theorem degS_xor_const {n : Nat} {f : St → Bool} (hf : DegS n f)
    (c : Bool) : DegS n (fun A => Bool.xor (f A) c) :=
  degS_xor hf (degS_const n c)

theorem degS_xor_le {a b c : Nat} (hac : a ≤ c) (hbc : b ≤ c)
    {f g : St → Bool} (hf : DegS a f) (hg : DegS b g) :
    DegS c (fun A => Bool.xor (f A) (g A)) :=
  degS_xor (degS_mono hac hf) (degS_mono hbc hg)

theorem degS_shift {n : Nat} {f : St → Bool} (hf : DegS n f)
    (D : St) : DegS n (fun A => f (xorS A D)) := by
  induction n generalizing f with
  | zero =>
    intro E hE A
    have hcomm : xorS (xorS A E) D = xorS (xorS A D) E := by
      rw [xorS_assoc, xorS_comm E D, ← xorS_assoc]
    have h := hf E hE (xorS A D)
    simp only [deriv] at h ⊢
    rw [hcomm]
    exact h
  | succ n ih =>
    intro E hE
    have heq : deriv E (fun A => f (xorS A D)) =
        fun A => deriv E f (xorS A D) := by
      funext A
      simp only [deriv]
      have hcomm : xorS (xorS A E) D = xorS (xorS A D) E := by
        rw [xorS_assoc, xorS_comm E D, ← xorS_assoc]
      rw [hcomm]
    rw [heq]
    exact ih (hf E hE)

theorem degS_and_aux : ∀ (k m n : Nat) (f g : St → Bool),
    m + n = k → DegS m f → DegS n g →
    DegS k (fun A => f A && g A) := by
  intro k
  induction k with
  | zero =>
    intro m n f g hmn hf hg
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm
    subst hn
    intro D hD A
    have h1 := hf D hD A
    have h2 := hg D hD A
    simp only [deriv] at h1 h2 ⊢
    cases hf1 : f (xorS A D) <;> cases hg1 : g (xorS A D) <;>
      cases hf2 : f A <;> cases hg2 : g A <;> simp_all
  | succ k ih =>
    intro m n f g hmn hf hg
    cases m with
    | zero =>
      intro D hD
      have hderiv : deriv D (fun A => f A && g A) =
          fun A => f A && deriv D g A := by
        funext A
        have h1 := hf D hD A
        simp only [deriv] at h1 ⊢
        cases hf1 : f (xorS A D) <;> cases hg1 : g (xorS A D) <;>
          cases hf2 : f A <;> cases hg2 : g A <;> simp_all
      rw [hderiv]
      cases n with
      | zero =>
        have hk : k = 0 := by omega
        subst hk
        intro E hE A
        have h2 := hg E hE A
        have h1 := hf E hE A
        simp only [deriv] at h1 h2 ⊢
        cases hf1 : f (xorS A E) <;> cases hg1 : g (xorS A E) <;>
          cases hf2 : f A <;> cases hg2 : g A <;> simp_all
      | succ n =>
        exact ih 0 n f (deriv D g) (by omega) hf (hg D hD)
    | succ m =>
      cases n with
      | zero =>
        intro D hD
        have hderiv : deriv D (fun A => f A && g A) =
            fun A => deriv D f A && g A := by
          funext A
          have h2 := hg D hD A
          simp only [deriv] at h2 ⊢
          cases hf1 : f (xorS A D) <;> cases hg1 : g (xorS A D) <;>
            cases hf2 : f A <;> cases hg2 : g A <;> simp_all
        rw [hderiv]
        exact ih m 0 (deriv D f) g (by omega) (hf D hD) hg
      | succ n =>
        intro D hD
        have hderiv : deriv D (fun A => f A && g A) =
            fun A => Bool.xor (deriv D f A && g (xorS A D))
              (f A && deriv D g A) := by
          funext A
          simp only [deriv]
          cases f (xorS A D) <;> cases g (xorS A D) <;> cases f A <;>
            cases g A <;> rfl
        rw [hderiv]
        have h1 : DegS k (fun A => deriv D f A && g (xorS A D)) :=
          ih m (n + 1) _ _ (by omega) (hf D hD) (degS_shift hg D)
        have h2 : DegS k (fun A => f A && deriv D g A) :=
          ih (m + 1) n _ _ (by omega) hf (hg D hD)
        exact degS_xor h1 h2

theorem degS_and {m n : Nat} {f g : St → Bool} (hf : DegS m f)
    (hg : DegS n g) : DegS (m + n) (fun A => f A && g A) :=
  degS_and_aux (m + n) m n f g rfl hf hg

/-- Iterated cube sum along a list of directions. -/
def cubeSum : List St → (St → Bool) → St → Bool
  | [], f, A => f A
  | D :: ds, f, A => cubeSum ds (deriv D f) A

theorem cubeSum_eq_false {n : Nat} {f : St → Bool} (hf : DegS n f) :
    ∀ (ds : List St), ds.length = n + 1 → (∀ D ∈ ds, SliceDir D) →
      ∀ A, cubeSum ds f A = false := by
  induction n generalizing f with
  | zero =>
    intro ds hlen hds A
    match ds with
    | [D] =>
      exact hf D (hds D (by simp)) A
    | [] => simp at hlen
    | _ :: _ :: _ => simp at hlen
  | succ n ih =>
    intro ds hlen hds A
    match ds with
    | [] => simp at hlen
    | D :: ds =>
      have hlen' : ds.length = n + 1 := by simpa using hlen
      exact ih (hf D (hds D (by simp))) ds hlen'
        (fun E hE => hds E (List.mem_cons_of_mem D hE)) A

theorem deriv_comm (D E : St) (f : St → Bool) :
    deriv E (deriv D f) = deriv D (deriv E f) := by
  funext A
  simp only [deriv]
  have hcomm : xorS (xorS A E) D = xorS (xorS A D) E := by
    rw [xorS_assoc, xorS_comm E D, ← xorS_assoc]
  rw [hcomm]
  cases f (xorS (xorS A D) E) <;> cases f (xorS A D) <;>
    cases f (xorS A E) <;> cases f A <;> rfl

theorem cubeSum_deriv (ds : List St) (D : St) (f : St → Bool)
    (A : St) :
    cubeSum ds (deriv D f) A =
      Bool.xor (cubeSum ds f (xorS A D)) (cubeSum ds f A) := by
  induction ds generalizing f A with
  | nil => rfl
  | cons E ds ih =>
    show cubeSum ds (deriv E (deriv D f)) A = _
    rw [deriv_comm D E f, ih (deriv E f) A]
    rfl

theorem foldr_eq_cubeSum (ds : List St) (f : St → Bool) (A : St) :
    ds.foldr (fun D g B =>
        Bool.xor (g (fun a b c => Bool.xor (B a b c) (D a b c)))
          (g B)) f A = cubeSum ds f A := by
  induction ds generalizing f A with
  | nil => rfl
  | cons D ds ih =>
    show Bool.xor
        ((ds.foldr _ f) (fun a b c => Bool.xor (A a b c) (D a b c)))
        ((ds.foldr _ f) A) = cubeSum ds (deriv D f) A
    rw [ih f (fun a b c => Bool.xor (A a b c) (D a b c)), ih f A,
      cubeSum_deriv ds D f A]
    rfl

/-! ## The single-quadratic-factor representation

After one round, exactly one output bit, `q` at `(0, 0, 44)`, can
have slice-degree two; every other bit has slice-degree at most
one.  Every later bit is therefore of the form `a xor (q && b)`
with controlled slice-degrees of `a` and `b`.  The point is that
`q && q = q`: multiplying two such forms never pays the degree of
`q` twice, which is exactly where the plain degree profile loses
one and only gives six for three rounds. -/

/-- `f = a xor (q && b)` with `DegS m a` and `DegS n b`. -/
def Rep (q : St → Bool) (m n : Nat) (f : St → Bool) : Prop :=
  ∃ a b, DegS m a ∧ DegS n b ∧
    ∀ A, f A = Bool.xor (a A) (q A && b A)

theorem rep_mono {q : St → Bool} {m m' n n' : Nat} (hm : m ≤ m')
    (hn : n ≤ n') {f : St → Bool} (h : Rep q m n f) :
    Rep q m' n' f := by
  obtain ⟨a, b, ha, hb, hf⟩ := h
  exact ⟨a, b, degS_mono hm ha, degS_mono hn hb, hf⟩

theorem rep_of_degS {q : St → Bool} {m n : Nat} {f : St → Bool}
    (hf : DegS m f) : Rep q m n f :=
  ⟨f, fun _ => false, hf, degS_const n false, fun A => by
    dsimp only
    cases f A <;> cases q A <;> rfl⟩

theorem rep_self {q : St → Bool} {m n : Nat} : Rep q m n q :=
  ⟨fun _ => false, fun _ => true, degS_const m false,
    degS_const n true, fun A => by cases q A <;> rfl⟩

theorem rep_xor {q : St → Bool} {m n : Nat} {f g : St → Bool}
    (hf : Rep q m n f) (hg : Rep q m n g) :
    Rep q m n (fun A => Bool.xor (f A) (g A)) := by
  obtain ⟨a, b, ha, hb, hfe⟩ := hf
  obtain ⟨c, d, hc, hd, hge⟩ := hg
  refine ⟨fun A => Bool.xor (a A) (c A),
    fun A => Bool.xor (b A) (d A), degS_xor ha hc, degS_xor hb hd,
    fun A => ?_⟩
  dsimp only
  rw [hfe A, hge A]
  cases q A <;> cases a A <;> cases b A <;> cases c A <;>
    cases d A <;> rfl

theorem rep_not {q : St → Bool} {m n : Nat} {f : St → Bool}
    (hf : Rep q m n f) : Rep q m n (fun A => !f A) := by
  obtain ⟨a, b, ha, hb, hfe⟩ := hf
  refine ⟨fun A => !a A, b, degS_not ha, hb, fun A => ?_⟩
  dsimp only
  rw [hfe A]
  cases q A <;> cases a A <;> cases b A <;> rfl

theorem rep_xor_const {q : St → Bool} {m n : Nat} {f : St → Bool}
    (hf : Rep q m n f) (c : Bool) :
    Rep q m n (fun A => Bool.xor (f A) c) := by
  obtain ⟨a, b, ha, hb, hfe⟩ := hf
  refine ⟨fun A => Bool.xor (a A) c, b, degS_xor_const ha c, hb,
    fun A => ?_⟩
  dsimp only
  rw [hfe A]
  cases q A <;> cases a A <;> cases b A <;> cases c <;> rfl

/-- Multiplying two represented forms: the `q && q` term collapses
to `q`, so the new `b`-part has degree at most `m + n`, not
`2 + 2 * n`. -/
theorem rep_and {q : St → Bool} {m n : Nat} (hnm : n ≤ m)
    {f g : St → Bool} (hf : Rep q m n f) (hg : Rep q m n g) :
    Rep q (m + m) (m + n) (fun A => f A && g A) := by
  obtain ⟨a, b, ha, hb, hfe⟩ := hf
  obtain ⟨c, d, hc, hd, hge⟩ := hg
  refine ⟨fun A => a A && c A,
    fun A => Bool.xor (Bool.xor (a A && d A) (b A && c A))
      (b A && d A),
    degS_and ha hc, ?_, fun A => ?_⟩
  · exact degS_xor_le (a := m + n) (b := n + n) (c := m + n)
      (by omega) (by omega)
      (degS_xor_le (a := m + n) (b := n + m) (c := m + n)
        (by omega) (by omega)
        (degS_and ha hd) (degS_and hb hc))
      (degS_mono (by omega) (degS_and hb hd))
  · dsimp only
    rw [hfe A, hge A]
    cases q A <;> cases a A <;> cases b A <;> cases c A <;>
      cases d A <;> rfl

theorem degS_of_rep {q : St → Bool} (hq : DegS 2 q)
    {m n : Nat} {f : St → Bool} (h : Rep q m n f) :
    DegS (max m (2 + n)) f := by
  obtain ⟨a, b, ha, hb, hf⟩ := h
  have heq : f = fun A => Bool.xor (a A) (q A && b A) := funext hf
  rw [heq]
  exact degS_xor_le (le_max_left _ _) (le_max_right _ _) ha
    (degS_and hq hb)

/-! ## Slice-degree profile of the first round -/

/-- The FIPS 202 rho offsets in natural-number coordinates. -/
def rhoTabN (x y : Nat) : Nat :=
  if x = 0 ∧ y = 0 then 0 else if x = 0 ∧ y = 1 then 36
  else if x = 0 ∧ y = 2 then 3 else if x = 0 ∧ y = 3 then 41
  else if x = 0 ∧ y = 4 then 18 else if x = 1 ∧ y = 0 then 1
  else if x = 1 ∧ y = 1 then 44 else if x = 1 ∧ y = 2 then 10
  else if x = 1 ∧ y = 3 then 45 else if x = 1 ∧ y = 4 then 2
  else if x = 2 ∧ y = 0 then 62 else if x = 2 ∧ y = 1 then 6
  else if x = 2 ∧ y = 2 then 43 else if x = 2 ∧ y = 3 then 15
  else if x = 2 ∧ y = 4 then 61 else if x = 3 ∧ y = 0 then 28
  else if x = 3 ∧ y = 1 then 55 else if x = 3 ∧ y = 2 then 25
  else if x = 3 ∧ y = 3 then 21 else if x = 3 ∧ y = 4 then 56
  else if x = 4 ∧ y = 0 then 27 else if x = 4 ∧ y = 1 then 20
  else if x = 4 ∧ y = 2 then 39 else if x = 4 ∧ y = 3 then 8
  else 14

theorem rhoOffset_tabN : ∀ x y : Fin 5,
    rhoOffset x y = rhoTabN x.val y.val := by decide

/-- Degree profile of a theta column parity. -/
def colProf (p : Fin 5 → Fin 5 → Fin 64 → Nat) (u : Fin 5)
    (w : Fin 64) : Nat :=
  p u 0 w ⊔ p u 1 w ⊔ p u 2 w ⊔ p u 3 w ⊔ p u 4 w

/-- Degree profile after theta. -/
def profTheta (p : Fin 5 → Fin 5 → Fin 64 → Nat) (x y : Fin 5)
    (z : Fin 64) : Nat :=
  p x y z ⊔ (colProf p (xy (x.val + 4)) z ⊔
    colProf p (xy (x.val + 1)) (zcoord (z.val + 63)))

/-- Degree profile after the linear layer `pi ∘ rho ∘ theta`. -/
def profLambda (p : Fin 5 → Fin 5 → Fin 64 → Nat) (X Y : Fin 5)
    (z : Fin 64) : Nat :=
  profTheta p (xy (X.val + 3 * Y.val)) X
    (zcoord (z.val + 64 - rhoTabN (xy (X.val + 3 * Y.val)).val X.val))

/-- Degree profile after one full round. -/
def profRound (p : Fin 5 → Fin 5 → Fin 64 → Nat) (x y : Fin 5)
    (z : Fin 64) : Nat :=
  profLambda p x y z ⊔
    (profLambda p (xy (x.val + 1)) y z +
      profLambda p (xy (x.val + 2)) y z)

def colProfN (p : Nat → Nat → Nat → Nat) (u w : Nat) : Nat :=
  p u 0 w ⊔ p u 1 w ⊔ p u 2 w ⊔ p u 3 w ⊔ p u 4 w

def profThetaN (p : Nat → Nat → Nat → Nat) (x y z : Nat) : Nat :=
  p x y z ⊔ (colProfN p ((x + 4) % 5) z ⊔
    colProfN p ((x + 1) % 5) ((z + 63) % 64))

def profLambdaN (p : Nat → Nat → Nat → Nat) (X Y z : Nat) : Nat :=
  profThetaN p ((X + 3 * Y) % 5) X
    ((z + 64 - rhoTabN ((X + 3 * Y) % 5) X) % 64)

def profRoundN (p : Nat → Nat → Nat → Nat) (x y z : Nat) : Nat :=
  profLambdaN p x y z ⊔
    (profLambdaN p ((x + 1) % 5) y z +
      profLambdaN p ((x + 2) % 5) y z)

theorem profRound_eq_N (pN : Nat → Nat → Nat → Nat) (x y : Fin 5)
    (z : Fin 64) :
    profRound (fun u v w => pN u.val v.val w.val) x y z =
      profRoundN pN x.val y.val z.val := by
  simp only [profRound, profLambda, profTheta, profRoundN,
    profLambdaN, profThetaN, colProf, colProfN, xy, zcoord]
  rfl

/-- Input profile: a coordinate bit has slice-degree `1` on the
slice `z = 0` and `0` off it. -/
def p0N (_x _y z : Nat) : Nat := if z = 0 then 1 else 0

/-- First-round profile: slice-degree at most `1`, except the
single bit `(0, 0, 44)` where both chi factors are slice-active. -/
def p1N (x y z : Nat) : Nat :=
  if x = 0 ∧ y = 0 ∧ z = 44 then 2 else 1

theorem profRound_p0_le : ∀ x, x < 5 → ∀ y, y < 5 → ∀ z, z < 64 →
    profRoundN p0N x y z ≤ p1N x y z := by decide

theorem degS_coord (x y : Fin 5) (z : Fin 64) :
    DegS (p0N x.val y.val z.val) (fun A => A x y z) := by
  by_cases hz : z = 0
  · have hval : p0N x.val y.val z.val = 1 := by simp [p0N, hz]
    rw [hval]
    intro D _hD E _hE A
    simp only [deriv, xorS]
    cases D x y z <;> cases E x y z <;> cases A x y z <;> rfl
  · have hval : p0N x.val y.val z.val = 0 := by
      simp [p0N, show z.val ≠ 0 from fun h => hz (Fin.ext h)]
    rw [hval]
    intro D hD A
    simp [deriv, xorS, hD x y z hz]

theorem degS_theta {B : St → St} {p : Fin 5 → Fin 5 → Fin 64 → Nat}
    (hB : ∀ u v w, DegS (p u v w) (fun A => B A u v w))
    (x y : Fin 5) (z : Fin 64) :
    DegS (profTheta p x y z) (fun A => theta (B A) x y z) := by
  have hcol : ∀ (u : Fin 5) (w : Fin 64),
      DegS (colProf p u w) (fun A => column (B A) u w) := by
    intro u w
    have heq : (fun A => column (B A) u w) =
        fun A => Bool.xor (Bool.xor (Bool.xor (Bool.xor (B A u 0 w)
          (B A u 1 w)) (B A u 2 w)) (B A u 3 w)) (B A u 4 w) := rfl
    rw [heq]
    unfold colProf
    exact degS_xor_le le_sup_left le_sup_right
      (degS_xor_le le_sup_left le_sup_right
        (degS_xor_le le_sup_left le_sup_right
          (degS_xor_le le_sup_left le_sup_right (hB u 0 w)
            (hB u 1 w)) (hB u 2 w)) (hB u 3 w)) (hB u 4 w)
  have heq : (fun A => theta (B A) x y z) =
      fun A => Bool.xor (B A x y z)
        (Bool.xor (column (B A) (xy (x.val + 4)) z)
          (column (B A) (xy (x.val + 1)) (zcoord (z.val + 63)))) :=
    rfl
  rw [heq]
  unfold profTheta
  exact degS_xor_le le_sup_left le_sup_right (hB x y z)
    (degS_xor_le le_sup_left le_sup_right
      (hcol (xy (x.val + 4)) z)
      (hcol (xy (x.val + 1)) (zcoord (z.val + 63))))

theorem degS_lambda {B : St → St} {p : Fin 5 → Fin 5 → Fin 64 → Nat}
    (hB : ∀ u v w, DegS (p u v w) (fun A => B A u v w))
    (X Y : Fin 5) (z : Fin 64) :
    DegS (profLambda p X Y z)
      (fun A => pi (rho (theta (B A))) X Y z) := by
  have heq : (fun A => pi (rho (theta (B A))) X Y z) =
      fun A => theta (B A) (xy (X.val + 3 * Y.val)) X
        (zcoord (z.val + 64 -
          rhoOffset (xy (X.val + 3 * Y.val)) X)) := rfl
  rw [heq, rhoOffset_tabN]
  exact degS_theta hB _ _ _

theorem degS_round_prof {B : St → St}
    {p : Fin 5 → Fin 5 → Fin 64 → Nat}
    (hB : ∀ u v w, DegS (p u v w) (fun A => B A u v w)) (ir : Nat)
    (x y : Fin 5) (z : Fin 64) :
    DegS (profRound p x y z) (fun A => round ir (B A) x y z) := by
  have hchi : DegS (profRound p x y z)
      (fun A => chi (pi (rho (theta (B A)))) x y z) := by
    have heq : (fun A => chi (pi (rho (theta (B A)))) x y z) =
        fun A => Bool.xor (pi (rho (theta (B A))) x y z)
          ((!pi (rho (theta (B A))) (xy (x.val + 1)) y z) &&
            pi (rho (theta (B A))) (xy (x.val + 2)) y z) := rfl
    rw [heq]
    unfold profRound
    exact degS_xor_le le_sup_left le_sup_right (degS_lambda hB x y z)
      (degS_and (degS_not (degS_lambda hB (xy (x.val + 1)) y z))
        (degS_lambda hB (xy (x.val + 2)) y z))
  have heq : (fun A => round ir (B A) x y z) =
      fun A => Bool.xor (chi (pi (rho (theta (B A)))) x y z)
        (if x.val = 0 ∧ y.val = 0 then roundConstantBit ir z
          else false) := by
    funext A
    show iota ir (chi (pi (rho (theta (B A))))) x y z = _
    unfold iota
    by_cases h : x.val = 0 ∧ y.val = 0 <;>
      simp only [h, true_and, ↓reduceIte, Bool.xor_false]
  rw [heq]
  exact degS_xor_const hchi _

/-- After one round, every bit has the first-round slice profile. -/
theorem degS_round1 (ir : Nat) (x y : Fin 5) (z : Fin 64) :
    DegS (p1N x.val y.val z.val) (fun A => round ir A x y z) := by
  have h := degS_round_prof (B := fun A => A)
    (p := fun u v w => p0N u.val v.val w.val)
    (fun u v w => degS_coord u v w) ir x y z
  rw [profRound_eq_N] at h
  exact degS_mono (profRound_p0_le x.val x.isLt y.val y.isLt z.val
    z.isLt) h

/-! ## Representation through the rounds -/

theorem rep_theta {q : St → Bool} {m n : Nat} {B : St → St}
    (hB : ∀ u v w, Rep q m n (fun A => B A u v w))
    (x y : Fin 5) (z : Fin 64) :
    Rep q m n (fun A => theta (B A) x y z) := by
  have hcol : ∀ (u : Fin 5) (w : Fin 64),
      Rep q m n (fun A => column (B A) u w) := by
    intro u w
    have heq : (fun A => column (B A) u w) =
        fun A => Bool.xor (Bool.xor (Bool.xor (Bool.xor (B A u 0 w)
          (B A u 1 w)) (B A u 2 w)) (B A u 3 w)) (B A u 4 w) := rfl
    rw [heq]
    exact rep_xor (rep_xor (rep_xor (rep_xor (hB u 0 w) (hB u 1 w))
      (hB u 2 w)) (hB u 3 w)) (hB u 4 w)
  have heq : (fun A => theta (B A) x y z) =
      fun A => Bool.xor (B A x y z)
        (Bool.xor (column (B A) (xy (x.val + 4)) z)
          (column (B A) (xy (x.val + 1)) (zcoord (z.val + 63)))) :=
    rfl
  rw [heq]
  exact rep_xor (hB x y z)
    (rep_xor (hcol (xy (x.val + 4)) z)
      (hcol (xy (x.val + 1)) (zcoord (z.val + 63))))

theorem rep_lambda {q : St → Bool} {m n : Nat} {B : St → St}
    (hB : ∀ u v w, Rep q m n (fun A => B A u v w))
    (X Y : Fin 5) (z : Fin 64) :
    Rep q m n (fun A => pi (rho (theta (B A))) X Y z) := by
  have heq : (fun A => pi (rho (theta (B A))) X Y z) =
      fun A => theta (B A) (xy (X.val + 3 * Y.val)) X
        (zcoord (z.val + 64 -
          rhoOffset (xy (X.val + 3 * Y.val)) X)) := rfl
  rw [heq]
  exact rep_theta hB _ _ _

/-- One round sends `Rep q m n` bits to `Rep q (m+m) (m+n)` bits. -/
theorem rep_round {q : St → Bool} {m n : Nat} (hnm : n ≤ m)
    {B : St → St}
    (hB : ∀ u v w, Rep q m n (fun A => B A u v w)) (ir : Nat)
    (x y : Fin 5) (z : Fin 64) :
    Rep q (m + m) (m + n) (fun A => round ir (B A) x y z) := by
  have hchi : Rep q (m + m) (m + n)
      (fun A => chi (pi (rho (theta (B A)))) x y z) := by
    have heq : (fun A => chi (pi (rho (theta (B A)))) x y z) =
        fun A => Bool.xor (pi (rho (theta (B A))) x y z)
          ((!pi (rho (theta (B A))) (xy (x.val + 1)) y z) &&
            pi (rho (theta (B A))) (xy (x.val + 2)) y z) := rfl
    rw [heq]
    exact rep_xor
      (rep_mono (by omega) (by omega) (rep_lambda hB x y z))
      (rep_and hnm (rep_not (rep_lambda hB (xy (x.val + 1)) y z))
        (rep_lambda hB (xy (x.val + 2)) y z))
  have heq : (fun A => round ir (B A) x y z) =
      fun A => Bool.xor (chi (pi (rho (theta (B A)))) x y z)
        (if x.val = 0 ∧ y.val = 0 then roundConstantBit ir z
          else false) := by
    funext A
    show iota ir (chi (pi (rho (theta (B A))))) x y z = _
    unfold iota
    by_cases h : x.val = 0 ∧ y.val = 0 <;>
      simp only [h, true_and, ↓reduceIte, Bool.xor_false]
  rw [heq]
  exact rep_xor_const hchi _

/-- Every first-round bit is `Rep q 1 0`, where `q` is the unique
slice-degree-two first-round bit at `(0, 0, 44)`. -/
theorem rep_round1 (ir : Nat) (x y : Fin 5) (z : Fin 64) :
    Rep (fun A => round ir A 0 0 44) 1 0
      (fun A => round ir A x y z) := by
  by_cases hxyz : x = 0 ∧ y = 0 ∧ z = 44
  · obtain ⟨hx, hy, hz⟩ := hxyz
    subst hx
    subst hy
    subst hz
    exact rep_self
  · have hdeg : DegS 1 (fun A => round ir A x y z) := by
      have h := degS_round1 ir x y z
      have hval : p1N x.val y.val z.val = 1 := by
        unfold p1N
        rw [if_neg]
        rintro ⟨hx, hy, hz⟩
        apply hxyz
        exact ⟨Fin.ext hx, Fin.ext hy, Fin.ext hz⟩
      rw [hval] at h
      exact h
    exact rep_of_degS hdeg

/-- Every three-round output bit has slice-degree at most five:
`Rep q 1 0` after round one, `Rep q 2 1` after round two,
`Rep q 4 3` after round three, and `DegS 2 q` gives
`max 4 (2 + 3) = 5`. -/
theorem degS_round3 (ir1 ir2 ir3 : Nat) (x y : Fin 5) (z : Fin 64) :
    DegS 5 (fun A => round ir3 (round ir2 (round ir1 A)) x y z) := by
  have hq : DegS 2 (fun A => round ir1 A 0 0 44) := by
    have h := degS_round1 ir1 0 0 44
    have hval : p1N (0 : Fin 5).val (0 : Fin 5).val
        (44 : Fin 64).val = 2 := by decide
    rw [hval] at h
    exact h
  have h2 : ∀ u v w, Rep (fun A => round ir1 A 0 0 44) 2 1
      (fun A => round ir2 (round ir1 A) u v w) := by
    intro u v w
    have h := rep_round (m := 1) (n := 0) (by omega)
      (B := fun A => round ir1 A)
      (fun u v w => rep_round1 ir1 u v w) ir2 u v w
    exact h
  have h3 : Rep (fun A => round ir1 A 0 0 44) 4 3
      (fun A => round ir3 (round ir2 (round ir1 A)) x y z) := by
    have h := rep_round (m := 2) (n := 1) (by omega)
      (B := fun A => round ir2 (round ir1 A)) h2 ir3 x y z
    exact h
  have h := degS_of_rep hq h3
  exact h

/-- Exact three-round Keccak slice-degree frontier: for any three
consecutive rounds in the pinned EthLib bit model (arbitrary round
indices, hence arbitrary iota constants), every six-cube of
directions supported on the slice `z = 0` has vanishing cube sum
on every output bit, at every base point; and five is attained:
the five basis directions of the row `y = 0` on the slice give
cube sum `true` at output `(0, 0, 0)` from the zero base over
rounds `0, 1, 2`.  So the slice-degree of a three-round output
bit is exactly five, not six. -/
theorem result :
    (∀ (ds : List State) (ir1 ir2 ir3 : Nat) (A : State)
        (x y : Fin 5) (z : Fin 64),
      ds.length = 6 →
      (∀ D ∈ ds, ∀ a b c, c ≠ 0 → D a b c = false) →
      ds.foldr (fun D g B =>
          Bool.xor (g (fun a b c => Bool.xor (B a b c) (D a b c)))
            (g B))
        (fun B => round ir3 (round ir2 (round ir1 B)) x y z) A =
        false)
    ∧ (∃ (ds : List State) (A : State) (x y : Fin 5) (z : Fin 64),
      ds.length = 5 ∧
      (∀ D ∈ ds, ∀ a b c, c ≠ 0 → D a b c = false) ∧
      ds.foldr (fun D g B =>
          Bool.xor (g (fun a b c => Bool.xor (B a b c) (D a b c)))
            (g B))
        (fun B => round 2 (round 1 (round 0 B)) x y z) A = true) := by
  constructor
  · intro ds ir1 ir2 ir3 A x y z hlen hds
    rw [foldr_eq_cubeSum]
    exact cubeSum_eq_false (degS_round3 ir1 ir2 ir3 x y z) ds hlen
      (fun D hD => hds D hD) A
  · refine ⟨[fun a b c => decide (a = 0 ∧ b = 0 ∧ c = 0),
      fun a b c => decide (a = 1 ∧ b = 0 ∧ c = 0),
      fun a b c => decide (a = 2 ∧ b = 0 ∧ c = 0),
      fun a b c => decide (a = 3 ∧ b = 0 ∧ c = 0),
      fun a b c => decide (a = 4 ∧ b = 0 ∧ c = 0)],
      fun _ _ _ => false, 0, 0, 0, rfl, ?_, ?_⟩
    · intro D hD a b c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl <;> simp [hc]
    · decide +kernel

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
