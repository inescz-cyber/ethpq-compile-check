import EthLib.Cryptography.Proofs.Models.KeccakBits
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

open EthLib.Cryptography.Models.KeccakBits
namespace Contribution
set_option linter.unusedSimpArgs false
abbrev B:=Fin 5→Bool
def X{n:Nat}(g:Fin n→Bool):Bool:=((List.finRange n).map g).foldr Bool.xor false
theorem px {ι : Type} (l : List ι) (g h : ι -> Bool) :
   (l.map fun i => (g i ^^ h i)).foldr (· ^^ ·) false
     = ((l.map g).foldr (· ^^ ·) false
       ^^ (l.map h).foldr (· ^^ ·) false) := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   simp only [List.map_cons, List.foldr_cons]
   rw [ih]
   cases g a <;> cases h a
     <;> cases (l.map g).foldr (· ^^ ·) false
     <;> cases (l.map h).foldr (· ^^ ·) false <;> rfl
theorem Xx {n : Nat} (g h : Fin n -> Bool) :
   X (fun i => (g i ^^ h i)) = (X g ^^ X h) := px _ g h
theorem Xc {n : Nat} {g h : Fin n -> Bool} (hh : ∀ i, g i = h i) :
   X g = X h := by
 unfold X
 rw [List.map_congr_left (fun i _ => hh i)]
theorem pf {ι : Type} (l : List ι) (g : ι -> Bool)
   (h : ∀ i ∈ l, g i = false) :
   (l.map g).foldr (· ^^ ·) false = false := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   simp only [List.map_cons, List.foldr_cons]
   rw [h a (by simp), ih (fun i hi => h i (by simp [hi]))]
   rfl
theorem Xf {n : Nat} (g : Fin n -> Bool) (h : ∀ i, g i = false) :
   X g = false := pf _ g (fun i _ => h i)
def enc{W:Nat}(f:Fin W->B)(a:B):Fin W->Bool:=
 fun t=>X fun i=>f t i&&a i
def wt(a:B):B:=fun i=>a i&&!a (xy (i.val+1))
theorem fin5 (i : Fin 5) :
   i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
 have h := i.2
 simp only [Fin.ext_iff]
 omega
theorem fin11 (i : Fin 11) :
   i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6
     ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by
 have h := i.2
 simp only [Fin.ext_iff]
 omega
theorem wt0 (a : B) : wt a 0 = (a 0 && !a 1) := rfl
theorem wt1 (a : B) : wt a 1 = (a 1 && !a 2) := rfl
theorem wt2c (a : B) : wt a 2 = (a 2 && !a 3) := rfl
theorem wt3 (a : B) : wt a 3 = (a 3 && !a 4) := rfl
theorem wt4 (a : B) : wt a 4 = (a 4 && !a 0) := rfl
theorem enc_xor {W : Nat} (f : Fin W -> B) (x y : B) :
   enc f (fun i => x i ^^ y i)
     = fun t => enc f x t ^^ enc f y t := by
 funext t
 show X (fun i => f t i && (x i ^^ y i))
   = (X (fun i => f t i && x i) ^^ X (fun i => f t i && y i))
 rw [← Xx]
 apply Xc
 intro i
 cases f t i <;> cases x i <;> cases y i <;> rfl
theorem wt_zero : wt (fun _ => false) = fun _ => false := by
 funext i
 rfl
theorem wt_const (d : B) (h : wt d = fun _ => false) :
   d = (fun _ => false) ∨ d = (fun _ => true) := by
 have c0 := congrFun h 0
 have c1 := congrFun h 1
 have c2 := congrFun h 2
 have c3 := congrFun h 3
 have c4 := congrFun h 4
 rw [wt0] at c0
 rw [wt1] at c1
 rw [wt2c] at c2
 rw [wt3] at c3
 rw [wt4] at c4
 cases h0 : d 0
 · have h4 : d 4 = false := by
     cases h : d 4 <;> simp [h, h0] at c4 ⊢
   have h3 : d 3 = false := by
     cases h : d 3 <;> simp [h, h4] at c3 ⊢
   have h2 : d 2 = false := by
     cases h : d 2 <;> simp [h, h3] at c2 ⊢
   have h1 : d 1 = false := by
     cases h : d 1 <;> simp [h, h2] at c1 ⊢
   left
   funext i
   rcases fin5 i with rfl | rfl | rfl | rfl | rfl <;>
     simp [h0, h1, h2, h3, h4]
 · have h1 : d 1 = true := by
     cases h : d 1 <;> simp [h, h0] at c0 ⊢
   have h2 : d 2 = true := by
     cases h : d 2 <;> simp [h, h1] at c1 ⊢
   have h3 : d 3 = true := by
     cases h : d 3 <;> simp [h, h2] at c2 ⊢
   have h4 : d 4 = true := by
     cases h : d 4 <;> simp [h, h3] at c3 ⊢
   right
   funext i
   rcases fin5 i with rfl | rfl | rfl | rfl | rfl <;>
     simp [h0, h1, h2, h3, h4]
theorem card5 : Fintype.card (Fin 5 -> Bool) = 32 := by
 rw [Fintype.card_eq_nat_card, Nat.card_fun,
   Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
   Fintype.card_fin, Fintype.card_bool] <;> omega
theorem cardW (W : Nat) : Fintype.card (Fin W -> Bool) = 2 ^ W := by
 rw [Fintype.card_eq_nat_card, Nat.card_fun,
   Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
   Fintype.card_fin, Fintype.card_bool] <;> omega
def rowOf (l : List Bool) : B := fun i => l.getD i.val false
def rows : List B :=
 [rowOf [false,false,false,false,false],
  rowOf [true,false,false,false,false],
  rowOf [false,true,false,false,false],
  rowOf [false,false,true,false,false],
  rowOf [true,false,true,false,false],
  rowOf [false,false,false,true,false],
  rowOf [true,false,false,true,false],
  rowOf [false,true,false,true,false],
  rowOf [false,false,false,false,true],
  rowOf [false,true,false,false,true],
  rowOf [false,false,true,false,true]]
theorem rows_wt (i : Fin 11) :
   wt (rows.getD i.val (fun _ => false))
     = rows.getD i.val (fun _ => false) := by
 rcases fin11 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  funext j <;> rcases fin5 j with rfl|rfl|rfl|rfl|rfl <;> rfl
theorem rows_ne {i j : Fin 11} (h : i ≠ j) :
   rows.getD i.val (fun _ => false)
     ≠ rows.getD j.val (fun _ => false) := by
 rcases fin11 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases fin11 j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  intro he <;>
  first
   | exact h rfl
   | (have hc := congrFun he 0; exact Bool.noConfusion hc)
   | (have hc := congrFun he 1; exact Bool.noConfusion hc)
   | (have hc := congrFun he 2; exact Bool.noConfusion hc)
   | (have hc := congrFun he 3; exact Bool.noConfusion hc)
   | (have hc := congrFun he 4; exact Bool.noConfusion hc)
def bt (b : Bool) : Nat := if b then 1 else 0
def enc4 (a : B) : Fin 4 -> Bool := fun i =>
 ([0,1,2,2,3,4,3,3,5,6,7,7,5,6,5,5,
   8,1,9,2,10,4,10,3,8,1,9,2,8,1,8,0].getD
   (bt (a 0) + 2 * bt (a 1) + 4 * bt (a 2)
     + 8 * bt (a 3) + 16 * bt (a 4)) 0).testBit i.val
def dec4 (c : Fin 4 -> Bool) : B :=
 rows.getD (bt (c 0) + 2 * bt (c 1) + 4 * bt (c 2)
   + 8 * bt (c 3)) (fun _ => false)
def inp (A : State) (y : Fin 5) (z : Fin 64) : B :=
 fun i => !A (xy (i.val+1)) y z
theorem xy_succ (x : Fin 5) :
   xy ((xy (x.val + 1)).val + 1) = xy (x.val + 2) := by
 rcases fin5 x with rfl | rfl | rfl | rfl | rfl <;> rfl
theorem chi_wt (A : State) (y : Fin 5) (z : Fin 64) (x : Fin 5) :
   chi A x y z = Bool.xor (A x y z) (wt (inp A y z) x) := by
 unfold inp wt
 show Bool.xor (A x y z)
     ((!A (xy (x.val+1)) y z) && A (xy (x.val+2)) y z)
   = Bool.xor (A x y z)
     ((!A (xy (x.val+1)) y z)
       && !(!A (xy ((xy (x.val+1)).val+1)) y z))
 rw [xy_succ]
 cases A (xy (x.val+1)) y z <;> cases A (xy (x.val+2)) y z <;> rfl

abbrev P := B × B
def enc2 {W : Nat} (f : Fin W -> P) (p : P) : Fin W -> Bool :=
  fun t => enc (fun t => (f t).1) p.1 t ^^ enc (fun t => (f t).2) p.2 t
def wt2 (p : P) : P := (wt p.1, wt p.2)
theorem enc2_xor {W : Nat} (f : Fin W -> P) (p q : P) :
    enc2 f (fun i => p.1 i ^^ q.1 i, fun i => p.2 i ^^ q.2 i)
      = fun t => enc2 f p t ^^ enc2 f q t := by
  funext t
  unfold enc2
  have h1 := congrFun (enc_xor (fun t => (f t).1) p.1 q.1) t
  have h2 := congrFun (enc_xor (fun t => (f t).2) p.2 q.2) t
  rw [h1, h2]
  cases enc (fun t => (f t).1) p.1 t <;> cases enc (fun t => (f t).1) q.1 t <;>
    cases enc (fun t => (f t).2) p.2 t <;> cases enc (fun t => (f t).2) q.2 t <;> rfl
def idx (a : B) : Nat :=
  [0,1,2,2,3,4,3,3,5,6,7,7,5,6,5,5,
   8,1,9,2,10,4,10,3,8,1,9,2,8,1,8,0].getD
   (bt (a 0) + 2 * bt (a 1) + 4 * bt (a 2)
     + 8 * bt (a 3) + 16 * bt (a 4)) 0
theorem idx_spec (a : B) :
    idx a ≤ 10 ∧ rows.getD (idx a) (fun _ => false) = wt a := by
  have ha : a = fun i => [a 0, a 1, a 2, a 3, a 4].getD i.val false := by
    funext i
    rcases fin5 i with rfl | rfl | rfl | rfl | rfl <;> rfl
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    cases h3 : a 3 <;> cases h4 : a 4 <;>
    rw [ha, h0, h1, h2, h3, h4] <;>
    constructor <;> [omega; funext i; rcases fin5 i with rfl|rfl|rfl|rfl|rfl <;> rfl]
def enc7 (p : P) : Fin 7 -> Bool :=
  fun i => (idx p.1 + 11 * idx p.2).testBit i.val
def dec7 (c : Fin 7 -> Bool) : P :=
  let n := bt (c 0) + 2 * bt (c 1) + 4 * bt (c 2) + 8 * bt (c 3)
    + 16 * bt (c 4) + 32 * bt (c 5) + 64 * bt (c 6)
  (rows.getD (n % 11) (fun _ => false), rows.getD (n / 11) (fun _ => false))
theorem bits7 (n : Nat) (h : n < 128) :
    bt (n.testBit 0) + 2 * bt (n.testBit 1) + 4 * bt (n.testBit 2)
      + 8 * bt (n.testBit 3) + 16 * bt (n.testBit 4)
      + 32 * bt (n.testBit 5) + 64 * bt (n.testBit 6) = n := by
  interval_cases n <;> rfl
def Lin2 : Prop := ∀ (m : Nat) (f : Fin m -> P),
  (∃ ψ : (Fin m -> Bool) -> P, ∀ p : P, ψ (enc2 f p) = wt2 p) ->
  10 ≤ m ∧ Function.Injective (enc2 f)
def Non2 : Prop := ∀ f : P -> (Fin 6 -> Bool),
  ∃ p q : P, f p = f q ∧ wt2 p ≠ wt2 q
def Att2 : Prop := ∃ e : P -> (Fin 7 -> Bool),
  ∃ d : (Fin 7 -> Bool) -> P, ∀ p : P, d (e p) = wt2 p
def Anc2 : Prop := ∀ (A : State) (y₁ y₂ : Fin 5) (z : Fin 64)
  (x : Fin 5), chi A x y₁ z = Bool.xor (A x y₁ z) (wt (inp A y₁ z) x)
    ∧ chi A x y₂ z = Bool.xor (A x y₂ z) (wt (inp A y₂ z) x)
theorem lin2 : Lin2 := by
  intro m f hdec
  obtain ⟨ψ, hψ⟩ := hdec
  have key : ∀ d : P, enc2 f d = (fun _ => false) ->
      d = ((fun _ => false), (fun _ => false)) := by
    intro d hd
    have hwt : ∀ p : P,
        wt2 (fun i => p.1 i ^^ d.1 i, fun i => p.2 i ^^ d.2 i) = wt2 p := by
      intro p
      have e : enc2 f (fun i => p.1 i ^^ d.1 i, fun i => p.2 i ^^ d.2 i)
          = enc2 f p := by
        rw [enc2_xor]
        funext t
        have ht := congrFun hd t
        unfold enc2 at ht
        show (enc (fun t => (f t).1) p.1 t ^^ enc (fun t => (f t).2) p.2 t)
            ^^ (enc (fun t => (f t).1) d.1 t ^^ enc (fun t => (f t).2) d.2 t)
          = enc (fun t => (f t).1) p.1 t ^^ enc (fun t => (f t).2) p.2 t
        rw [ht]
        cases enc (fun t => (f t).1) p.1 t <;> cases enc (fun t => (f t).2) p.2 t <;> rfl
      rw [← hψ _, ← hψ p, e]
    have comp : ∀ (u : B) (du : B),
        (∀ a : B, wt (fun i => a i ^^ du i) = wt a) -> du = fun _ => false := by
      intro u du hu
      have hwd : wt du = fun _ => false := by
        have h0 := hu (fun _ => false)
        rw [wt_zero] at h0
        have hd' : (fun i => false ^^ du i) = du := by
          funext i; cases du i <;> rfl
        rw [hd'] at h0; exact h0
      rcases wt_const du hwd with h | h
      · exact h
      · exfalso
        have hc := congrFun (hu (fun i => i.val == 0)) 0
        rw [h] at hc
        change false = true at hc
        exact Bool.false_ne_true hc
    have h1 : ∀ a : B, wt (fun i => a i ^^ d.1 i) = wt a := by
      intro a
      have h := hwt (a, fun _ => false)
      exact congrArg Prod.fst h
    have h2 : ∀ a : B, wt (fun i => a i ^^ d.2 i) = wt a := by
      intro a
      have h := hwt (fun _ => false, a)
      exact congrArg Prod.snd h
    exact Prod.ext (comp d.1 d.1 h1) (comp d.2 d.2 h2)
  have hinj : Function.Injective (enc2 f) := by
    intro p q hpq
    have hd : enc2 f (fun i => p.1 i ^^ q.1 i, fun i => p.2 i ^^ q.2 i)
        = (fun _ => false) := by
      rw [enc2_xor]
      funext t
      rw [congrFun hpq t]
      cases enc2 f q t <;> rfl
    have h0 := key _ hd
    apply Prod.ext <;> funext i
    · have hi := congrFun (congrArg Prod.fst h0) i
      cases hx : p.1 i <;> cases hy : q.1 i <;> simp [hx, hy] at hi ⊢
    · have hi := congrFun (congrArg Prod.snd h0) i
      cases hx : p.2 i <;> cases hy : q.2 i <;> simp [hx, hy] at hi ⊢
  have hcard := Fintype.card_le_of_injective (enc2 f) hinj
  rw [cardW] at hcard
  have hpair : Fintype.card P = 1024 := by
    unfold P
    rw [Fintype.card_prod, card5]
  rw [hpair] at hcard
  refine ⟨?_, hinj⟩
  by_cases hlt : 10 ≤ m
  · exact hlt
  · exfalso
    interval_cases m <;> omega
theorem non2 : Non2 := by
  intro f
  obtain ⟨u, v, huv, hEq⟩ :
      ∃ u v : Fin 11 × Fin 11, u ≠ v ∧
        f (rows.getD u.1.val (fun _ => false), rows.getD u.2.val (fun _ => false))
          = f (rows.getD v.1.val (fun _ => false), rows.getD v.2.val (fun _ => false)) := by
    apply Classical.byContradiction
    intro hcon
    have hinj : Function.Injective
        (fun u : Fin 11 × Fin 11 =>
          f (rows.getD u.1.val (fun _ => false), rows.getD u.2.val (fun _ => false))) := by
      intro u v huv
      apply Classical.byContradiction
      intro hne
      exact hcon ⟨u, v, hne, huv⟩
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod, Fintype.card_fin, cardW] at hcard
    omega
  refine ⟨(rows.getD u.1.val (fun _ => false), rows.getD u.2.val (fun _ => false)),
    (rows.getD v.1.val (fun _ => false), rows.getD v.2.val (fun _ => false)), hEq, ?_⟩
  intro heq
  apply huv
  apply Prod.ext
  · apply Classical.byContradiction
    intro hne
    exact rows_ne hne (by
      have h := congrArg Prod.fst heq
      unfold wt2 at h
      rw [rows_wt u.1, rows_wt v.1] at h
      exact h)
  · apply Classical.byContradiction
    intro hne
    exact rows_ne hne (by
      have h := congrArg Prod.snd heq
      unfold wt2 at h
      rw [rows_wt u.2, rows_wt v.2] at h
      exact h)
theorem att2 : Att2 := by
  refine ⟨enc7, dec7, fun p => ?_⟩
  obtain ⟨hb1, hr1⟩ := idx_spec p.1
  obtain ⟨hb2, hr2⟩ := idx_spec p.2
  unfold dec7 enc7
  have hn : idx p.1 + 11 * idx p.2 < 128 := by omega
  have hbits := bits7 (idx p.1 + 11 * idx p.2) hn
  show (rows.getD ((bt ((idx p.1 + 11 * idx p.2).testBit 0)
      + 2 * bt ((idx p.1 + 11 * idx p.2).testBit 1)
      + 4 * bt ((idx p.1 + 11 * idx p.2).testBit 2)
      + 8 * bt ((idx p.1 + 11 * idx p.2).testBit 3)
      + 16 * bt ((idx p.1 + 11 * idx p.2).testBit 4)
      + 32 * bt ((idx p.1 + 11 * idx p.2).testBit 5)
      + 64 * bt ((idx p.1 + 11 * idx p.2).testBit 6)) % 11) (fun _ => false),
    rows.getD ((bt ((idx p.1 + 11 * idx p.2).testBit 0)
      + 2 * bt ((idx p.1 + 11 * idx p.2).testBit 1)
      + 4 * bt ((idx p.1 + 11 * idx p.2).testBit 2)
      + 8 * bt ((idx p.1 + 11 * idx p.2).testBit 3)
      + 16 * bt ((idx p.1 + 11 * idx p.2).testBit 4)
      + 32 * bt ((idx p.1 + 11 * idx p.2).testBit 5)
      + 64 * bt ((idx p.1 + 11 * idx p.2).testBit 6)) / 11) (fun _ => false)) = wt2 p
  rw [hbits]
  have hm : (idx p.1 + 11 * idx p.2) % 11 = idx p.1 := by omega
  have hd : (idx p.1 + 11 * idx p.2) / 11 = idx p.2 := by omega
  rw [hm, hd, hr1, hr2]
  rfl
theorem anc2 : Anc2 := fun A y₁ y₂ z x => ⟨chi_wt A y₁ z x, chi_wt A y₂ z x⟩
theorem result : Lin2 ∧ Non2 ∧ Att2 ∧ Anc2 := ⟨lin2, non2, att2, anc2⟩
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
