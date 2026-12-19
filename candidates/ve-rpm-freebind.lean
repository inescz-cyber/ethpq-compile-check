import Security.Probability

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

open Rpm

namespace Aux

theorem bind_pure {Q : Type} {A : Q → Type} {α : Type} (c : Free Q A α) :
    Free.bind c Free.pure = c := by
  induction c with
  | pure a => rfl
  | query q k ih =>
      show Free.query q (fun r => Free.bind (k r) Free.pure) = Free.query q k
      congr 1
      funext r
      exact ih r

theorem bind_assoc {Q : Type} {A : Q → Type} {α β γ : Type}
    (c : Free Q A α) (f : α → Free Q A β) (g : β → Free Q A γ) :
    Free.bind (Free.bind c f) g = Free.bind c (fun a => Free.bind (f a) g) := by
  induction c with
  | pure a => rfl
  | query q k ih =>
      show Free.query q (fun r => Free.bind (Free.bind (k r) f) g)
          = Free.query q (fun r => Free.bind (k r) (fun a => Free.bind (f a) g))
      congr 1
      funext r
      exact ih r

theorem cost_mono {Q : Type} {A : Q → Type} {α : Type} {cost : Q → Nat}
    (c : Free Q A α) {B B' : Nat} (h : Free.QueryCostAtMost cost c B)
    (hle : B ≤ B') : Free.QueryCostAtMost cost c B' := by
  induction c generalizing B B' with
  | pure a => trivial
  | query q k ih =>
      exact ⟨by have hq := h.1; omega, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hle _)⟩

theorem cost_bind {Q : Type} {A : Q → Type} {α β : Type} {cost : Q → Nat}
    (c : Free Q A α) (f : α → Free Q A β) {B B' : Nat}
    (hc : Free.QueryCostAtMost cost c B)
    (hf : ∀ a, Free.QueryCostAtMost cost (f a) B') :
    Free.QueryCostAtMost cost (Free.bind c f) (B + B') := by
  induction c generalizing B with
  | pure a => exact cost_mono (f a) (hf a) (Nat.le_add_left B' B)
  | query q k ih =>
      have hq := hc.1
      refine ⟨by omega, fun r => ?_⟩
      exact cost_mono _ (ih r (hc.2 r)) (by omega)

theorem cost_bind_proj {Q : Type} {A : Q → Type} {α β : Type} {cost : Q → Nat}
    (c : Free Q A α) (f : α → Free Q A β) {B : Nat}
    (h : Free.QueryCostAtMost cost (Free.bind c f) B) :
    Free.QueryCostAtMost cost c B := by
  induction c generalizing B with
  | pure a => trivial
  | query q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem cost_zero {Q : Type} {A : Q → Type} {α : Type}
    (c : Free Q A α) (B : Nat) :
    Free.QueryCostAtMost (fun _ => 0) c B := by
  induction c generalizing B with
  | pure a => trivial
  | query q k ih => exact ⟨Nat.zero_le B, fun r => ih r (B - 0)⟩

/-- A chain of `n` unit-cost queries, for the unbounded witness. -/
def chain : Nat → Free Nat (fun _ => Nat) Unit
  | 0 => Free.pure ()
  | n + 1 => Free.query 0 (fun _ => chain n)

theorem chain_cost (n B : Nat)
    (h : Free.QueryCostAtMost (fun _ => 1) (chain n) B) : n ≤ B := by
  induction n generalizing B with
  | zero => exact Nat.zero_le B
  | succ n ih =>
      have h2 := ih (B - 1) (h.2 0)
      have h1 := h.1
      change 1 ≤ B at h1
      omega

end Aux

namespace Contribution

theorem result :
    (∀ {Q : Type} {A : Q → Type} {α β : Type} (a : α)
        (f : α → Rpm.Free Q A β),
      Rpm.Free.bind (Rpm.Free.pure a) f = f a)
    ∧ (∀ {Q : Type} {A : Q → Type} {α : Type} (c : Rpm.Free Q A α),
      Rpm.Free.bind c Rpm.Free.pure = c)
    ∧ (∀ {Q : Type} {A : Q → Type} {α β γ : Type} (c : Rpm.Free Q A α)
        (f : α → Rpm.Free Q A β) (g : β → Rpm.Free Q A γ),
      Rpm.Free.bind (Rpm.Free.bind c f) g
        = Rpm.Free.bind c (fun a => Rpm.Free.bind (f a) g))
    ∧ (∀ {Q : Type} {A : Q → Type} (cost : Q → Nat) (q : Q) (B : Nat),
      @Rpm.Free.QueryCostAtMost Q A (A q) cost (Rpm.Free.ask q) B ↔ cost q ≤ B)
    ∧ (∀ {Q : Type} {A : Q → Type} {α : Type} (cost : Q → Nat)
        (c : Rpm.Free Q A α) {B B' : Nat},
      Rpm.Free.QueryCostAtMost cost c B → B ≤ B'
        → Rpm.Free.QueryCostAtMost cost c B')
    ∧ (∀ {Q : Type} {A : Q → Type} {α β : Type} (cost : Q → Nat)
        (c : Rpm.Free Q A α) (f : α → Rpm.Free Q A β) {B B' : Nat},
      Rpm.Free.QueryCostAtMost cost c B
        → (∀ a, Rpm.Free.QueryCostAtMost cost (f a) B')
        → Rpm.Free.QueryCostAtMost cost (Rpm.Free.bind c f) (B + B'))
    ∧ (∀ {Q : Type} {A : Q → Type} {α β : Type} (cost : Q → Nat)
        (c : Rpm.Free Q A α) (f : α → Rpm.Free Q A β) {B : Nat},
      Rpm.Free.QueryCostAtMost cost (Rpm.Free.bind c f) B
        → Rpm.Free.QueryCostAtMost cost c B)
    ∧ (∀ B B' : Nat, 0 < B + B' →
      ∃ (Q : Type) (A : Q → Type) (cost : Q → Nat)
        (c : Rpm.Free Q A Unit) (f : Unit → Rpm.Free Q A Unit),
        Rpm.Free.QueryCostAtMost cost c B
          ∧ (∀ a, Rpm.Free.QueryCostAtMost cost (f a) B')
          ∧ ¬ Rpm.Free.QueryCostAtMost cost (Rpm.Free.bind c f) (B + B' - 1))
    ∧ (∃ (Q : Type) (A : Q → Type) (cost : Q → Nat)
        (c : Rpm.Free Q A Bool) (f : Bool → Rpm.Free Q A Unit),
        Rpm.Free.QueryCostAtMost cost (Rpm.Free.bind c f) 0
          ∧ ¬ ∀ a, ∃ B : Nat, Rpm.Free.QueryCostAtMost cost (f a) B)
    ∧ (∀ {Q : Type} {A : Q → Type} {α β : Type} (c : Rpm.Free Q A α)
        (f : α → Rpm.Free Q A β) (B : Nat),
      Rpm.Free.QueryCostAtMost (fun _ => 0) (Rpm.Free.bind c f) B) := by
  refine ⟨fun {Q A α β} a f => rfl, fun {Q A α} c => Aux.bind_pure c,
    fun {Q A α β γ} c f g => Aux.bind_assoc c f g, ?_,
    fun {Q A α} cost c {B B'} h hle => Aux.cost_mono c h hle,
    fun {Q A α β} cost c f {B B'} hc hf => Aux.cost_bind c f hc hf,
    fun {Q A α β} cost c f {B} h => Aux.cost_bind_proj c f h, ?_, ?_,
    fun {Q A α β} c f B => Aux.cost_zero (Rpm.Free.bind c f) B⟩
  · intro Q A cost q B
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, fun _ => trivial⟩
  · intro B B' hsum
    refine ⟨Bool, fun _ => Unit, fun b => if b then B' else B,
      Rpm.Free.query false Rpm.Free.pure,
      fun _ => Rpm.Free.query true Rpm.Free.pure, ?_, ?_, ?_⟩
    · exact ⟨Nat.le_refl B, fun _ => trivial⟩
    · intro a
      exact ⟨Nat.le_refl B', fun _ => trivial⟩
    · intro h
      have h1 := h.1
      have h2 := (h.2 ()).1
      change B ≤ B + B' - 1 at h1
      change B' ≤ B + B' - 1 - B at h2
      omega
  · refine ⟨Nat, fun _ => Nat, fun _ => 1, Rpm.Free.pure false,
      fun b => if b then Rpm.Free.query 0 (fun n => Aux.chain n)
        else Rpm.Free.pure (), trivial, ?_⟩
    intro h
    obtain ⟨B, hB⟩ := h true
    have h2 := hB.2 B
    have hle := Aux.chain_cost B (B - 1) h2
    have h1 := hB.1
    change 1 ≤ B at h1
    omega

end Contribution

#print axioms Contribution.result
