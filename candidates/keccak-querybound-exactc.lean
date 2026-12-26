import EthLib.Cryptography.Proofs.Hash.Keccak.QueryBound
import Mathlib.Tactic

open OracleComp OracleSpec EthLib.Cryptography.Hash.Keccak

namespace Contribution

/-- A finite adaptive query tree whose every root-to-leaf path has total
charge exactly `a`: each query node has a nonempty answer type and every
continuation is again exact with the remaining charge. -/
inductive ExactChargeTree {ι : Type} {spec : OracleSpec ι} {ω : Type}
    [AddCommMonoid ω] (ch : ι → ω) : ω → {α : Type} → OracleComp spec α → Prop where
  | pure {α : Type} (x : α) : ExactChargeTree ch 0 (pure x)
  | query {α : Type} (t : ι) (hne : Nonempty (spec.Range t)) {a : ω}
      {k : spec.Range t → OracleComp spec α}
      (hk : ∀ u, ExactChargeTree ch a (k u)) :
      ExactChargeTree ch (ch t + a)
        ((liftM (spec.query t) : OracleComp spec (spec.Range t)) >>= k)

/-- Sequencing an exact tree before a continuation with exact remaining
charge `d` (in the budget-iff sense) adds the charges. -/
theorem exact_bind_iff {ι : Type} {spec : OracleSpec ι} {ω : Type}
    [AddCommMonoid ω] [Preorder ω] [CanonicallyOrderedAdd ω]
    [AddLeftMono ω] [AddRightMono ω] {ch : ι → ω} {a : ω} {α : Type}
    {oa : OracleComp spec α} (h : ExactChargeTree ch a oa) :
    ∀ {β : Type} {d : ω} (ob : α → OracleComp spec β),
      (∀ x B s, PFunctor.FreeM.IsChargeBound (ob x) ch B s ↔ s + d ≤ B) →
      ∀ B s, PFunctor.FreeM.IsChargeBound (oa >>= ob) ch B s ↔ s + (a + d) ≤ B := by
  induction h with
  | pure x =>
      intro β d ob hob B s
      simpa [pure_bind] using hob x B s
  | query t hne hk ih =>
      rename_i α' a' k'
      intro β d ob hob B s
      rw [bind_assoc]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨u⟩ := hne
        have htot := (ih u ob hob B (s + ch t)).1 (h2 u)
        have e : s + (ch t + a' + d) = s + ch t + (a' + d) := by ac_rfl
        rwa [e]
      · intro htot
        have e : s + (ch t + a' + d) = s + ch t + (a' + d) := by ac_rfl
        rw [e] at htot
        refine ⟨le_self_add.trans htot, fun u => ?_⟩
        exact (ih u ob hob B (s + ch t)).2 htot

/-- An exact tree has feasible budgets exactly those covering its charge. -/
theorem exact_iff {ι : Type} {spec : OracleSpec ι} {ω : Type}
    [AddCommMonoid ω] [Preorder ω] [CanonicallyOrderedAdd ω]
    [AddLeftMono ω] [AddRightMono ω] {ch : ι → ω} {a : ω} {α : Type}
    {oa : OracleComp spec α} (h : ExactChargeTree ch a oa) (B s : ω) :
    PFunctor.FreeM.IsChargeBound oa ch B s ↔ s + a ≤ B := by
  have hbind := exact_bind_iff (d := 0) h (fun x => pure x)
    (fun x B s => by
      rw [PFunctor.FreeM.isChargeBound_pure_iff, add_zero]) B s
  simpa using hbind

/-- Absorbing `k` blocks, each call exact with charge `a`, before an exact
continuation adds `k • a`. -/
theorem exact_absorb_iff {ι : Type} {spec : OracleSpec ι} {ω : Type}
    [AddCommMonoid ω] [Preorder ω] [CanonicallyOrderedAdd ω]
    [AddLeftMono ω] [AddRightMono ω] {ch : ι → ω} {a : ω}
    {f : State → OracleComp spec State}
    (hf : ∀ S, ExactChargeTree ch a (f S)) (rate : Nat) (read : Nat → UInt64) :
    ∀ (k start : Nat) (S : State) {d : ω} (ob : State → OracleComp spec State),
      (∀ x B s, PFunctor.FreeM.IsChargeBound (ob x) ch B s ↔ s + d ≤ B) →
      ∀ B s, PFunctor.FreeM.IsChargeBound
        (Internal.absorbBlocks f rate read k start S >>= ob) ch B s ↔
        s + (k • a + d) ≤ B := by
  intro k
  induction k with
  | zero =>
      intro start S d ob hob B s
      simp only [Internal.absorbBlocks, pure_bind, zero_nsmul, zero_add]
      exact hob S B s
  | succ k ih =>
      intro start S d ob hob B s
      rw [Internal.absorbBlocks, bind_assoc]
      refine (exact_bind_iff (hf _) _
        (fun T B s => ih _ T ob hob B s) B s).trans ?_
      have e : s + (a + (k • a + d)) = s + ((k + 1) • a + d) := by
        rw [succ_nsmul]; ac_rfl
      rw [e]

/-- Monoid layer: exact per-call charge `a` gives exact total charge
`blockCount RATE_256 msg.size • a` for Keccak-256. -/
theorem keccak_exact_charge {ι : Type} {spec : OracleSpec ι} {ω : Type}
    [AddCommMonoid ω] [Preorder ω] [CanonicallyOrderedAdd ω]
    [AddLeftMono ω] [AddRightMono ω] {ch : ι → ω} {a : ω}
    {f : State → OracleComp spec State}
    (hf : ∀ S, ExactChargeTree ch a (f S)) (msg : ByteArray) (B : ω) :
    PFunctor.FreeM.IsChargeBound (keccak256With f msg) ch B ↔
      blockCount RATE_256 msg.size • a ≤ B := by
  rw [keccak256With_eq_squeeze256, PFunctor.FreeM.isChargeBound_map_iff',
    Internal.spongeAbsorb, Internal.stateBeforeLastPermutation]
  simp only [bind_assoc, pure_bind]
  refine (exact_absorb_iff hf RATE_256 _ (msg.size / RATE_256) 0 State.zero _
    (fun x B s => exact_iff (hf _) B s) B 0).trans ?_
  rw [blockCount, succ_nsmul]
  simp [add_comm]

/-- Exact-c layer (`0 < c`): exact counted queries `c` on every path of
every call give feasible budgets exactly `c * blockCount RATE_256 msg.size ≤ B`. -/
theorem keccak_exact_c {ι : Type} {spec : OracleSpec ι} {p : ι → Prop}
    [DecidablePred p] {c : Nat} (_hc : 0 < c)
    {f : State → OracleComp spec State}
    (hf : ∀ S, ExactChargeTree (fun t => if p t then 1 else 0) c (f S))
    (msg : ByteArray) (B : Nat) :
    IsQueryBoundP (keccak256With f msg) p B ↔
      c * blockCount RATE_256 msg.size ≤ B := by
  rw [isQueryBoundP_iff_isChargeBound]
  refine (keccak_exact_charge hf msg B).trans ?_
  rw [smul_eq_mul, mul_comm]

/-- Zero layer: exact counted queries `0` on every path of every call make
every budget feasible, in particular budget `0`. -/
theorem keccak_exact_zero {ι : Type} {spec : OracleSpec ι} {p : ι → Prop}
    [DecidablePred p] {f : State → OracleComp spec State}
    (hf : ∀ S, ExactChargeTree (fun t => if p t then 1 else 0) 0 (f S))
    (msg : ByteArray) (B : Nat) :
    IsQueryBoundP (keccak256With f msg) p B ↔
      0 * blockCount RATE_256 msg.size ≤ B := by
  rw [isQueryBoundP_iff_isChargeBound]
  refine (keccak_exact_charge hf msg B).trans ?_
  simp

theorem result :
    (∀ {ι : Type} {spec : OracleSpec ι} {ω : Type}
      [AddCommMonoid ω] [Preorder ω] [CanonicallyOrderedAdd ω]
      [AddLeftMono ω] [AddRightMono ω] {ch : ι → ω} {a : ω}
      {f : State → OracleComp spec State},
      (∀ S, ExactChargeTree ch a (f S)) → ∀ (msg : ByteArray) (B : ω),
      PFunctor.FreeM.IsChargeBound (keccak256With f msg) ch B ↔
        blockCount RATE_256 msg.size • a ≤ B) ∧
    (∀ {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
      {c : Nat}, 0 < c → ∀ {f : State → OracleComp spec State},
      (∀ S, ExactChargeTree (fun t => if p t then 1 else 0) c (f S)) →
      ∀ (msg : ByteArray) (B : Nat),
      IsQueryBoundP (keccak256With f msg) p B ↔
        c * blockCount RATE_256 msg.size ≤ B) ∧
    (∀ {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
      {f : State → OracleComp spec State},
      (∀ S, ExactChargeTree (fun t => if p t then 1 else 0) 0 (f S)) →
      ∀ (msg : ByteArray) (B : Nat),
      IsQueryBoundP (keccak256With f msg) p B) :=
  by
  refine ⟨?_, ?_, ?_⟩
  · intro ι spec ω _ _ _ _ _ ch a f hf msg B
    exact keccak_exact_charge hf msg B
  · intro ι spec p _ c hc f hf msg B
    exact keccak_exact_c hc hf msg B
  · intro ι spec p _ f hf msg B
    exact (keccak_exact_zero hf msg B).2 (by simp)

#print axioms result

end Contribution
