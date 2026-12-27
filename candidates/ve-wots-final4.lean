import Elf.X64.Sym
import Bridge.NativeRustcX64.Code.Common.Program
import Bridge.NativeRustcX64.Rodata.Names
import Bridge.Elf.X64.Spec.Got
import Bridge.NativeRustcX64.Code.Sphincs
import Spec.Schemes.LeanSphincs

namespace B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf

/-!
# Exact running time and memory confinement of the x86-64 hashing code

`Proofs/lean_sig_asm/TCB.md` of leanVM says of the machine-code theorems: "The theorems say nothing
about running time or its dependence on the inputs", and that they speak about the final state only.
This file proves, for `memcpy`, `memset`, `keccak_f`, `keccak256::hash`, `Hasher::update`,
`Hasher::finalize` and `tree_fold` of the pinned x86-64 program, the exact number of steps to the
return and that memory is changed only in a stated region at every step on the way.

Blocks are run with the library's symbolic evaluator (`Elf.X64.Sym`); `go` counts their steps and
checks their writes. `segF` turns such a check into a run of exactly that length, `callP` composes
runs over calls, and the loops go by induction.
-/

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym

/-! ## Runs of an exact length -/

theorem allMono {P Q : MachineState → Prop} (h : ∀ s, P s → Q s) :
    ∀ e : Effects, e.All P → e.All Q := by
  intro e
  induction e with
  | done a => exact h a
  | unimplemented _ => exact id
  | gp_unaligned _ _ => exact id
  | nonmem_load _ _ _ _ _ => exact id
  | nonmem_store _ _ _ _ _ => exact id
  | undefined _ ih => exact fun hp v => ih v (hp v)
  | require_read_access _ _ ih => exact fun hp => ih () hp
  | require_write_access _ _ ih => exact fun hp => ih () hp
  | require_exec_access _ _ ih => exact fun hp => ih () hp

theorem allAnd {P Q : MachineState → Prop} :
    ∀ e : Effects, e.All P → e.All Q → e.All (fun s => P s ∧ Q s) := by
  intro e
  induction e with
  | done a => exact fun hp hq => ⟨hp, hq⟩
  | unimplemented _ => exact fun hp _ => hp
  | gp_unaligned _ _ => exact fun hp _ => hp
  | nonmem_load _ _ _ _ _ => exact fun hp _ => hp
  | nonmem_store _ _ _ _ _ => exact fun hp _ => hp
  | undefined _ ih => exact fun hp hq v => ih v (hp v) (hq v)
  | require_read_access _ _ ih => exact fun hp hq => ih () hp hq
  | require_write_access _ _ ih => exact fun hp hq => ih () hp hq
  | require_exec_access _ _ ih => exact fun hp hq => ih () hp hq

section
variable [Host]

/-- Each of the states visited at the steps `0 .. n - 1` satisfies `I`, and after step `n`, whatever
the undefined choices, the state satisfies `P`. -/
def Run (I P : MachineState → Prop) (n : Nat) : MachineState → Prop :=
  Nat.rec (motive := fun _ => MachineState → Prop) P
    (fun _ ih s => I s ∧ step1 Host.exe s ih) n

variable {I J P Q : MachineState → Prop}

theorem Run.mono (hI : ∀ s, I s → J s) (hP : ∀ s, P s → Q s) :
    ∀ (n : Nat) (s : MachineState), Run I P n s → Run J Q n s
  | 0, s, h => hP s h
  | n + 1, s, h => ⟨hI s h.1, allMono (Run.mono hI hP n) _ h.2⟩

theorem Run.bind {b : Nat} (hP : ∀ s, P s → Run I Q b s) :
    ∀ (a : Nat) (s : MachineState), Run I P a s → Run I Q (a + b) s
  | 0, s, h => by rw [Nat.zero_add]; exact hP s h
  | a + 1, s, h => by
    rw [Nat.add_right_comm]
    exact ⟨h.1, allMono (Run.bind hP a) _ h.2⟩

theorem Run.cast {a b : Nat} (h : a = b) {s : MachineState} (hr : Run I P a s) : Run I P b s :=
  h ▸ hr

theorem Run.seq {a n : Nat} {s : MachineState} (hr : Run I P a s) (b : Nat)
    (hP : ∀ s, P s → Run I Q b s) (h : a + b = n) : Run I Q n s :=
  h ▸ Run.bind hP a s hr

/-- One instruction is one step. -/
theorem stepExact {k : Nat} {i : Instr} (hd : Host.prog[k]? = some (.instr i))
    {post : MachineState → Prop} {s : MachineData}
    (h : (Directive.interp (.instr i) s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    step1 Host.exe ⟨s, Host.addrOf k⟩ post := by
  have hd' : Host.exe.program[k]? = some {directive := (Kraken.Directive.instr i : Directive), size := Host.layout.size (Kraken.Directive.instr i) k} := by
    rw [Host.exe_getElem?, hd]
    rfl
  rw [Host.addrOf_succ hd] at h
  have hpos : 0 < Host.layout.size (Kraken.Directive.instr i : Directive) k := Host.layout.instrSize_pos k
  obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hd' hpos
  have hmem : ∀ c ∈ pre, c ∈ Host.exe.program := fun c hc =>
    Kraken.Executable.mem_of_mem_directivesAtAddress (hat ▸ List.mem_append_left _ hc)
  unfold step1 Executable.step
  change (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) s (Host.addrOf k) _).All post
  rw [hat]
  clear hat
  induction pre with
  | nil => exact h
  | cons c pre ih =>
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem c List.mem_cons_self)
    obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? j ▸ hj)
    have hz0 : Host.layout.size d' j = 0 := hpre _ List.mem_cons_self
    simp only [hz0, List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero,
      inert_of_size_zero hz0]
    exact ih (fun c' hc' => hpre c' (List.mem_cons_of_mem _ hc'))
      (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

/-- A label takes no step and no room. -/
theorem labelAddr {k : Nat} {l : Label} (hd : Host.prog[k]? = some (.label l)) :
    Host.addrOf (k + 1) = Host.addrOf k := by
  rw [Host.addrOf_succ hd]
  exact Int64.add_zero _

end

/-! ## Counting the steps of a block -/

/-- The write `w` is inside one of the windows `(region, first byte, end)`. -/
def inW (W : List (Nat × Nat × Nat)) (w : Write) : Bool :=
  W.any fun a => a.1 == w.r && Nat.ble a.2.1 w.off && Nat.ble (w.off + w.n) a.2.2

/-- Runs a block, checks the write log before each directive and counts the instructions. -/
def go (W : List (Nat × Nat × Nat)) : List Directive → SState → Nat → Option (SState × Exit × Nat)
  | [], S, n => some (S, .fall, n)
  | d :: ds, S, n =>
    if S.mem.all (inW W) then
      match d with
      | .label _ => go W ds S n
      | .instr i =>
        match stepD (.instr i) S with
        | some (S', .fall) => go W ds S' (n + 1)
        | some (S', x) => match ds with
          | [] => some (S', x, n + 1)
          | _ :: _ => none
        | none => none
      | _ => none
    else none

/-- The addresses of the windows `W` in the regions `R`. -/
def Win (R : List (BitVec 64 × Nat)) (W : List (Nat × Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ a ∈ W, ∃ (b : BitVec 64) (n : Nat), R[a.1]? = some (b, n) ∧
    b.toNat + a.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + a.2.2

theorem written_win [Labels] {env : Env} {S : SState} {W : List (Nat × Nat × Nat)} (h : S.mem.all (inW W) = true)
    (p : BitVec 64) (hp : Written env S p) : Win env.regions W p := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hp
  obtain ⟨a, ha, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h w hw)
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc
  exact ⟨a, ha, b, sz, by rw [hc.1.1]; exact hb, by omega, by omega⟩

theorem goMem [Labels] {env : Env} {S : SState} {m : MachineData} {W : List (Nat × Nat × Nat)} (hwf : env.WFRo)
    (hm : Match env S m) (h : S.mem.all (inW W) = true) :
    SameOutside env.mem0 m.dmem (Win env.regions W) :=
  fun p hp => hm.sameOutside_ro hwf p fun hw => hp (written_win h p hw)

section
variable [Host]

theorem goSound {W : List (Nat × Nat × Nat)} {env : Env} (hwf : env.WFRo)
    {I : MachineState → Prop} {S' : SState} {x : Exit} {e : Nat} :
    ∀ (ds : List Directive) (k : Nat) (S : SState) (n N : Nat) (m : MachineData),
      ds.IsInfixAt Host.prog k → k + ds.length = e → go W ds S n = some (S', x, N) →
      (∀ l, x = .call l → env.ret = (Host.addrOf e).toBitVec) → Match env S m →
      (∀ j i, ds[j]? = some (.instr i) → ∀ m', SameOutside env.mem0 m'.dmem (Win env.regions W) →
        I ⟨m', Host.addrOf (k + j)⟩) →
      ∃ c, N = n + c ∧ Run I (fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf e) st) c
        ⟨m, Host.addrOf k⟩
  | [], k, S, n, N, m, _, he, h, _, hm, _ => by
    cases h
    exact ⟨0, rfl, hm, by rw [← he]; rfl⟩
  | d :: ds, k, S, n, N, m, hk, he, h, hret, hm, hI => by
    have hk' := hk.cons
    have he' : k + 1 + ds.length = e := by rw [← he, List.length_cons]; omega
    have hI' : ∀ j i, ds[j]? = some (.instr i) → ∀ m',
        SameOutside env.mem0 m'.dmem (Win env.regions W) → I ⟨m', Host.addrOf (k + 1 + j)⟩ := by
      intro j i hj m' hs
      have := hI (j + 1) i (by simpa using hj) m' hs
      rwa [show k + (j + 1) = k + 1 + j by omega] at this
    unfold go at h
    cases hall : S.mem.all (inW W) with
    | false => rw [hall] at h; cases h
    | true =>
      rw [hall] at h
      simp only [ite_true] at h
      cases d with
      | label l =>
        obtain ⟨c, hc, hr⟩ := goSound hwf ds (k + 1) S n N m hk'.2 he' h hret hm hI'
        rw [labelAddr hk'.1] at hr
        exact ⟨c, hc, hr⟩
      | byteArray _ => cases h
      | word _ _ => cases h
      | instr i =>
        dsimp only at h
        have h0 : I ⟨m, Host.addrOf k⟩ := hI 0 i rfl m (goMem hwf hm hall)
        cases hd : stepD (.instr i) S with
        | none => rw [hd] at h; cases h
        | some r =>
          obtain ⟨S₁, x₁⟩ := r
          rw [hd] at h
          have key : (∀ l, x₁ = .call l → env.ret = (Host.addrOf (k + 1)).toBitVec) →
              step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st => Match env S₁ st.data ∧
                PcOk env x₁ (Host.addrOf (k + 1)) st) := by
            intro hr
            refine stepExact hk'.1 ?_
            cases i with
            | regular aw w op =>
              cases aw with
              | W64 => exact stepOp_ok op S S₁ x₁ m ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ hwf hm hd hr
              | _ => cases hd
            | avx _ _ _ => cases hd
          have last : ds = [] → some (S₁, x₁, n + 1) = some (S', x, N) →
              ∃ c, N = n + c ∧ Run I (fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf e) st) c
                ⟨m, Host.addrOf k⟩ := by
            intro hds hs
            cases hs
            subst hds
            rw [← he'] at hret ⊢
            exact ⟨1, rfl, h0, key hret⟩
          have fall : x₁ = .fall → go W ds S₁ (n + 1) = some (S', x, N) →
              ∃ c, N = n + c ∧ Run I (fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf e) st) c
                ⟨m, Host.addrOf k⟩ := by
            intro hx hg
            subst hx
            have ex : ∃ c, N = n + 1 + c := by
              obtain ⟨m₁, hm₁⟩ : ∃ m₁, Match env S₁ m₁ := by
                have := key nofun
                revert this
                unfold step1
                generalize (Executable.step Host.exe ⟨m, Host.addrOf k⟩ Effects.done _) = ef
                intro hall'
                induction ef with
                | done a => exact ⟨a.data, hall'.1⟩
                | unimplemented _ => exact False.elim hall'
                | gp_unaligned _ _ => exact False.elim hall'
                | nonmem_load _ _ _ _ _ => exact False.elim hall'
                | nonmem_store _ _ _ _ _ => exact False.elim hall'
                | undefined f ih => exact ih (NondetSupportingType.from_hash 0) (hall' _)
                | require_read_access _ _ ih => exact ih () hall'
                | require_write_access _ _ ih => exact ih () hall'
                | require_exec_access _ _ ih => exact ih () hall'
              obtain ⟨c, hc, _⟩ := goSound hwf ds (k + 1) S₁ (n + 1) N m₁ hk'.2 he' hg hret hm₁ hI'
              exact ⟨c, hc⟩
            obtain ⟨c, hc⟩ := ex
            refine ⟨c + 1, by omega, h0, allMono (fun st ⟨hm₁, hpc⟩ => ?_) _ (key nofun)⟩
            obtain ⟨m₁, pc⟩ := st
            cases hpc
            obtain ⟨c', hc', hr⟩ := goSound hwf ds (k + 1) S₁ (n + 1) N m₁ hk'.2 he' hg hret hm₁ hI'
            have : c' = c := by omega
            exact this ▸ hr
          cases x₁ with
          | fall => exact fall rfl h
          | _ => cases ds with
            | nil => exact last rfl h
            | cons _ _ => cases h

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym

/-! ## Facts that survive a change of environment -/

mutual
/-- Values that depend on the regions, labels and variables only. -/
def stable : Sym → Bool
  | .lit _ | .var _ | .ptr _ _ | .label _ | .gotSlot _ => true
  | .bin _ _ a b => stable a && stable b
  | .un _ _ a => stable a
  | .ite c a b => stableB c && (stable a && stable b)
  | _ => false
def stableB : SBool → Bool
  | .lit _ => true
  | .not b => stableB b
  | .cmp _ _ a b => stable a && stable b
  | _ => false
end

mutual
theorem stable_eval [Labels] {e e' : Env} (hr : e.regions = e'.regions) (hv : e.vars = e'.vars) :
    ∀ v : Sym, stable v = true → v.eval e = v.eval e'
  | .lit _, _ => rfl
  | .var i, _ => congrFun hv i
  | .ptr r o, _ => by
    show e.base r + _ = e'.base r + _
    unfold Env.base
    rw [hr]
  | .label _, _ => rfl
  | .gotSlot _, _ => rfl
  | .bin op w a b, h => by
    have h' := (Bool.and_eq_true _ _).mp h
    show op.apply w (a.eval e) (b.eval e) = op.apply w (a.eval e') (b.eval e')
    rw [stable_eval hr hv a h'.1, stable_eval hr hv b h'.2]
  | .un op w a, h => by
    show op.apply w (a.eval e) = op.apply w (a.eval e')
    rw [stable_eval hr hv a h]
  | .ite c a b, h => by
    have h' := (Bool.and_eq_true _ _).mp h
    have h'' := (Bool.and_eq_true _ _).mp h'.2
    show (if c.eval e then a.eval e else b.eval e) = if c.eval e' then a.eval e' else b.eval e'
    rw [stableB_eval hr hv c h'.1, stable_eval hr hv a h''.1, stable_eval hr hv b h''.2]
  | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .tern _ _ _ _ _, h => by cases h
theorem stableB_eval [Labels] {e e' : Env} (hr : e.regions = e'.regions) (hv : e.vars = e'.vars) :
    ∀ c : SBool, stableB c = true → c.eval e = c.eval e'
  | .lit _, _ => rfl
  | .not b, h => by
    show (!b.eval e) = !b.eval e'
    rw [stableB_eval hr hv b h]
  | .cmp op w a b, h => by
    have h' := (Bool.and_eq_true _ _).mp h
    show op.apply w (a.eval e) (b.eval e) = op.apply w (a.eval e') (b.eval e')
    rw [stable_eval hr hv a h'.1, stable_eval hr hv b h'.2]
  | .and _ _, h | .or _ _, h | .beq _ _, h | .ite _ _ _, h | .msb _ _, h | .flagCF, h | .flagZF, h
  | .flagSF, h | .flagOF, h => by cases h
end

/-- The regions of a function's run: their bases and sizes, its variables, the read-only ones. -/
structure Geo where
  regions : List (BitVec 64 × Nat)
  vars : Nat → BitVec 64
  ro : List Nat

/-- What the executor is told about them. -/
structure Shape where
  sizes : List Nat
  ro : List Nat := []
  labels : List (Label × Nat) := []
  bounds : List (Nat × Nat) := []
  /-- `(i, j, r, o)`: variable `i` plus variable `j` is region `r`'s base plus `o`. -/
  aliases : List (Nat × Nat × Nat × Int) := []
  /-- `(l, r)`: region `r` is `l`'s GOT slot. -/
  gots : List (Label × Nat) := []

/-- Known registers and known words. -/
structure Abs where
  regs : List (Reg64 × Sym)
  slots : List Write := []

def Geo.env (G : Geo) (m : MachineData) (ret : BitVec 64) : Env where
  regs r := m.regs.get64 r
  flags := m.status
  mem0 := m.dmem
  regions := G.regions
  vars := G.vars
  ret := ret
  roRegions := G.ro

/-- A region's base. -/
def Geo.base (G : Geo) (r : Nat) : BitVec 64 := ((G.regions[r]?).map (·.1)).getD 0

structure Geo.Ok [Labels] (G : Geo) (Sh : Shape) : Prop where
  sizes : RegionsOk Sh.sizes G.regions
  ro : Sh.ro = G.ro
  noWrap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), G.regions[r]? = some (b, n) → b.toNat + n ≤ 2 ^ 64
  apart : ∀ (r r' : Nat) (b b' : BitVec 64) (n n' : Nat), r ∉ G.ro → r ≠ r' →
    G.regions[r]? = some (b, n) → G.regions[r']? = some (b', n') →
    b.toNat + n ≤ b'.toNat ∨ b'.toNat + n' ≤ b.toNat
  labels : AllOf (fun p : Label × Nat => G.base p.2 = (Labels.label p.1).toBitVec) Sh.labels
  bounds : AllOf (fun p : Nat × Nat => (G.vars p.1).toNat < p.2) Sh.bounds
  aliases : AllOf (fun p : Nat × Nat × Nat × Int => G.vars p.1 + G.vars p.2.1 =
    G.base p.2.2.1 + BitVec.ofInt 64 p.2.2.2) Sh.aliases
  gots : AllOf (fun p : Label × Nat => G.base p.2 = (Labels.gotSlot p.1).toBitVec) Sh.gots := by
    exact trivial

/-- The machine state has the facts of `A`. -/
structure Sat [Labels] (G : Geo) (A : Abs) (m : MachineData) : Prop where
  regs : ∀ r v, A.regs.lookup r = some v → m.regs.get64 r = v.eval (G.env m 0)
  slots : ∀ w ∈ A.slots, ∀ i < w.n, m.dmem.get? (G.base w.r + BitVec.ofNat 64 (w.off + i)) =
    some (byteOf (w.v.eval (G.env m 0)) i)
  mapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), G.regions[r]? = some (b, n) → ∀ i < n,
    (m.dmem.get? (b + BitVec.ofNat 64 i)).isSome

def Abs.toS (A : Abs) (Sh : Shape) : SState :=
  { init Sh.sizes A.regs Sh.labels (Sh.bounds.map fun p => (.var p.1, p.2))
      ((Sh.aliases.map fun p => (.bin .add .W64 (.var p.1) (.var p.2.1), p.2.2.1, p.2.2.2)) ++
        Sh.gots.map fun p => (.gotSlot p.1, p.2, 0)) with
    known := A.slots
    roRegions := Sh.ro }

def Abs.stable (A : Abs) : Bool :=
  A.regs.all (fun p => X64ExactTime.stable p.2) && A.slots.all (fun w => X64ExactTime.stable w.v)

variable [Labels] {G : Geo} {Sh : Shape} {A A' : Abs} {m m' : MachineData}

theorem Geo.Ok.wf (hG : G.Ok Sh) (hm : Sat G A m) (ret : BitVec 64) : (G.env m ret).WFRo where
  noWrap := hG.noWrap
  mapped := hm.mapped
  disjointOf := hG.apart

theorem Sat.match (hG : G.Ok Sh) (hm : Sat G A m) (hs : A.stable = true) (ret : BitVec 64) :
    Match (G.env m ret) (A.toS Sh) m where
  regs r v h := by
    change (init Sh.sizes A.regs Sh.labels (Sh.bounds.map fun p => (Sym.var p.1, p.2))
      ((Sh.aliases.map fun p => (.bin .add .W64 (.var p.1) (.var p.2.1), p.2.2.1, p.2.2.2)) ++
        Sh.gots.map fun p => (.gotSlot p.1, p.2, 0))).reg r =
      some v at h
    unfold SState.reg init at h
    rw [allRegs_map_getElem?] at h
    cases hl : A.regs.lookup r with
    | none => rw [hl] at h; cases h; rfl
    | some u =>
      rw [hl] at h
      cases h
      rw [hm.regs r u hl]
      refine stable_eval (e := G.env m 0) (e' := G.env m ret) rfl rfl u ?_
      have := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hs).1 (r, u)
      refine this ?_
      clear hm this
      generalize A.regs = l at hl
      induction l with
      | nil => cases hl
      | cons p l ih =>
        rw [List.lookup_cons] at hl
        cases hp : r == p.1 with
        | true =>
          rw [hp] at hl
          cases hl
          rw [Reg64.eq_of_beq hp]
          exact List.mem_cons_self
        | false => rw [hp] at hl; exact List.mem_cons_of_mem _ (ih hl)
  flags := by
    refine ⟨fun b h => ?_, fun b h => ?_, fun b h => ?_, fun b h => ?_⟩ <;> cases h <;> rfl
  regions r n h := regionsOk_getElem? hG.sizes h
  mem _ _ _ _ _ _ := rfl
  labels l r h := lookup_of_allOf (P := fun l r => G.base r = (Labels.label l).toBitVec)
    (fun _ _ h => by simpa using h) hG.labels h
  bounds x n h := by
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
    cases hpe
    exact mem_of_allOf hG.bounds hp
  aliases x r o h := by
    have hmem := mem_of_lookup h
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
      cases hpe
      have := mem_of_allOf hG.aliases hp
      show ext .W64 (low .W64 (G.vars p.1) + low .W64 (G.vars p.2.1)) = _
      rw [ext_W64, low_W64, low_W64]
      exact this
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
      cases hpe
      exact (mem_of_allOf hG.gots hp).symm.trans (BitVec.add_zero _).symm
  outside _ _ := rfl
  known w hw i hi := by
    have h1 := hm.slots w hw i hi
    rw [stable_eval (e := G.env m 0) (e' := G.env m ret) rfl rfl w.v
      (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hs).2 w hw)] at h1
    exact h1
  roRegions := hG.ro

/-- The word `w` is what the block leaves there. -/
def slotOk (sizes : List Nat) (S : SState) (w : Write) : Bool :=
  (match sizes[w.r]? with
    | some n => Nat.ble (w.off + w.n) n
    | none => false) &&
  (match firstOverlap w.r w.off w.n S.mem with
    | some u => decide (u = w)
    | none => S.known.any fun u => decide (u = w))

/-- The facts of `A` hold after a block that ends in `S`. -/
def leaves (sizes : List Nat) (S : SState) (A : Abs) : Bool :=
  A.stable && A.regs.all (fun p => decide (S.reg p.1 = some p.2)) && A.slots.all (slotOk sizes S)

theorem leavesSound {S : SState} {ret : BitVec 64} (hG : G.Ok Sh) (hm : Sat G A m)
    (hs : Match (G.env m ret) S m') (h : leaves Sh.sizes S A' = true) : Sat G A' m' := by
  simp only [leaves, Bool.and_eq_true] at h
  obtain ⟨⟨hst, hr⟩, hw⟩ := h
  have hwf := hG.wf hm ret
  have stab : ∀ v : Sym, stable v = true → v.eval (G.env m ret) = v.eval (G.env m' 0) :=
    stable_eval rfl rfl
  have hst' := (Bool.and_eq_true _ _).mp hst
  refine ⟨fun r v hv => ?_, fun w hwA i hi => ?_, fun r b n hb i hi => ?_⟩
  · have hmem : (r, v) ∈ A'.regs := by
      clear hst hr hst'
      generalize A'.regs = l at hv
      induction l with
      | nil => cases hv
      | cons p l ih =>
        rw [List.lookup_cons] at hv
        cases hp : r == p.1 with
        | true =>
          rw [hp] at hv
          cases hv
          rw [Reg64.eq_of_beq hp]
          exact List.mem_cons_self
        | false => rw [hp] at hv; exact List.mem_cons_of_mem _ (ih hv)
    rw [← stab v (List.all_eq_true.mp hst'.1 _ hmem)]
    exact hs.regs r v (of_decide_eq_true (List.all_eq_true.mp hr _ hmem))
  · have hok := List.all_eq_true.mp hw w hwA
    rw [← stab w.v (List.all_eq_true.mp hst'.2 w hwA)]
    simp only [slotOk, Bool.and_eq_true] at hok
    obtain ⟨hsz, hov⟩ := hok
    cases hz : Sh.sizes[w.r]? with
    | none => rw [hz] at hsz; cases hsz
    | some n =>
      rw [hz] at hsz
      have hle : w.off + w.n ≤ n := Nat.ble_eq.mp hsz
      obtain ⟨b, hb⟩ := regionsOk_getElem? hG.sizes hz
      have hbase : G.base w.r = b := by unfold Geo.base; rw [hb]; rfl
      rw [hbase, hs.mem w.r b n hb (w.off + i) (by omega)]
      unfold memByte
      cases hf : firstOverlap w.r w.off w.n S.mem with
      | some u =>
        rw [hf] at hov
        have hu : u = w := of_decide_eq_true hov
        rw [hu] at hf
        rw [findWrite_some hf ⟨Nat.le_refl _, Nat.le_refl _⟩ (Nat.le_add_right _ i) (by omega),
          Nat.add_sub_cancel_left]
      | none =>
        rw [hf] at hov
        obtain ⟨u, hu, hue⟩ := List.any_eq_true.mp hov
        have hu' : u = w := of_decide_eq_true hue
        rw [findWrite_none hf (Nat.le_add_right _ i) (by omega)]
        have := hs.known w (hu' ▸ hu) i hi
        rwa [Env.base_eq hb] at this
  · exact hs.kept_ro hwf _ (hm.mapped r b n hb i hi)

/-- Runs the block `ds` from the facts `A`; its exit and number of steps if it leaves the facts
`A'` and writes only in the windows `W`. -/
def check (Sh : Shape) (W : List (Nat × Nat × Nat)) (A : Abs) (ds : List Directive) (A' : Abs) :
    Option (Exit × Nat) :=
  if A.stable then
    match go W ds (A.toS Sh) 0 with
    | some (S, x, c) => if leaves Sh.sizes S A' && S.mem.all (inW W) then some (x, c) else none
    | none => none
  else none

end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host] {G : Geo} {Sh : Shape} {A A' : Abs}

theorem seg {W : List (Nat × Nat × Nat)} {ds : List Directive} {k c : Nat} {x : Exit} {ret : BitVec 64}
    (hG : G.Ok Sh) (hk : ds.IsInfixAt Host.prog k) (hc : check Sh W A ds A' = some (x, c))
    {m : MachineData} (hm : Sat G A m)
    (hret : ∀ l, x = .call l → ret = (Host.addrOf (k + ds.length)).toBitVec)
    {I : MachineState → Prop}
    (hI : ∀ j i, ds[j]? = some (.instr i) → ∀ m', SameOutside m.dmem m'.dmem (Win G.regions W) →
      I ⟨m', Host.addrOf (k + j)⟩) :
    Run I (fun st => (Sat G A' st.data ∧ SameOutside m.dmem st.data.dmem (Win G.regions W) ∧
      Kept m.dmem st.data.dmem) ∧ PcOk (G.env m ret) x (Host.addrOf (k + ds.length)) st) c
      ⟨m, Host.addrOf k⟩ := by
  unfold check at hc
  cases hst : A.stable with
  | false => rw [hst] at hc; cases hc
  | true =>
    rw [hst] at hc
    simp only [ite_true] at hc
    cases hg : go W ds (A.toS Sh) 0 with
    | none => rw [hg] at hc; cases hc
    | some r =>
      obtain ⟨S, y, N⟩ := r
      rw [hg] at hc
      dsimp only at hc
      cases hl : leaves Sh.sizes S A' && S.mem.all (inW W) with
      | false => rw [hl] at hc; cases hc
      | true =>
        rw [hl] at hc
        cases hc
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hl
        have hwf := hG.wf hm ret
        obtain ⟨c', hc', hr⟩ := goSound (env := G.env m ret) hwf (I := I) ds k (A.toS Sh) 0 c m hk
          rfl hg hret (hm.match hG hst ret) hI
        rw [Nat.zero_add] at hc'
        rw [hc']
        exact Run.mono (fun _ h => h) (fun st ⟨hs, hp⟩ =>
          ⟨⟨leavesSound hG hm hs h1, goMem hwf hs h2, hs.kept_ro hwf⟩, hp⟩) _ _ hr

/-! ## Calls -/

/-- A return to the address at RSP: RSP 8 above, the callee-saved registers restored, no byte
changed outside `R` and every byte still mapped. -/
structure Done (R : BitVec 64 → Prop) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  saved : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  same : SameOutside m.dmem st.data.dmem R
  kept : Kept m.dmem st.data.dmem

/-- From `entry`, in a state satisfying `P`, every execution returns after exactly `N` steps; until
then its pc is in `C` and memory is changed only in `R`. -/
def Exact (entry : Int64) (C : Int64 → Prop) (P : MachineData → Prop)
    (R : MachineData → BitVec 64 → Prop) (N : MachineData → Nat) : Prop :=
  ∀ m, P m → Run (fun st => C st.pc ∧ SameOutside m.dmem st.data.dmem (R m)) (Done (R m) m) (N m)
    ⟨m, entry⟩

/-- The facts of `A` that survive a call that writes in the windows `W`. -/
def survive (W : List (Nat × Nat × Nat)) (A A' : Abs) : Bool :=
  A'.stable && (A'.regs.all fun p =>
    if p.1 == .rsp then
      match A.regs.lookup .rsp, p.2 with
      | some (.ptr r o), .ptr r' o' => r == r' && o' == o + 8
      | _, _ => false
    else calleeSaved p.1 && decide (A.regs.lookup p.1 = some p.2)) &&
  A'.slots.all fun w => A.slots.any (fun u => decide (u = w)) && W.all fun a =>
    a.1 != w.r || Nat.ble (w.off + w.n) a.2.1 || Nat.ble a.2.2 w.off

/-- Which of the windows' regions are writable and long enough. -/
def winOk (Sh : Shape) (W : List (Nat × Nat × Nat)) : Bool :=
  W.all fun a => !(Sh.ro.contains a.1) && match Sh.sizes[a.1]? with
    | some n => Nat.ble a.2.2 n
    | none => false

def slotsIn (Sh : Shape) (A : Abs) : Bool :=
  A.slots.all fun w => match Sh.sizes[w.r]? with
    | some n => Nat.ble (w.off + w.n) n
    | none => false

omit [Host] in
theorem mem_of_lookupReg {l : List (Reg64 × Sym)} {r : Reg64} {v : Sym}
    (hv : l.lookup r = some v) : (r, v) ∈ l := by
  induction l with
  | nil => cases hv
  | cons p l ih =>
    rw [List.lookup_cons] at hv
    cases hp : r == p.1 with
    | true =>
      rw [hp] at hv
      cases hv
      rw [Reg64.eq_of_beq hp]
      exact List.mem_cons_self
    | false => rw [hp] at hv; exact List.mem_cons_of_mem _ (ih hv)

/-- A byte of a known word outside the windows is not in them. -/
theorem notWin (hG : G.Ok Sh) {W : List (Nat × Nat × Nat)} (hW : winOk Sh W = true)
    {r : Nat} {b : BitVec 64} {n o : Nat} (hb : G.regions[r]? = some (b, n)) (ho : o < n)
    (ha : ∀ a ∈ W, a.1 ≠ r ∨ o < a.2.1 ∨ a.2.2 ≤ o) :
    ¬ Win G.regions W (b + BitVec.ofNat 64 o) := by
  rintro ⟨a, haW, b', n', hb', h1, h2⟩
  have hnw := hG.noWrap r b n hb
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  have hw := List.all_eq_true.mp hW a haW
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hw
  obtain ⟨hro, hsz⟩ := hw
  cases hz : Sh.sizes[a.1]? with
  | none => rw [hz] at hsz; cases hsz
  | some z =>
    rw [hz] at hsz
    have hle : a.2.2 ≤ z := Nat.ble_eq.mp hsz
    obtain ⟨b'', hb''⟩ := regionsOk_getElem? hG.sizes hz
    rw [hb''] at hb'
    cases hb'
    rcases ha a haW with hne | hlt
    · have := hG.apart a.1 r b' b n' n (hG.ro ▸ hro) hne hb'' hb
      omega
    · by_cases hne : a.1 = r
      · rw [hne, hb] at hb''
        cases hb''
        omega
      · have := hG.apart a.1 r b' b n' n (hG.ro ▸ hro) hne hb'' hb
        omega

theorem Sat.after {W : List (Nat × Nat × Nat)} (hG : G.Ok Sh) {m : MachineData} {st : MachineState}
    {R : BitVec 64 → Prop} (hm : Sat G A m) (hd : Done R m st)
    (hR : ∀ p, R p → Win G.regions W p)
    (hc : (survive W A A' && winOk Sh W && slotsIn Sh A) = true) : Sat G A' st.data := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hc, hW⟩, hin⟩ := hc
  simp only [survive, Bool.and_eq_true] at hc
  obtain ⟨⟨hst, hr⟩, hs⟩ := hc
  have hst' := (Bool.and_eq_true _ _).mp hst
  have stab : ∀ v : Sym, stable v = true → v.eval (G.env m 0) = v.eval (G.env st.data 0) :=
    stable_eval rfl rfl
  refine ⟨fun r v hv => ?_, fun w hw i hi => ?_, fun r b n hb i hi => hd.kept _ (hm.mapped r b n hb i hi)⟩
  · have hmem := mem_of_lookupReg hv
    have h := List.all_eq_true.mp hr _ hmem
    dsimp only at h
    cases hrsp : r == Reg64.rsp with
    | true =>
      rw [hrsp] at h
      simp only [ite_true] at h
      cases Reg64.eq_of_beq hrsp
      cases hl : A.regs.lookup .rsp with
      | none => rw [hl] at h; cases h
      | some u =>
        rw [hl] at h
        cases u <;> try (cases h; done)
        cases v <;> try (cases h; done)
        rename_i r₁ o₁ r₂ o₂
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
        have h1 : r₁ = r₂ := by simpa using h1
        have h2 : o₂ = o₁ + 8 := by simpa using h2
        subst h1 h2
        have e1 := hd.rsp
        have e2 := hm.regs _ _ hl
        show st.data.regs.get64 .rsp = G.base r₁ + BitVec.ofInt 64 (o₁ + 8)
        change st.data.regs.get64 .rsp = m.regs.get64 .rsp + 8#64 at e1
        rw [e1, e2]
        show G.base r₁ + BitVec.ofInt 64 o₁ + 8#64 = _
        rw [BitVec.ofInt_add, ← BitVec.add_assoc]
        rfl
    | false =>
      rw [hrsp] at h
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
      rw [← stab v (List.all_eq_true.mp hst'.1 _ hmem), hd.saved r h.1]
      exact hm.regs r v (of_decide_eq_true h.2)
  · have h := List.all_eq_true.mp hs w hw
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨u, hu, hue⟩ := List.any_eq_true.mp h1
    have hu' : u = w := of_decide_eq_true hue
    subst hu'
    rw [← stab u.v (List.all_eq_true.mp hst'.2 u hw), ← hm.slots u hu i hi]
    have hz := List.all_eq_true.mp hin u hu
    cases hsz : Sh.sizes[u.r]? with
    | none => rw [hsz] at hz; cases hz
    | some n =>
      rw [hsz] at hz
      have hle : u.off + u.n ≤ n := Nat.ble_eq.mp hz
      obtain ⟨b, hb⟩ := regionsOk_getElem? hG.sizes hsz
      have hbase : G.base u.r = b := by unfold Geo.base; rw [hb]; rfl
      rw [hbase]
      refine hd.same _ fun hp => notWin hG hW hb (by omega) (fun a ha => ?_) (hR _ hp)
      have := List.all_eq_true.mp h2 a ha
      simp only [Bool.or_eq_true, bne_iff_ne, Nat.ble_eq] at this
      omega

/-! ## Segments and calls of a placed function, relative to its entry -/

/-- The pc is at an instruction of `F`, placed at `k`. -/
def At (F : List Directive) (k : Nat) (pc : Int64) : Prop :=
  ∃ j i, F[j]? = some (.instr i) ∧ pc = Host.addrOf (k + j)

/-- What holds at every step of a run entered in `m₀`. -/
def In (C : Int64 → Prop) (m₀ : MachineData) (R : BitVec 64 → Prop) (st : MachineState) : Prop :=
  C st.pc ∧ SameOutside m₀.dmem st.data.dmem R

structure Fr (m₀ : MachineData) (R : BitVec 64 → Prop) (m : MachineData) : Prop where
  same : SameOutside m₀.dmem m.dmem R
  kept : Kept m₀.dmem m.dmem

omit [Host] in
theorem Fr.refl (m₀ : MachineData) (R : BitVec 64 → Prop) : Fr m₀ R m₀ :=
  ⟨fun _ _ => rfl, fun _ h => h⟩

omit [Host] in
theorem Fr.trans {m₀ m m' : MachineData} {R R' : BitVec 64 → Prop} (h : Fr m₀ R m)
    (hs : SameOutside m.dmem m'.dmem R') (hk : Kept m.dmem m'.dmem) (hR : ∀ p, R' p → R p) :
    Fr m₀ R m' :=
  ⟨fun p hp => (hs p fun h' => hp (hR p h')).trans (h.same p hp), fun p hp => hk p (h.kept p hp)⟩

theorem infixAt {F : List Directive} {k i j : Nat} (hp : Placed F k)
    (hj : (Nat.ble i j && Nat.ble j F.length) = true) :
    ((F.drop i).take (j - i)).IsInfixAt Host.prog (k + i) := by
  obtain ⟨t, ht⟩ := hp.1
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hj
  have h1 := Nat.ble_eq.mp h1
  have h2 := Nat.ble_eq.mp h2
  refine ⟨F.drop j ++ t, ?_⟩
  rw [← List.drop_drop, ← ht, List.drop_append_of_le_length (by omega), ← List.append_assoc]
  congr 1
  have : F.drop j = (F.drop i).drop (j - i) := by rw [List.drop_drop]; congr 1; omega
  rw [this, List.take_append_drop]

variable {F : List Directive} {k i j c : Nat} {C : Int64 → Prop} {R : BitVec 64 → Prop}
  {m₀ m : MachineData} {W : List (Nat × Nat × Nat)} {x : Exit}

/-- `segF`, with what the segment itself changes. -/
theorem segF' (ret : BitVec 64) (hG : G.Ok Sh) (hp : Placed F k)
    (hj : (Nat.ble i j && Nat.ble j F.length) = true)
    (hc : check Sh W A ((F.drop i).take (j - i)) A' = some (x, c)) (hm : Sat G A m) (h0 : Fr m₀ R m)
    (hret : ∀ l, x = .call l → ret = (Host.addrOf (k + j)).toBitVec)
    (hC : ∀ pc, At F k pc → C pc) (hW : ∀ p, Win G.regions W p → R p) :
    Run (In C m₀ R) (fun st => ((Sat G A' st.data ∧ Fr m₀ R st.data) ∧
      PcOk (G.env m ret) x (Host.addrOf (k + j)) st) ∧
      SameOutside m.dmem st.data.dmem (Win G.regions W)) c ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hj
  have h1 := Nat.ble_eq.mp h1
  have h2 := Nat.ble_eq.mp h2
  have hlen : k + i + ((F.drop i).take (j - i)).length = k + j := by
    rw [List.length_take, List.length_drop]; omega
  have := seg (ret := ret) hG (infixAt hp hj) hc hm (by rw [hlen]; exact hret)
    (I := In C m₀ R) (fun t q ht m' hs => by
      rw [List.getElem?_take] at ht
      by_cases hlt : t < j - i
      · rw [ite_pos hlt, List.getElem?_drop] at ht
        exact ⟨hC _ ⟨i + t, q, ht, by rw [Nat.add_assoc]⟩,
          fun p hp => (hs p fun h' => hp (hW p h')).trans (h0.same p hp)⟩
      · rw [ite_neg hlt] at ht; cases ht)
  rw [hlen] at this
  exact Run.mono (fun _ h => h) (fun st ⟨⟨a, b, d⟩, e⟩ => ⟨⟨⟨a, h0.trans b d hW⟩, e⟩, b⟩) _ _ this

theorem segF (ret : BitVec 64) (hG : G.Ok Sh) (hp : Placed F k)
    (hj : (Nat.ble i j && Nat.ble j F.length) = true)
    (hc : check Sh W A ((F.drop i).take (j - i)) A' = some (x, c)) (hm : Sat G A m) (h0 : Fr m₀ R m)
    (hret : ∀ l, x = .call l → ret = (Host.addrOf (k + j)).toBitVec)
    (hC : ∀ pc, At F k pc → C pc) (hW : ∀ p, Win G.regions W p → R p) :
    Run (In C m₀ R) (fun st => (Sat G A' st.data ∧ Fr m₀ R st.data) ∧
      PcOk (G.env m ret) x (Host.addrOf (k + j)) st) c ⟨m, Host.addrOf (k + i)⟩ :=
  Run.mono (fun _ h => h) (fun _ h => h.1) _ _ (segF' ret hG hp hj hc hm h0 hret hC hW)

/-- `Exact`, with a relation `E` between the memory at the call and at the return. -/
def ExactP (entry : Int64) (C : Int64 → Prop) (P : MachineData → Prop)
    (R : MachineData → BitVec 64 → Prop) (N : MachineData → Nat)
    (E : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Run (fun st => C st.pc ∧ SameOutside m.dmem st.data.dmem (R m))
    (fun st => Done (R m) m st ∧ E m st.data) (N m) ⟨m, entry⟩

theorem ExactP.exact {entry : Int64} {C : Int64 → Prop} {P : MachineData → Prop}
    {R : MachineData → BitVec 64 → Prop} {N : MachineData → Nat} {E : MachineData → MachineData → Prop}
    (h : ExactP entry C P R N E) : Exact entry C P R N :=
  fun m hP => Run.mono (fun _ h => h) (fun _ h => h.1) _ _ (h m hP)

theorem callP {entry next : Int64} {C' : Int64 → Prop} {P : MachineData → Prop}
    {R' : MachineData → BitVec 64 → Prop} {N : MachineData → Nat} {E : MachineData → MachineData → Prop}
    (he : ExactP entry C' P R' N E)
    (hG : G.Ok Sh) {st : MachineState} (hpc : st.pc = entry ∧ retOf st.data = next)
    (hm : Sat G A st.data) (h0 : Fr m₀ R st.data) (hP : P st.data)
    (hR : ∀ p, R' st.data p → Win G.regions W p) (hW : ∀ p, Win G.regions W p → R p)
    (hC : ∀ pc, C' pc → C pc)
    (hc : (survive W A A' && winOk Sh W && slotsIn Sh A) = true) :
    Run (In C m₀ R) (fun st' => ((Sat G A' st'.data ∧ Fr m₀ R st'.data) ∧ st'.pc = next) ∧
      E st.data st'.data) (N st.data) st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨rfl, rfl⟩ := hpc
  exact Run.mono (fun s ⟨h1, h2⟩ => ⟨hC _ h1, fun p hp =>
      (h2 p fun h' => hp (hW p (hR p h'))).trans (h0.same p hp)⟩)
    (fun s ⟨hd, hE⟩ => ⟨⟨⟨hm.after hG hd hR hc, h0.trans hd.same hd.kept fun p h => hW p (hR p h)⟩,
      hd.pc⟩, hE⟩) _ _ (he m hP)

theorem callF {entry next : Int64} {C' : Int64 → Prop} {P : MachineData → Prop}
    {R' : MachineData → BitVec 64 → Prop} {N : MachineData → Nat} (he : Exact entry C' P R' N)
    (hG : G.Ok Sh) {st : MachineState} (hpc : st.pc = entry ∧ retOf st.data = next)
    (hm : Sat G A st.data) (h0 : Fr m₀ R st.data) (hP : P st.data)
    (hR : ∀ p, R' st.data p → Win G.regions W p) (hW : ∀ p, Win G.regions W p → R p)
    (hC : ∀ pc, C' pc → C pc)
    (hc : (survive W A A' && winOk Sh W && slotsIn Sh A) = true) :
    Run (In C m₀ R) (fun st' => (Sat G A' st'.data ∧ Fr m₀ R st'.data) ∧ st'.pc = next)
      (N st.data) st :=
  Run.mono (fun _ h => h) (fun _ h => h.1) _ _ (callP (E := fun _ _ => True)
    (fun m hP => Run.mono (fun _ h => h) (fun _ h => ⟨h, trivial⟩) _ _ (he m hP))
    hG hpc hm h0 hP hR hW hC hc)

/-- The facts of `A` in a machine state, one by one. -/
theorem satMk {G : Geo} {A : Abs} {m : MachineData}
    (hr : AllOf (fun p => m.regs.get64 p.1 = p.2.eval (G.env m 0)) A.regs)
    (hs : AllOf (fun w : Write => ∀ i < w.n,
      m.dmem.get? (G.base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (G.env m 0)) i)) A.slots)
    (hm : AllOf (fun e : BitVec 64 × Nat => Mapped m.dmem e.1 e.2) G.regions) : Sat G A m where
  regs _ _ h := lookup_of_allOf (P := fun r v => m.regs.get64 r = v.eval (G.env m 0))
    (fun _ _ => Reg64.eq_of_beq) hr h
  slots _ hw := mem_of_allOf hs hw
  mapped _ _ _ hb := mem_of_allOf hm (List.mem_of_getElem? hb)

omit [Host] in
theorem byteOf_toNat (x : BitVec 64) (t : Nat) : (byteOf x t).toNat = x.toNat / 2 ^ (8 * t) % 256 := by
  show (UInt8.ofNat _).toNat = _
  rw [UInt8.toNat_ofNat']

/-- The 8-byte little-endian word at `a`. -/
def wordAt (m : MachineData) (a : BitVec 64) : BitVec 64 :=
  BitVec.ofInt 64 ((Mem.loadInt m.dmem a 8).getD 0)

omit [Host] in
theorem wordBytes {m : MachineData} {a : BitVec 64} (h : Mapped m.dmem a 8) (i : Nat) (hi : i < 8) :
    m.dmem.get? (a + BitVec.ofNat 64 i) = some (byteOf (wordAt m a) i) := by
  let f : Nat → UInt8 := fun i => (m.dmem.get? (a + BitVec.ofNat 64 i)).getD 0
  have hf : ∀ i < 8, m.dmem.get? (a + BitVec.ofNat 64 i) = some (f i) := fun i hi => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i hi)
    show _ = some ((m.dmem.get? _).getD 0)
    rw [hv]; rfl
  have hl := loadInt_of_get? m.dmem a 8 f hf
  have hret : wordAt m a = BitVec.ofInt 64 (Int.ofBytes ((List.range 8).map f)) := by
    unfold wordAt
    rw [hl]
    rfl
  rw [hf i hi, hret]
  congr 1
  let e : Env :=
    { regs := fun _ => 0, flags := m.status, mem0 := m.dmem, regions := [(a, 8)] }
  have key := byteOf_load (env := e) (r := 0) (off := 0) (n := 8) (t := i) hi (Nat.le_refl 8)
  unfold Env.load at key
  have hb : e.base 0 = a := rfl
  rw [hb] at key
  simp only [Nat.zero_add] at key
  exact key.symm

omit [Host] in
/-- The bytes at RSP are those of the return address. -/
theorem retBytes {m : MachineData} (h : Mapped m.dmem (rspOf m) 8) (i : Nat) (hi : i < 8) :
    m.dmem.get? (rspOf m + BitVec.ofNat 64 i) = some (byteOf (retOf m).toBitVec i) :=
  wordBytes h i hi

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym

/-! ## Values without region pointers -/

def plain : Sym → Bool
  | .lit _ | .var _ | .label _ | .gotSlot _ => true
  | .bin _ _ a b => plain a && plain b
  | .un _ _ a => plain a
  | _ => false

theorem plain_eval [Labels] {e e' : Env} (hv : e.vars = e'.vars) :
    ∀ v : Sym, plain v = true → v.eval e = v.eval e'
  | .lit _, _ => rfl
  | .var i, _ => congrFun hv i
  | .label _, _ => rfl
  | .gotSlot _, _ => rfl
  | .bin op w a b, h => by
    have h' := (Bool.and_eq_true _ _).mp h
    show op.apply w (a.eval e) (b.eval e) = op.apply w (a.eval e') (b.eval e')
    rw [plain_eval hv a h'.1, plain_eval hv b h'.2]
  | .un op w a, h => by
    show op.apply w (a.eval e) = op.apply w (a.eval e')
    rw [plain_eval hv a h]
  | .ptr _ _, h | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .tern _ _ _ _ _, h
  | .ite _ _ _, h => by cases h

/-- Register facts without pointers carry over to other regions. -/
theorem Sat.regeo [Labels] {G G' : Geo} {A : Abs} {m : MachineData} (h : Sat G A m)
    (hv : G.vars = G'.vars) (hp : A.regs.all (fun p => plain p.2) = true)
    (hm : AllOf (fun e : BitVec 64 × Nat => Mapped m.dmem e.1 e.2) G'.regions) :
    Sat G' ⟨A.regs, []⟩ m where
  regs r v hr := by
    rw [h.regs r v hr]
    exact plain_eval (e := G.env m 0) (e' := G'.env m 0) hv v
      (List.all_eq_true.mp hp _ (mem_of_lookupReg hr))
  slots _ hw := by cases hw
  mapped _ _ _ hb := mem_of_allOf hm (List.mem_of_getElem? hb)

theorem bits3 (x : BitVec 64) :
    (x.getLsbD 0 = false ∧ x.getLsbD 1 = false ∧ x.getLsbD 2 = false) ↔ 8 ∣ x.toNat := by
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  omega

theorem low7 (y : BitVec 8) :
    (y &&& 7#8 = 0#8) ↔ (y.getLsbD 0 = false ∧ y.getLsbD 1 = false ∧ y.getLsbD 2 = false) := by
  revert y; decide +kernel

variable [Labels] {env : Env}

omit [Labels] in
theorem dvdOr (x y : BitVec 64) :
    8 ∣ (ext .W32 (low .W32 x ||| low .W32 y)).toNat ↔ 8 ∣ x.toNat ∧ 8 ∣ y.toNat := by
  have h : ∀ i, i < 3 → (ext .W32 (low .W32 x ||| low .W32 y)).getLsbD i =
      (x.getLsbD i || y.getLsbD i) := by
    intro i hi
    change (((x.setWidth 32 ||| y.setWidth 32) : BitVec 32).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    have h1 : decide (i < 64) = true := decide_eq_true (by omega)
    have h2 : decide (i < 32) = true := decide_eq_true (by omega)
    rw [h1, h2, Bool.true_and, Bool.true_and, Bool.true_and]
  rw [← bits3, ← bits3, ← bits3, h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  simp only [Bool.or_eq_false_iff]
  constructor
  · exact fun ⟨a, b, c⟩ => ⟨⟨a.1, b.1, c.1⟩, a.2, b.2, c.2⟩
  · exact fun ⟨⟨a, b, c⟩, a', b', c'⟩ => ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩

omit [Labels] in
theorem dvdTrunc (x : BitVec 64) : 8 ∣ (ext .W32 (low .W32 x)).toNat ↔ 8 ∣ x.toNat := by
  rw [toNat_ext, toNat_low]
  change 8 ∣ x.toNat % 2 ^ 32 ↔ _
  omega

theorem alignTest (T : Sym) :
    (SBool.cmp .eq .W8 (.bin .and .W8 T (.lit 7)) (.lit 0)).eval env = true ↔
      8 ∣ (T.eval env).toNat := by
  show (low .W8 (ext .W8 (low .W8 (T.eval env) &&& low .W8 (BitVec.ofNat 64 7))) ==
    low .W8 (BitVec.ofNat 64 0)) = true ↔ _
  rw [low_ext, beq_iff_eq]
  generalize T.eval env = x
  change (x.setWidth 8 &&& 7#8 = 0#8) ↔ _
  rw [low7, ← bits3, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  exact Iff.rfl

/-- `testq x, x` sets ZF when `x` is zero. -/
theorem zeroTest (T : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 T T) (.lit 0)).eval env = true ↔
      (T.eval env).toNat = 0 := by
  show (low .W64 (ext .W64 (low .W64 (T.eval env) &&& low .W64 (T.eval env))) ==
    low .W64 (BitVec.ofNat 64 0)) = true ↔ _
  rw [low_ext, low_W64, low_W64, BitVec.and_self, beq_iff_eq, ← BitVec.toNat_inj]
  exact Iff.rfl

/-! ## `memcpy` -/

/-- The entry's registers, the loop counter and the return address. -/
def mv (m : MachineData) (i : Nat) : Nat → BitVec 64
  | 0 => reg m .rdi | 1 => reg m .rsi | 2 => reg m .rdx | 3 => BitVec.ofNat 64 i | 4 => rspOf m
  | 5 => reg m .rbx | 6 => reg m .rbp | 7 => reg m .r12 | 8 => reg m .r13 | 9 => reg m .r14
  | 10 => reg m .r15 | 11 => (retOf m).toBitVec | _ => 0

def keep : List (Reg64 × Sym) :=
  [(.rsp, .var 4), (.rbx, .var 5), (.rbp, .var 6), (.r12, .var 7), (.r13, .var 8), (.r14, .var 9),
    (.r15, .var 10)]

end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host]

theorem geoNil (v : Nat → BitVec 64) : (Geo.mk [] v []).Ok { sizes := [] } where
  sizes := trivial
  ro := rfl
  noWrap _ _ _ h := by cases h
  apart _ _ _ _ _ _ _ _ h := by cases h
  labels := trivial
  bounds := trivial
  aliases := trivial

theorem satEntry (m : MachineData) :
    Sat ⟨[], mv m 0, []⟩ ⟨(.rdi, .var 0) :: (.rsi, .var 1) :: (.rdx, .var 2) :: keep, []⟩ m :=
  satMk ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ trivial trivial

/-- The final `ret`, from the entry's RSP and callee-saved registers. -/
theorem retRun {F : List Directive} {k i j : Nat} (hp : Placed F k) {C : Int64 → Prop}
    {R : BitVec 64 → Prop} {m₀ m : MachineData} (hC : ∀ pc, At F k pc → C pc)
    (hj : (Nat.ble i j && Nat.ble j F.length) = true)
    (hc : check { sizes := [8] } [] ⟨(.rsp, .ptr 0 0) :: keep.tail, [⟨0, 0, 8, .var 11⟩]⟩
      ((F.drop i).take (j - i)) ⟨(.rsp, .ptr 0 8) :: keep.tail, []⟩ = some (.ret (.var 11), 1))
    (hstk : StackOk m₀ 0) (hR : ∀ i < 8, ¬ R (rspOf m₀ + BitVec.ofNat 64 i))
    (hm : Sat ⟨[], mv m₀ 0, []⟩ ⟨keep, []⟩ m) (h0 : Fr m₀ R m) :
    Run (In C m₀ R) (fun st => Done R m₀ st ∧ ∀ p, st.data.dmem.get? p = m.dmem.get? p) 1
      ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨-, hnw, hmap⟩ := hstk
  rw [show rspOf m₀ - BitVec.ofNat 64 0 = rspOf m₀ from BitVec.sub_zero _, Nat.zero_add] at hmap
  have hG : (Geo.mk [(rspOf m₀, 8)] (mv m₀ 0) []).Ok { sizes := [8] } :=
    { sizes := ⟨rfl, trivial⟩
      ro := rfl
      noWrap := fun r b n h => by
        cases r with
        | zero => cases h; exact hnw
        | succ r => cases h
      apart := fun r r' b b' n n' _ hne h h' => by
        cases r with
        | zero => cases r' with
          | zero => exact absurd rfl hne
          | succ _ => cases h'
        | succ _ => cases h
      labels := trivial
      bounds := trivial
      aliases := trivial }
  have hs : Sat (Geo.mk [(rspOf m₀, 8)] (mv m₀ 0) [])
      ⟨(.rsp, .ptr 0 0) :: keep.tail, [⟨0, 0, 8, .var 11⟩]⟩ m := by
    refine satMk ⟨?_, hm.regs .rbx _ rfl, hm.regs .rbp _ rfl, hm.regs .r12 _ rfl,
      hm.regs .r13 _ rfl, hm.regs .r14 _ rfl, hm.regs .r15 _ rfl, trivial⟩ ⟨fun i hi => ?_, trivial⟩
      ⟨fun i hi => h0.kept _ (hmap i hi), trivial⟩
    · exact (hm.regs .rsp _ rfl).trans (BitVec.add_zero _).symm
    · dsimp only at hi ⊢
      rw [Nat.zero_add]
      exact (h0.same _ (hR i hi)).trans (retBytes hmap i hi)
  refine Run.mono (fun _ h => h) (fun st ⟨⟨⟨hs', hf⟩, hpc⟩, hse⟩ => ?_) _ _
    (segF' 0 hG hp hj hc hs h0 nofun hC (fun p ⟨_, h, _⟩ => by cases h))
  refine ⟨?_, fun p => hse p fun ⟨_, h, _⟩ => by cases h⟩
  refine ⟨hpc.trans (Int64.ofBitVec_toBitVec _), ?_, fun r hr => ?_, hf.same, hf.kept⟩
  · exact (hs'.regs .rsp _ rfl).trans rfl
  · cases r <;> first
      | (cases hr; done)
      | exact hs'.regs .rbx _ rfl
      | exact hs'.regs .rbp _ rfl
      | exact hs'.regs .r12 _ rfl
      | exact hs'.regs .r13 _ rfl
      | exact hs'.regs .r14 _ rfl
      | exact hs'.regs .r15 _ rfl

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host]

theorem geoLoop {d s : BitVec 64} {w : Nat} {v : Nat → BitVec 64} (h1 : d.toNat + w ≤ 2 ^ 64)
    (h2 : s.toNat + w ≤ 2 ^ 64) (hap : d.toNat + w ≤ s.toNat ∨ s.toNat + w ≤ d.toNat)
    (hd : v 0 + v 3 = d) (hs : v 1 + v 3 = s) :
    (Geo.mk [(d, w), (s, w)] v []).Ok
      { sizes := [w, w], aliases := [(0, 3, 0, 0), (1, 3, 1, 0)] } where
  sizes := ⟨rfl, rfl, trivial⟩
  ro := rfl
  noWrap r b n h := by
    match r, h with
    | 0, h => cases h; exact h1
    | 1, h => cases h; exact h2
  apart r r' b b' n n' _ hne h h' := by
    match r, r', h, h' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 0, 1, h, h' => cases h; cases h'; exact hap
    | 1, 0, h, h' => cases h; cases h'; exact hap.symm
  labels := trivial
  bounds := trivial
  aliases := ⟨hd.trans (BitVec.add_zero _).symm, hs.trans (BitVec.add_zero _).symm, trivial⟩

omit [Host] in
theorem win0 {d : BitVec 64} {w lo hi : Nat} {R : List (BitVec 64 × Nat)} {p : BitVec 64}
    (h : Win ((d, w) :: R) [(0, lo, hi)] p) : d.toNat + lo ≤ p.toNat ∧ p.toNat < d.toNat + hi := by
  obtain ⟨a, ha, b, n, hb, h1, h2⟩ := h
  cases List.mem_singleton.mp ha
  cases hb
  exact ⟨h1, h2⟩

omit [Host] in
theorem ofNat_step (i w : Nat) : BitVec.ofNat 64 i + BitVec.ofNat 64 w = BitVec.ofNat 64 (i + w) :=
  (BitVec.ofNat_add i w).symm

/-- The loops' registers: destination, source, length, counter and the callee-saved ones. -/
def cpRegs (c : Sym) : Abs :=
  ⟨(.rcx, c) :: (.rax, .var 0) :: (.rsi, .var 1) :: (.rdx, .var 2) :: keep, []⟩

theorem cpNext {G : Geo} {m₀ m : MachineData} {i i' : Nat} {c : Sym} (hv : G.vars = mv m₀ i)
    (hc : c.eval (G.env m 0) = BitVec.ofNat 64 i') (h : Sat G (cpRegs c) m) :
    Sat ⟨[], mv m₀ i', []⟩ (cpRegs (.var 3)) m := by
  obtain ⟨R, v, ro⟩ := G
  cases hv
  exact satMk ⟨(h.regs .rcx _ rfl).trans hc, h.regs .rax _ rfl, h.regs .rsi _ rfl,
    h.regs .rdx _ rfl, h.regs .rsp _ rfl, h.regs .rbx _ rfl, h.regs .rbp _ rfl, h.regs .r12 _ rfl,
    h.regs .r13 _ rfl, h.regs .r14 _ rfl, h.regs .r15 _ rfl, trivial⟩ trivial trivial

theorem cpKeep {m₀ m : MachineData} {i : Nat} {c : Sym} (h : Sat ⟨[], mv m₀ i, []⟩ (cpRegs c) m) :
    Sat ⟨[], mv m₀ 0, []⟩ ⟨keep, []⟩ m :=
  satMk ⟨h.regs .rsp _ rfl, h.regs .rbx _ rfl, h.regs .rbp _ rfl, h.regs .r12 _ rfl,
    h.regs .r13 _ rfl, h.regs .r14 _ rfl, h.regs .r15 _ rfl, trivial⟩ trivial trivial

section Copy
variable {k : Nat} {m₀ : MachineData}

/-- One pass of a copy loop of `w` bytes at offset `i`. -/
theorem cpPass (hp : Placed Common.Memcpy.code k) (hpre : MemcpyPre m₀) {m : MachineData}
    {i w a b : Nat} {c : Sym} {x : Exit}
    (hle : i + w ≤ (reg m₀ .rdx).toNat) (hw : 0 < w)
    (hj : (Nat.ble a b && Nat.ble b Common.Memcpy.code.length) = true)
    (hck : check { sizes := [w, w], aliases := [(0, 3, 0, 0), (1, 3, 1, 0)] } [(0, 0, w)]
      (cpRegs (.var 3)) ((Common.Memcpy.code.drop a).take (b - a)) (cpRegs c) = some (x, 5))
    (hx : ∀ l, x ≠ .call l)
    (hcv : ∀ e : Env, e.vars = mv m₀ i → c.eval e = BitVec.ofNat 64 (i + w))
    (hm : Sat ⟨[], mv m₀ i, []⟩ (cpRegs (.var 3)) m)
    (h0 : Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m) :
    Run (In (At Common.Memcpy.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
      (fun st => (Sat ⟨[], mv m₀ (i + w), []⟩ (cpRegs (.var 3)) st.data ∧
        Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) st.data) ∧
        ∃ e : Env, e.vars = mv m₀ i ∧ PcOk e x (Host.addrOf (k + b)) st) 5
      ⟨m, Host.addrOf (k + a)⟩ := by
  obtain ⟨-, hmd, hms, hnd, hns, hap, -⟩ := hpre
  unfold NoWrap at hnd hns
  unfold Apart at hap
  have hi : (reg m₀ .rdi + BitVec.ofNat 64 i).toNat = (reg m₀ .rdi).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  have hs : (reg m₀ .rsi + BitVec.ofNat 64 i).toNat = (reg m₀ .rsi).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  have hG := geoLoop (d := reg m₀ .rdi + BitVec.ofNat 64 i) (s := reg m₀ .rsi + BitVec.ofNat 64 i)
    (w := w) (v := mv m₀ i) (by omega) (by omega) (by omega) rfl rfl
  have hm' : Sat (Geo.mk [(reg m₀ .rdi + BitVec.ofNat 64 i, w), (reg m₀ .rsi + BitVec.ofNat 64 i, w)]
      (mv m₀ i) []) (cpRegs (.var 3)) m :=
    hm.regeo rfl rfl ⟨fun j hj => by
        dsimp only at hj ⊢
        rw [addr_add]; exact h0.kept _ (hmd _ (by omega)),
      fun j hj => by
        dsimp only at hj ⊢
        rw [addr_add]; exact h0.kept _ (hms _ (by omega)), trivial⟩
  refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
    (segF 0 hG hp hj hck hm' h0 (fun l hl => absurd hl (hx l)) (fun _ h => h) (fun p hp => ?_))
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨⟨cpNext rfl (hcv _ rfl) h1, h2⟩, _, rfl, h3⟩
  · have := win0 hp
    rw [inRange_iff (by omega)]
    omega

theorem addLit1 {m₀ : MachineData} {i : Nat} (e : Env) (he : e.vars = mv m₀ i) :
    (Sym.bin .add .W64 (.var 3) (.lit 1)).eval e = BitVec.ofNat 64 (i + 1) := by
  show ext .W64 (low .W64 (e.vars 3) + low .W64 (BitVec.ofNat 64 1)) = _
  rw [he, ext_W64, low_W64, low_W64]
  exact ofNat_step i 1

theorem addLit8 {m₀ : MachineData} {i : Nat} (e : Env) (he : e.vars = mv m₀ i) :
    (Sym.bin .add .W64 (.lit 8) (.var 3)).eval e = BitVec.ofNat 64 (i + 8) := by
  show ext .W64 (low .W64 (BitVec.ofNat 64 8) + low .W64 (e.vars 3)) = _
  rw [he, ext_W64, low_W64, low_W64, BitVec.add_comm]
  exact ofNat_step i 8

/-- The copy loops' bodies. -/
theorem passBytes : check { sizes := [1, 1], aliases := [(0, 3, 0, 0), (1, 3, 1, 0)] } [(0, 0, 1)]
    (cpRegs (.var 3)) ((Common.Memcpy.code.drop 12).take (18 - 12))
    (cpRegs (.bin .add .W64 (.var 3) (.lit 1))) =
    some (.cond (.not (.cmp .eq .W64 (.var 2) (.bin .add .W64 (.var 3) (.lit 1)))) ".LMemcpy_3", 5) := by
  decide +kernel

theorem passWords : check { sizes := [8, 8], aliases := [(0, 3, 0, 0), (1, 3, 1, 0)] } [(0, 0, 8)]
    (cpRegs (.var 3)) ((Common.Memcpy.code.drop 24).take (30 - 24))
    (cpRegs (.bin .add .W64 (.lit 8) (.var 3))) =
    some (.cond (.cmp .ult .W64 (.bin .add .W64 (.lit 8) (.var 3)) (.var 2)) ".LMemcpy_6", 5) := by
  decide +kernel

theorem ofNat_eq_iff {x : BitVec 64} {j : Nat} (hj : j ≤ x.toNat) :
    x = BitVec.ofNat 64 j ↔ x.toNat = j := by
  have := x.isLt
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- After the byte at `i`: on to the next, or out. -/
theorem moreBytes {e : Env} {i : Nat} (he : e.vars = mv m₀ i) (hi : i + 1 ≤ (reg m₀ .rdx).toNat) :
    (SBool.not (.cmp .eq .W64 (.var 2) (.bin .add .W64 (.var 3) (.lit 1)))).eval e =
      !decide ((reg m₀ .rdx).toNat = i + 1) := by
  show (!(low .W64 (e.vars 2) == low .W64 ((Sym.bin .add .W64 (.var 3) (.lit 1)).eval e))) = _
  rw [addLit1 e he, low_W64, low_W64, he]
  show (!(decide (reg m₀ .rdx = BitVec.ofNat 64 (i + 1)))) = _
  rw [decide_eq_decide.mpr (ofNat_eq_iff hi)]

theorem moreWords {e : Env} {i : Nat} (he : e.vars = mv m₀ i) (hi : i + 8 ≤ (reg m₀ .rdx).toNat) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.lit 8) (.var 3)) (.var 2)).eval e =
      decide (i + 8 < (reg m₀ .rdx).toNat) := by
  show (low .W64 ((Sym.bin .add .W64 (.lit 8) (.var 3)).eval e)).ult (low .W64 (e.vars 2)) = _
  rw [addLit8 e he, low_W64, low_W64, he]
  show decide ((BitVec.ofNat 64 (i + 8)).toNat < (reg m₀ .rdx).toNat) = _
  have := (reg m₀ .rdx).isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The state after a copy loop. -/
abbrev Copied (k j : Nat) (m₀ : MachineData) (st : MachineState) : Prop :=
  (Sat ⟨[], mv m₀ 0, []⟩ ⟨keep, []⟩ st.data ∧
    Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) st.data) ∧ st.pc = Host.addrOf (k + j)

theorem cpBytes (hp : Placed Common.Memcpy.code k) (hpre : MemcpyPre m₀) :
    ∀ (r i : Nat) (m : MachineData), i + (r + 1) = (reg m₀ .rdx).toNat →
      Sat ⟨[], mv m₀ i, []⟩ (cpRegs (.var 3)) m →
      Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m →
      Run (In (At Common.Memcpy.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
        (Copied k 18 m₀) (5 * (r + 1)) ⟨m, Host.addrOf (k + 12)⟩ := by
  intro r
  induction r with
  | zero =>
    intro i m hi hm h0
    refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
      (cpPass hp hpre (w := 1) (by omega) (by decide) (by decide +kernel) passBytes nofun
        addLit1 hm h0)
    obtain ⟨⟨h1, h2⟩, e, he, h3⟩ := h
    refine ⟨⟨cpKeep h1, h2⟩, h3.trans ?_⟩
    rw [moreBytes he (by omega), decide_eq_true (by omega)]
    rfl
  | succ r ih =>
    intro i m hi hm h0
    refine Run.cast (by omega : 5 + 5 * (r + 1) = 5 * (r + 1 + 1)) (Run.bind (fun st h => ?_) _ _
      (cpPass hp hpre (w := 1) (by omega) (by decide) (by decide +kernel) passBytes nofun
        addLit1 hm h0))
    obtain ⟨⟨h1, h2⟩, e, he, h3⟩ := h
    obtain ⟨m', pc⟩ := st
    have h3 : pc = Host.addrOf (k + 12) := by
      refine h3.trans ?_
      rw [moreBytes he (by omega), decide_eq_false (by omega)]
      exact hp.label (j := 12) rfl
    subst h3
    exact ih (i + 1) m' (by omega) h1 h2

theorem cpWords (hp : Placed Common.Memcpy.code k) (hpre : MemcpyPre m₀) :
    ∀ (r i : Nat) (m : MachineData), i + 8 * (r + 1) = (reg m₀ .rdx).toNat →
      Sat ⟨[], mv m₀ i, []⟩ (cpRegs (.var 3)) m →
      Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m →
      Run (In (At Common.Memcpy.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
        (Copied k 30 m₀) (5 * (r + 1)) ⟨m, Host.addrOf (k + 24)⟩ := by
  intro r
  induction r with
  | zero =>
    intro i m hi hm h0
    refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
      (cpPass hp hpre (w := 8) (by omega) (by decide) (by decide +kernel) passWords nofun
        addLit8 hm h0)
    obtain ⟨⟨h1, h2⟩, e, he, h3⟩ := h
    refine ⟨⟨cpKeep h1, h2⟩, h3.trans ?_⟩
    rw [moreWords he (by omega), decide_eq_false (by omega)]
    rfl
  | succ r ih =>
    intro i m hi hm h0
    refine Run.cast (by omega : 5 + 5 * (r + 1) = 5 * (r + 1 + 1)) (Run.bind (fun st h => ?_) _ _
      (cpPass hp hpre (w := 8) (by omega) (by decide) (by decide +kernel) passWords nofun
        addLit8 hm h0))
    obtain ⟨⟨h1, h2⟩, e, he, h3⟩ := h
    obtain ⟨m', pc⟩ := st
    have h3 : pc = Host.addrOf (k + 24) := by
      refine h3.trans ?_
      rw [moreWords he (by omega), decide_eq_true (by omega)]
      exact hp.label (j := 24) rfl
    subst h3
    exact ih (i + 8) m' (by omega) h1 h2

end Copy
end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host] {k : Nat} {m₀ : MachineData}

theorem okNil {v : Nat → BitVec 64} : (Geo.mk [] v []).Ok { sizes := [] } := geoNil v

theorem winNil {G : Geo} {R : BitVec 64 → Prop} (p : BitVec 64) (h : Win G.regions [] p) : R p := by
  obtain ⟨_, h, _⟩ := h
  cases h

theorem lenZero {e : Env} (he : e.vars = mv m₀ 0) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var 2) (.var 2)) (.lit 0)).eval e = true ↔
      (reg m₀ .rdx).toNat = 0 := by
  rw [zeroTest]
  show (e.vars 2).toNat = 0 ↔ _
  rw [he]
  exact Iff.rfl

/-- After the `test` of the length and before a loop. -/
def cpRegs0 : Abs := ⟨(.rax, .var 0) :: (.rsi, .var 1) :: (.rdx, .var 2) :: keep, []⟩

theorem cpFinish (hp : Placed Common.Memcpy.code k) (hpre : MemcpyPre m₀) {st : MachineState}
    (h : Copied k 30 m₀ st) :
    Run (In (At Common.Memcpy.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
      (Done (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m₀) 1 st := by
  obtain ⟨hstk, -, -, hnd, -, -, hsp⟩ := hpre
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  subst h3
  refine Run.mono (fun _ h => h) (fun _ h => h.1) _ _
    (retRun hp (j := 32) (fun _ h => h) (by decide +kernel) (by decide +kernel) hstk
      (fun i hi => ?_) h1 h2)
  have := hstk.2.1
  unfold NoWrap at hnd
  unfold Apart at hsp
  rw [inRange_iff hnd, toNat_add_ofNat _ _ (by omega)]
  omega

theorem cpHead : check { sizes := [] } [] ⟨(.rdi, .var 0) :: (.rsi, .var 1) :: (.rdx, .var 2) :: keep, []⟩
    ((Common.Memcpy.code.drop 0).take (8 - 0)) cpRegs0 =
    some (.cond (.cmp .eq .W8 (.bin .and .W8 (.bin .or .W32 (.un .trunc .W32 (.var 2))
      (.bin .or .W32 (.un .trunc .W32 (.var 1)) (.var 0))) (.lit 7)) (.lit 0)) ".LMemcpy_4", 7) := by
  decide +kernel

theorem alignEval {e : Env} (he : e.vars = mv m₀ 0) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .or .W32 (.un .trunc .W32 (.var 2))
      (.bin .or .W32 (.un .trunc .W32 (.var 1)) (.var 0))) (.lit 7)) (.lit 0)).eval e = true ↔
      (8 ∣ (reg m₀ .rdi).toNat ∧ 8 ∣ (reg m₀ .rsi).toNat ∧ 8 ∣ (reg m₀ .rdx).toNat) := by
  rw [alignTest]
  show 8 ∣ (ext .W32 (low .W32 (ext .W32 (low .W32 (e.vars 2))) |||
    low .W32 (ext .W32 (low .W32 (ext .W32 (low .W32 (e.vars 1))) ||| low .W32 (e.vars 0))))).toNat ↔ _
  rw [dvdOr, dvdOr, dvdTrunc, dvdTrunc, he]
  show 8 ∣ (reg m₀ .rdx).toNat ∧ 8 ∣ (reg m₀ .rsi).toNat ∧ 8 ∣ (reg m₀ .rdi).toNat ↔ _
  omega

theorem cpTestB : check { sizes := [] } [] cpRegs0 ((Common.Memcpy.code.drop 8).take (10 - 8)) cpRegs0 =
    some (.cond (.cmp .eq .W64 (.bin .and .W64 (.var 2) (.var 2)) (.lit 0)) ".LMemcpy_7", 2) := by
  decide +kernel
theorem cpTestW : check { sizes := [] } [] cpRegs0 ((Common.Memcpy.code.drop 19).take (22 - 19)) cpRegs0 =
    some (.cond (.cmp .eq .W64 (.bin .and .W64 (.var 2) (.var 2)) (.lit 0)) ".LMemcpy_7", 2) := by
  decide +kernel
theorem cpZeroB : check { sizes := [] } [] cpRegs0 ((Common.Memcpy.code.drop 10).take (12 - 10))
    (cpRegs (.lit 0)) = some (.fall, 2) := by decide +kernel
theorem cpZeroW : check { sizes := [] } [] cpRegs0 ((Common.Memcpy.code.drop 22).take (24 - 22))
    (cpRegs (.lit 0)) = some (.fall, 2) := by decide +kernel
theorem cpJump : check { sizes := [] } [] ⟨keep, []⟩ ((Common.Memcpy.code.drop 18).take (19 - 18))
    ⟨keep, []⟩ = some (.jump ".LMemcpy_7", 1) := by decide +kernel

theorem cp0Keep {m : MachineData} {i : Nat} (h : Sat ⟨[], mv m₀ i, []⟩ cpRegs0 m) :
    Sat ⟨[], mv m₀ 0, []⟩ ⟨keep, []⟩ m :=
  satMk ⟨h.regs .rsp _ rfl, h.regs .rbx _ rfl, h.regs .rbp _ rfl, h.regs .r12 _ rfl,
    h.regs .r13 _ rfl, h.regs .r14 _ rfl, h.regs .r15 _ rfl, trivial⟩ trivial trivial

/-- The steps of `memcpy`. -/
def cpCost (d s n : Nat) : Nat :=
  if n = 0 then 10 else if 8 ∣ d ∧ 8 ∣ s ∧ 8 ∣ n then 12 + 5 * (n / 8) else 13 + 5 * n

theorem cpExact (hp : Placed Common.Memcpy.code k) :
    Exact (Host.addrOf k) (At Common.Memcpy.code k) MemcpyPre
      (fun m => InRange (reg m .rdi) (reg m .rdx).toNat)
      (fun m => cpCost (reg m .rdi).toNat (reg m .rsi).toNat (reg m .rdx).toNat) := by
  intro m₀ hpre
  have hnil := @winNil
  -- the length test, common to both paths
  have tail : ∀ (a b j t : Nat) (l : Label), l = ".LMemcpy_7" →
      (Nat.ble a b && Nat.ble b Common.Memcpy.code.length) = true →
      check { sizes := [] } [] cpRegs0 ((Common.Memcpy.code.drop a).take (b - a)) cpRegs0 =
        some (.cond (.cmp .eq .W64 (.bin .and .W64 (.var 2) (.var 2)) (.lit 0)) l, 2) →
      ((reg m₀ .rdx).toNat ≠ 0 → ∀ st : MachineState, Sat ⟨[], mv m₀ 0, []⟩ cpRegs0 st.data →
        Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) st.data → st.pc = Host.addrOf (k + b) →
        Run (In (At Common.Memcpy.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
          (Done (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m₀) t st) →
      ∀ m : MachineData, Sat ⟨[], mv m₀ 0, []⟩ cpRegs0 m →
        Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m →
        Run (In (At Common.Memcpy.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
          (Done (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m₀)
          (2 + if (reg m₀ .rdx).toNat = 0 then 1 else t) ⟨m, Host.addrOf (k + a)⟩ := by
    intro a b j t l hl hj hc next m hm h0
    refine Run.bind (fun st h => ?_) _ _
      (segF 0 okNil hp hj hc hm h0 nofun (fun _ h => h) (hnil (R := _)))
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [PcOk] at h3
    by_cases hz : (reg m₀ .rdx).toNat = 0
    · rw [ite_pos ((lenZero rfl).mpr hz), hl] at h3
      rw [ite_pos hz]
      exact cpFinish hp hpre ⟨⟨cp0Keep h1, h2⟩, h3.trans (hp.label (j := 30) rfl)⟩
    · rw [ite_neg fun h => hz ((lenZero rfl).mp h)] at h3
      rw [ite_neg hz]
      exact next hz st h1 h2 h3
  -- the byte path
  have bytes := tail 8 10 0 (2 + (5 * (reg m₀ .rdx).toNat + (1 + 1))) _ rfl (by decide +kernel) cpTestB
    (fun hz st h1 h2 h3 => by
      obtain ⟨m, pc⟩ := st
      subst h3
      refine Run.bind (fun st h => ?_) _ _
        (segF 0 okNil hp (by decide +kernel) cpZeroB h1 h2 nofun (fun _ h => h) (hnil (R := _)))
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      cases h3
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hz
      refine Run.bind (fun st h => ?_) _ _ (Run.cast (by rw [hr])
        (cpBytes hp hpre r 0 m (by omega) (cpNext rfl rfl h1) h2))
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      subst h3
      refine Run.bind (fun st h => ?_) _ _
        (segF 0 okNil hp (by decide +kernel) cpJump h1 h2 nofun (fun _ h => h) (hnil (R := _)))
      obtain ⟨h12, h3⟩ := h
      exact cpFinish hp hpre ⟨h12, h3.trans (hp.label (j := 30) rfl)⟩)
  -- the word path
  have words : 8 ∣ (reg m₀ .rdx).toNat → _ := fun h8 =>
    tail 19 22 0 (2 + (5 * ((reg m₀ .rdx).toNat / 8) + 1)) _ rfl (by decide +kernel) cpTestW
    (fun hz st h1 h2 h3 => by
      obtain ⟨m, pc⟩ := st
      subst h3
      refine Run.bind (fun st h => ?_) _ _
        (segF 0 okNil hp (by decide +kernel) cpZeroW h1 h2 nofun (fun _ h => h) (hnil (R := _)))
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      cases h3
      obtain ⟨q, hq⟩ := h8
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (n := q) (by omega)
      refine Run.bind (fun st h => cpFinish hp hpre h) _ _ (Run.cast (by rw [hq, hr]; omega)
        (cpWords hp hpre r 0 m (by omega) (cpNext rfl rfl h1) h2)))
  -- the entry
  have head := segF 0 (R := InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) okNil hp (i := 0) (j := 8)
    (by decide +kernel) cpHead (satEntry m₀) (Fr.refl m₀ _) nofun (fun _ h => h) (hnil (R := _))
  by_cases ha : 8 ∣ (reg m₀ .rdi).toNat ∧ 8 ∣ (reg m₀ .rsi).toNat ∧ 8 ∣ (reg m₀ .rdx).toNat
  · refine head.seq (2 + if (reg m₀ .rdx).toNat = 0 then 1 else
      2 + (5 * ((reg m₀ .rdx).toNat / 8) + 1)) (fun st h => ?_) ?_
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      simp only [PcOk] at h3
      rw [ite_pos ((alignEval rfl).mpr ha)] at h3
      have h3 := h3.trans (hp.label (j := 19) rfl)
      subst h3
      exact words ha.2.2 m h1 h2
    · unfold cpCost
      dsimp only
      rw [ite_pos ha]
      by_cases hz : (reg m₀ .rdx).toNat = 0
      · rw [ite_pos hz, ite_pos hz]
      · rw [ite_neg hz, ite_neg hz]; omega
  · refine head.seq (2 + if (reg m₀ .rdx).toNat = 0 then 1 else
      2 + (5 * (reg m₀ .rdx).toNat + (1 + 1))) (fun st h => ?_) ?_
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      simp only [PcOk] at h3
      rw [ite_neg fun h => ha ((alignEval rfl).mp h)] at h3
      subst h3
      exact bytes m h1 h2
    · unfold cpCost
      dsimp only
      rw [ite_neg ha]
      by_cases hz : (reg m₀ .rdx).toNat = 0
      · rw [ite_pos hz, ite_pos hz]
      · rw [ite_neg hz, ite_neg hz]; omega

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host] {k : Nat} {m₀ : MachineData}

/-! ## `memset` -/

theorem geoFill {d : BitVec 64} {w : Nat} {v : Nat → BitVec 64} (h1 : d.toNat + w ≤ 2 ^ 64)
    (hd : v 0 + v 3 = d) :
    (Geo.mk [(d, w)] v []).Ok { sizes := [w], aliases := [(0, 3, 0, 0)] } where
  sizes := ⟨rfl, trivial⟩
  ro := rfl
  noWrap r b n h := by
    match r, h with
    | 0, h => cases h; exact h1
  apart r r' b b' n n' _ hne h h' := by
    match r, r', h, h' with
    | 0, 0, _, _ => exact absurd rfl hne
  labels := trivial
  bounds := trivial
  aliases := ⟨hd.trans (BitVec.add_zero _).symm, trivial⟩

def stRegs0 : Abs := ⟨(.rax, .var 0) :: (.rdx, .var 2) :: keep, []⟩
/-- The counter `q` and the value to store, `v`, in `x`. -/
def stRegs (q x : Reg64) (c v : Sym) : Abs := ⟨(q, c) :: (x, v) :: stRegs0.regs, []⟩
/-- Before a loop: the value is still in RSI. -/
def stIn : Abs := ⟨(.rsi, .var 1) :: stRegs0.regs, []⟩
/-- The value of the byte loop and of the word loop, eight copies of RSI's low byte. -/
def bytS : Sym := .un .trunc .W8 (.var 1)
def wrdS : Sym := .bin .mul .W64 (.lit 72340172838076673) (.un (.zext .W8) .W32 (.var 1))

/-- The first `n` bytes are zero if RSI was. -/
def Fill (m₀ : MachineData) (n : Nat) (m : MachineData) : Prop :=
  reg m₀ .rsi = 0 → ∀ j < n, m.dmem.get? (reg m₀ .rdi + BitVec.ofNat 64 j) = some 0

omit [Host] in
theorem byteOf_zero (t : Nat) : byteOf 0 t = 0 := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat]
  show 0 / _ % 256 = 0
  rw [Nat.zero_div]

theorem bytS_zero {e : Env} {i : Nat} (he : e.vars = mv m₀ i) (h : reg m₀ .rsi = 0) :
    bytS.eval e = 0 := by
  show ext .W8 (low .W8 (e.vars 1)) = 0
  rw [he, show mv m₀ i 1 = 0 from h]
  rfl

theorem wrdS_zero {e : Env} {i : Nat} (he : e.vars = mv m₀ i) (h : reg m₀ .rsi = 0) :
    wrdS.eval e = 0 := by
  show ext .W64 (low .W64 72340172838076673#64 * low .W64 (ext .W32 ((low .W8 (e.vars 1)).zeroExtend 32))) = 0
  rw [he, show mv m₀ i 1 = 0 from h]
  rfl

theorem st0Keep {G : Geo} {m : MachineData} {i i' : Nat} (hv : G.vars = mv m₀ i)
    (h : Sat G stRegs0 m) : Sat ⟨[], mv m₀ i', []⟩ stRegs0 m := by
  obtain ⟨R, v, ro⟩ := G
  cases hv
  exact satMk ⟨h.regs .rax _ rfl, h.regs .rdx _ rfl, h.regs .rsp _ rfl, h.regs .rbx _ rfl,
    h.regs .rbp _ rfl, h.regs .r12 _ rfl, h.regs .r13 _ rfl, h.regs .r14 _ rfl,
    h.regs .r15 _ rfl, trivial⟩ trivial trivial

theorem stKeep {m : MachineData} {i : Nat} (h : Sat ⟨[], mv m₀ i, []⟩ stRegs0 m) :
    Sat ⟨[], mv m₀ 0, []⟩ ⟨keep, []⟩ m :=
  satMk ⟨h.regs .rsp _ rfl, h.regs .rbx _ rfl, h.regs .rbp _ rfl, h.regs .r12 _ rfl,
    h.regs .r13 _ rfl, h.regs .r14 _ rfl, h.regs .r15 _ rfl, trivial⟩ trivial trivial

/-- The two loops' counters and values. -/
def stPair (q x : Reg64) (v : Sym) : Prop :=
  (q = .rcx ∧ x = .rsi ∧ v = .var 1) ∨ (q = .rsi ∧ x = .rcx ∧ v = wrdS)

theorem stSplit {G : Geo} {q x : Reg64} {c v : Sym} {w : List Write} {m : MachineData}
    (hq : stPair q x v) (h : Sat G ⟨(stRegs q x c v).regs, w⟩ m) :
    m.regs.get64 q = c.eval (G.env m 0) ∧ m.regs.get64 x = v.eval (G.env m 0) ∧ Sat G stRegs0 m := by
  rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  exact ⟨h.regs _ _ rfl, h.regs _ _ rfl, ⟨fun r v hr => h.regs r v (by
      cases r <;> first | (cases hr; done) | exact hr), nofun, h.mapped⟩⟩

theorem stJoin {G : Geo} {q x : Reg64} {c v : Sym} {m : MachineData}
    (h1 : m.regs.get64 q = c.eval (G.env m 0)) (h2 : m.regs.get64 x = v.eval (G.env m 0))
    (h : Sat G stRegs0 m) : Sat G (stRegs q x c v) m where
  regs r u hr := by
    rw [stRegs, List.lookup_cons] at hr
    cases hrq : r == q with
    | true => rw [hrq] at hr; cases hr; rw [Reg64.eq_of_beq hrq]; exact h1
    | false =>
      rw [hrq] at hr
      dsimp only at hr
      rw [List.lookup_cons] at hr
      cases hrx : r == x with
      | true => rw [hrx] at hr; cases hr; rw [Reg64.eq_of_beq hrx]; exact h2
      | false => rw [hrx] at hr; exact h.regs r u hr
  slots _ hw := by cases hw
  mapped := h.mapped

/-- The value does not depend on the counter. -/
theorem stValue {q x : Reg64} {v : Sym} (hq : stPair q x v) {e e' : Env} {i i' : Nat}
    (he : e.vars = mv m₀ i) (he' : e'.vars = mv m₀ i') : v.eval e = v.eval e' := by
  have h1 : e.vars 1 = e'.vars 1 := by rw [he, he']; rfl
  rcases hq with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact h1
  · show ext .W64 (low .W64 72340172838076673#64 * low .W64 (ext .W32 ((low .W8 (e.vars 1)).zeroExtend 32))) = _
    rw [h1]
    rfl

theorem stPass (hp : Placed Common.Memset.code k) (hpre : MemsetPre m₀) {m : MachineData}
    {q y : Reg64} {v V : Sym} (hq : stPair q y v) {i w a b : Nat} {c : Sym} {x : Exit}
    (hV : ∀ e : Env, e.vars = mv m₀ i → reg m₀ .rsi = 0 → V.eval e = 0)
    (hle : i + w ≤ (reg m₀ .rdx).toNat) (hw : 0 < w)
    (hj : (Nat.ble a b && Nat.ble b Common.Memset.code.length) = true)
    (hck : check { sizes := [w], aliases := [(0, 3, 0, 0)] } [(0, 0, w)]
      (stRegs q y (.var 3) v) ((Common.Memset.code.drop a).take (b - a))
      ⟨(stRegs q y c v).regs, [⟨0, 0, w, V⟩]⟩ = some (x, 4))
    (hx : ∀ l, x ≠ .call l)
    (hcv : ∀ e : Env, e.vars = mv m₀ i → c.eval e = BitVec.ofNat 64 (i + w))
    (hm : Sat ⟨[], mv m₀ i, []⟩ (stRegs q y (.var 3) v) m)
    (h0 : Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m) (hf : Fill m₀ i m) :
    Run (In (At Common.Memset.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
      (fun st => (Sat ⟨[], mv m₀ (i + w), []⟩ (stRegs q y (.var 3) v) st.data ∧
        Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) st.data ∧ Fill m₀ (i + w) st.data) ∧
        ∃ e : Env, e.vars = mv m₀ i ∧ PcOk e x (Host.addrOf (k + b)) st) 4
      ⟨m, Host.addrOf (k + a)⟩ := by
  obtain ⟨-, hmd, hnd, -⟩ := hpre
  unfold NoWrap at hnd
  have hi : (reg m₀ .rdi + BitVec.ofNat 64 i).toNat = (reg m₀ .rdi).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  have hG := geoFill (d := reg m₀ .rdi + BitVec.ofNat 64 i) (w := w) (v := mv m₀ i) (by omega) rfl
  have hpl : (stRegs q y (.var 3) v).regs.all (fun p => plain p.2) = true := by
    rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  have hm' : Sat (Geo.mk [(reg m₀ .rdi + BitVec.ofNat 64 i, w)] (mv m₀ i) [])
      (stRegs q y (.var 3) v) m :=
    hm.regeo rfl hpl ⟨fun j hj => by
        dsimp only at hj ⊢
        rw [addr_add]; exact h0.kept _ (hmd _ (by omega)), trivial⟩
  refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
    (segF' 0 hG hp hj hck hm' h0 (fun l hl => absurd hl (hx l)) (fun _ h => h) (fun p hp => ?_))
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, hso⟩ := h
    obtain ⟨h4, h5, h6⟩ := stSplit hq h1
    refine ⟨⟨stJoin (h4.trans (hcv _ rfl)) (h5.trans (stValue hq rfl rfl)) (st0Keep rfl h6), h2,
      fun hz j hj => ?_⟩, _, rfl, h3⟩
    by_cases hji : j < i
    · rw [hso _ fun hw => ?_]
      · exact hf hz j hji
      · have h7 := win0 hw
        have h8 := toNat_add_ofNat (reg m₀ .rdi) j (by omega)
        omega
    · have := h1.slots _ (.head _) (j - i) (by dsimp only; omega)
      rw [hV _ rfl hz, byteOf_zero] at this
      rw [← this, show Geo.base _ 0 = reg m₀ .rdi + BitVec.ofNat 64 i from rfl, addr_add,
        show i + (0 + (j - i)) = j from by omega]
  · have := win0 hp
    rw [inRange_iff (by omega)]
    omega

theorem fillBytes : check { sizes := [1], aliases := [(0, 3, 0, 0)] } [(0, 0, 1)]
    (stRegs .rcx .rsi (.var 3) (.var 1)) ((Common.Memset.code.drop 10).take (15 - 10))
    ⟨(stRegs .rcx .rsi (.bin .add .W64 (.var 3) (.lit 1)) (.var 1)).regs, [⟨0, 0, 1, bytS⟩]⟩ =
    some (.cond (.not (.cmp .eq .W64 (.var 2) (.bin .add .W64 (.var 3) (.lit 1)))) ".LMemset_3", 4) := by
  decide +kernel

/-- The word loop's value as a variable. -/
theorem fillWords : check { sizes := [8], aliases := [(0, 3, 0, 0)] } [(0, 0, 8)]
    (stRegs .rsi .rcx (.var 3) wrdS) ((Common.Memset.code.drop 24).take (29 - 24))
    ⟨(stRegs .rsi .rcx (.bin .add .W64 (.lit 8) (.var 3)) wrdS).regs, [⟨0, 0, 8, wrdS⟩]⟩ =
    some (.cond (.cmp .ult .W64 (.bin .add .W64 (.lit 8) (.var 3)) (.var 2)) ".LMemset_6", 4) := by
  decide +kernel

theorem stBytes (hp : Placed Common.Memset.code k) (hpre : MemsetPre m₀) :
    ∀ (r i : Nat) (m : MachineData), i + (r + 1) = (reg m₀ .rdx).toNat →
      Sat ⟨[], mv m₀ i, []⟩ (stRegs .rcx .rsi (.var 3) (.var 1)) m →
      Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m → Fill m₀ i m →
      Run (In (At Common.Memset.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
        (fun st => Copied k 15 m₀ st ∧ Fill m₀ (reg m₀ .rdx).toNat st.data) (4 * (r + 1)) ⟨m, Host.addrOf (k + 10)⟩ := by
  intro r
  induction r with
  | zero =>
    intro i m hi hm h0 hf
    refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
      (stPass hp hpre (.inl ⟨rfl, rfl, rfl⟩) (fun _ => bytS_zero) (w := 1) (by omega) (by decide) (by decide +kernel) fillBytes nofun
        addLit1 hm h0 hf)
    obtain ⟨⟨h1, h2, hf⟩, e, he, h3⟩ := h
    refine ⟨⟨⟨stKeep (stSplit (.inl ⟨rfl, rfl, rfl⟩) h1).2.2, h2⟩, h3.trans ?_⟩, hi ▸ hf⟩
    rw [moreBytes he (by omega), decide_eq_true (by omega)]
    rfl
  | succ r ih =>
    intro i m hi hm h0 hf
    refine (stPass hp hpre (.inl ⟨rfl, rfl, rfl⟩) (fun _ => bytS_zero) (w := 1) (by omega) (by decide) (by decide +kernel) fillBytes
      nofun addLit1 hm h0 hf).seq (4 * (r + 1)) (fun st h => ?_) (by omega)
    obtain ⟨⟨h1, h2, hf⟩, e, he, h3⟩ := h
    obtain ⟨m', pc⟩ := st
    have h3 : pc = Host.addrOf (k + 10) := by
      refine h3.trans ?_
      rw [moreBytes he (by omega), decide_eq_false (by omega)]
      exact hp.label (j := 10) rfl
    subst h3
    exact ih (i + 1) m' (by omega) h1 h2 hf

theorem stWords (hp : Placed Common.Memset.code k) (hpre : MemsetPre m₀) :
    ∀ (r i : Nat) (m : MachineData), i + 8 * (r + 1) = (reg m₀ .rdx).toNat →
      Sat ⟨[], mv m₀ i, []⟩ (stRegs .rsi .rcx (.var 3) wrdS) m →
      Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m → Fill m₀ i m →
      Run (In (At Common.Memset.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
        (fun st => Copied k 29 m₀ st ∧ Fill m₀ (reg m₀ .rdx).toNat st.data) (4 * (r + 1)) ⟨m, Host.addrOf (k + 24)⟩ := by
  intro r
  induction r with
  | zero =>
    intro i m hi hm h0 hf
    refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
      (stPass hp hpre (.inr ⟨rfl, rfl, rfl⟩) (fun _ => wrdS_zero) (w := 8) (by omega) (by decide) (by decide +kernel) fillWords nofun
        addLit8 hm h0 hf)
    obtain ⟨⟨h1, h2, hf⟩, e, he, h3⟩ := h
    refine ⟨⟨⟨stKeep (stSplit (.inr ⟨rfl, rfl, rfl⟩) h1).2.2, h2⟩, h3.trans ?_⟩, hi ▸ hf⟩
    rw [moreWords he (by omega), decide_eq_false (by omega)]
    rfl
  | succ r ih =>
    intro i m hi hm h0 hf
    refine (stPass hp hpre (.inr ⟨rfl, rfl, rfl⟩) (fun _ => wrdS_zero) (w := 8) (by omega) (by decide) (by decide +kernel) fillWords
      nofun addLit8 hm h0 hf).seq (4 * (r + 1)) (fun st h => ?_) (by omega)
    obtain ⟨⟨h1, h2, hf⟩, e, he, h3⟩ := h
    obtain ⟨m', pc⟩ := st
    have h3 : pc = Host.addrOf (k + 24) := by
      refine h3.trans ?_
      rw [moreWords he (by omega), decide_eq_true (by omega)]
      exact hp.label (j := 24) rfl
    subst h3
    exact ih (i + 8) m' (by omega) h1 h2 hf

theorem stFinish (hp : Placed Common.Memset.code k) (hpre : MemsetPre m₀) {st : MachineState}
    (h : Copied k 29 m₀ st) (hf : Fill m₀ (reg m₀ .rdx).toNat st.data) :
    Run (In (At Common.Memset.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
      (fun st => Done (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m₀ st ∧
        Fill m₀ (reg m₀ .rdx).toNat st.data) 1 st := by
  obtain ⟨hstk, -, hnd, hsp⟩ := hpre
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  subst h3
  refine Run.mono (fun _ h => h) (fun st h => ⟨h.1, fun hz j hj => (h.2 _).trans (hf hz j hj)⟩) _ _
    (retRun hp (j := 31) (fun _ h => h) (by decide +kernel) (by decide +kernel) hstk
      (fun i hi => ?_) h1 h2)
  have := hstk.2.1
  unfold NoWrap at hnd
  unfold Apart at hsp
  rw [inRange_iff hnd, toNat_add_ofNat _ _ (by omega)]
  omega

theorem stHead : check { sizes := [] } [] ⟨(.rdi, .var 0) :: (.rsi, .var 1) :: (.rdx, .var 2) :: keep, []⟩
    ((Common.Memset.code.drop 0).take (6 - 0)) stIn =
    some (.cond (.cmp .eq .W8 (.bin .and .W8 (.bin .or .W32 (.un .trunc .W32 (.var 2)) (.var 0))
      (.lit 7)) (.lit 0)) ".LMemset_4", 5) := by
  decide +kernel

theorem alignEval2 {e : Env} (he : e.vars = mv m₀ 0) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .or .W32 (.un .trunc .W32 (.var 2)) (.var 0))
      (.lit 7)) (.lit 0)).eval e = true ↔
      (8 ∣ (reg m₀ .rdi).toNat ∧ 8 ∣ (reg m₀ .rdx).toNat) := by
  rw [alignTest]
  show 8 ∣ (ext .W32 (low .W32 (ext .W32 (low .W32 (e.vars 2))) ||| low .W32 (e.vars 0))).toNat ↔ _
  rw [dvdOr, dvdTrunc, he]
  show 8 ∣ (reg m₀ .rdx).toNat ∧ 8 ∣ (reg m₀ .rdi).toNat ↔ _
  omega

theorem stTestB : check { sizes := [] } [] stIn ((Common.Memset.code.drop 6).take (8 - 6)) stIn =
    some (.cond (.cmp .eq .W64 (.bin .and .W64 (.var 2) (.var 2)) (.lit 0)) ".LMemset_7", 2) := by
  decide +kernel
theorem stTestW : check { sizes := [] } [] stIn ((Common.Memset.code.drop 16).take (19 - 16)) stIn =
    some (.cond (.cmp .eq .W64 (.bin .and .W64 (.var 2) (.var 2)) (.lit 0)) ".LMemset_7", 2) := by
  decide +kernel
theorem stZeroB : check { sizes := [] } [] stIn ((Common.Memset.code.drop 8).take (10 - 8))
    (stRegs .rcx .rsi (.lit 0) (.var 1)) = some (.fall, 2) := by decide +kernel
theorem stZeroW : check { sizes := [] } [] stIn ((Common.Memset.code.drop 19).take (24 - 19))
    (stRegs .rsi .rcx (.lit 0) wrdS) = some (.fall, 5) := by decide +kernel
theorem stJump : check { sizes := [] } [] ⟨keep, []⟩ ((Common.Memset.code.drop 15).take (16 - 15))
    ⟨keep, []⟩ = some (.jump ".LMemset_7", 1) := by decide +kernel

/-- The steps of `memset`. -/
def stCost (d n : Nat) : Nat :=
  if n = 0 then 8 else if 8 ∣ d ∧ 8 ∣ n then 13 + 4 * (n / 8) else 11 + 4 * n

theorem Sat.tail {G : Geo} {p : Reg64 × Sym} {A : List (Reg64 × Sym)} {m : MachineData}
    (h : Sat G ⟨p :: A, []⟩ m) (hp : A.lookup p.1 = none := by rfl) : Sat G ⟨A, []⟩ m where
  regs r v hr := h.regs r v (by
    rw [List.lookup_cons]
    cases hrp : r == p.1 with
    | true => rw [Reg64.eq_of_beq hrp, hp] at hr; cases hr
    | false => exact hr)
  slots := h.slots
  mapped := h.mapped

theorem stExact (hp : Placed Common.Memset.code k) :
    ExactP (Host.addrOf k) (At Common.Memset.code k) MemsetPre
      (fun m => InRange (reg m .rdi) (reg m .rdx).toNat)
      (fun m => stCost (reg m .rdi).toNat (reg m .rdx).toNat)
      (fun m m' => Fill m (reg m .rdx).toNat m') := by
  intro m₀ hpre
  have hnil := @winNil
  have tail : ∀ (a b t : Nat) (l : Label), l = ".LMemset_7" →
      (Nat.ble a b && Nat.ble b Common.Memset.code.length) = true →
      check { sizes := [] } [] stIn ((Common.Memset.code.drop a).take (b - a)) stIn =
        some (.cond (.cmp .eq .W64 (.bin .and .W64 (.var 2) (.var 2)) (.lit 0)) l, 2) →
      ((reg m₀ .rdx).toNat ≠ 0 → ∀ st : MachineState, Sat ⟨[], mv m₀ 0, []⟩ stIn st.data →
        Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) st.data → st.pc = Host.addrOf (k + b) →
        Run (In (At Common.Memset.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
          (fun st => Done (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m₀ st ∧
            Fill m₀ (reg m₀ .rdx).toNat st.data) t st) →
      ∀ m : MachineData, Sat ⟨[], mv m₀ 0, []⟩ stIn m →
        Fr m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m →
        Run (In (At Common.Memset.code k) m₀ (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat))
          (fun st => Done (InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) m₀ st ∧
            Fill m₀ (reg m₀ .rdx).toNat st.data)
          (2 + if (reg m₀ .rdx).toNat = 0 then 1 else t) ⟨m, Host.addrOf (k + a)⟩ := by
    intro a b t l hl hj hc next m hm h0
    refine Run.bind (fun st h => ?_) _ _
      (segF 0 okNil hp hj hc hm h0 nofun (fun _ h => h) (hnil (R := _)))
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [PcOk] at h3
    by_cases hz : (reg m₀ .rdx).toNat = 0
    · rw [ite_pos ((lenZero rfl).mpr hz), hl] at h3
      rw [ite_pos hz]
      exact stFinish hp hpre ⟨⟨stKeep h1.tail, h2⟩, h3.trans (hp.label (j := 29) rfl)⟩
        (by rw [hz]; exact fun _ j hj => absurd hj (Nat.not_lt_zero j))
    · rw [ite_neg fun h => hz ((lenZero rfl).mp h)] at h3
      rw [ite_neg hz]
      exact next hz st h1 h2 h3
  have bytes := tail 6 8 (2 + (4 * (reg m₀ .rdx).toNat + (1 + 1))) _ rfl (by decide +kernel) stTestB
    (fun hz st h1 h2 h3 => by
      obtain ⟨m, pc⟩ := st
      subst h3
      refine Run.bind (fun st h => ?_) _ _
        (segF 0 okNil hp (by decide +kernel) stZeroB h1 h2 nofun (fun _ h => h) (hnil (R := _)))
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      cases h3
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hz
      obtain ⟨h4, h5, h6⟩ := stSplit (.inl ⟨rfl, rfl, rfl⟩) h1
      refine Run.bind (fun st h => ?_) _ _ (Run.cast (by rw [hr])
        (stBytes hp hpre r 0 m (by omega) (stJoin h4 h5 h6) h2
          (fun _ j hj => absurd hj (Nat.not_lt_zero j))))
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, hf⟩ := h
      obtain ⟨m, pc⟩ := st
      subst h3
      refine Run.bind (fun st h => ?_) _ _
        (segF' 0 okNil hp (by decide +kernel) stJump h1 h2 nofun (fun _ h => h) (hnil (R := _)))
      obtain ⟨⟨h12, h3⟩, hso⟩ := h
      exact stFinish hp hpre ⟨h12, h3.trans (hp.label (j := 29) rfl)⟩
        (fun hz j hj => (hso _ fun ⟨_, h, _⟩ => by cases h).trans (hf hz j hj)))
  have words : 8 ∣ (reg m₀ .rdx).toNat → _ := fun h8 =>
    tail 16 19 (5 + (4 * ((reg m₀ .rdx).toNat / 8) + 1)) _ rfl (by decide +kernel) stTestW
    (fun hz st h1 h2 h3 => by
      obtain ⟨m, pc⟩ := st
      subst h3
      refine Run.bind (fun st h => ?_) _ _
        (segF 0 okNil hp (by decide +kernel) stZeroW h1 h2 nofun (fun _ h => h) (hnil (R := _)))
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      cases h3
      obtain ⟨q, hq⟩ := h8
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (n := q) (by omega)
      obtain ⟨h4, h5, h6⟩ := stSplit (.inr ⟨rfl, rfl, rfl⟩) h1
      refine Run.bind (fun st h => stFinish hp hpre h.1 h.2) _ _ (Run.cast (by rw [hq, hr]; omega)
        (stWords hp hpre r 0 m (by omega) (stJoin h4 h5 h6) h2
          (fun _ j hj => absurd hj (Nat.not_lt_zero j)))))
  have head := segF 0 (R := InRange (reg m₀ .rdi) (reg m₀ .rdx).toNat) okNil hp (i := 0) (j := 6)
    (by decide +kernel) stHead (satEntry m₀) (Fr.refl m₀ _) nofun (fun _ h => h) (hnil (R := _))
  by_cases ha : 8 ∣ (reg m₀ .rdi).toNat ∧ 8 ∣ (reg m₀ .rdx).toNat
  · refine head.seq (2 + if (reg m₀ .rdx).toNat = 0 then 1 else
      5 + (4 * ((reg m₀ .rdx).toNat / 8) + 1)) (fun st h => ?_) ?_
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      simp only [PcOk] at h3
      rw [ite_pos ((alignEval2 rfl).mpr ha)] at h3
      have h3 := h3.trans (hp.label (j := 16) rfl)
      subst h3
      exact words ha.2 m h1 h2
    · unfold stCost
      dsimp only
      rw [ite_pos ha]
      by_cases hz : (reg m₀ .rdx).toNat = 0
      · rw [ite_pos hz, ite_pos hz]
      · rw [ite_neg hz, ite_neg hz]; omega
  · refine head.seq (2 + if (reg m₀ .rdx).toNat = 0 then 1 else
      2 + (4 * (reg m₀ .rdx).toNat + (1 + 1))) (fun st h => ?_) ?_
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      simp only [PcOk] at h3
      rw [ite_neg fun h => ha ((alignEval2 rfl).mp h)] at h3
      subst h3
      exact bytes m h1 h2
    · unfold stCost
      dsimp only
      rw [ite_neg ha]
      by_cases hz : (reg m₀ .rdx).toNat = 0
      · rw [ite_pos hz, ite_pos hz]
      · rw [ite_neg hz, ite_neg hz]; omega

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym

/-! ## `keccak_f` -/

/-- Registers a callee keeps, with the frame's words that hold the caller's. -/
def kfSaved : List Write :=
  [⟨0, 240, 8, .var 5⟩, ⟨0, 248, 8, .var 7⟩, ⟨0, 256, 8, .var 8⟩, ⟨0, 264, 8, .var 9⟩,
    ⟨0, 272, 8, .var 10⟩, ⟨0, 280, 8, .var 6⟩, ⟨0, 288, 8, .var 11⟩]

def kfIn : Abs := ⟨(.rdi, .ptr 1 0) :: (.rsp, .ptr 0 288) :: keep.tail, [⟨0, 288, 8, .var 11⟩]⟩
def kfAt (c : Nat) : Abs := ⟨[(.rsp, .ptr 0 128)], ⟨0, 176, 8, .lit c⟩ :: ⟨0, 216, 8, .ptr 1 0⟩ :: kfSaved⟩
def kfOut : Abs := ⟨(.rsp, .ptr 0 296) :: keep.tail, []⟩

def kfSh : Shape :=
  { sizes := [296, 200, 192], ro := [2], labels := [(NativeRustcX64.roundConstantsLabel, 2)] }

theorem kfA : check kfSh [(0, 0, 288)] kfIn ((Common.KeccakF.code.drop 0).take (75 - 0)) (kfAt 8) =
    some (.fall, 74) := by decide +kernel
theorem kfZ : check kfSh [(1, 0, 200)] (kfAt 200) ((Common.KeccakF.code.drop 566).take (617 - 566))
    kfOut = some (.ret (.var 11), 51) := by decide +kernel
theorem kfB : ∀ i, i < 12 → check kfSh [(0, 0, 288)] (kfAt (8 + 16 * i))
    ((Common.KeccakF.code.drop 75).take (566 - 75)) (kfAt (8 + 16 * (i + 1))) =
      some (.cond (.lit (decide (i < 11))) ".LKeccakF_1", 490)
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | _ + 12, h => absurd h (by omega)

end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym

/-! ## Regions apart from one another -/

/-- The regions of `l`, numbered from `i`, are pairwise apart unless both are read-only. -/
def Disj (ro : List Nat) (e : BitVec 64 × Nat) (i : Nat) : Nat → List (BitVec 64 × Nat) → Prop
  | _, [] => True
  | j, e' :: l =>
    (bif ro.contains i && ro.contains j then True else Apart e.1 e.2 e'.1 e'.2) ∧ Disj ro e i (j + 1) l

def Pw (ro : List Nat) : Nat → List (BitVec 64 × Nat) → Prop
  | _, [] => True
  | i, e :: l => Disj ro e i (i + 1) l ∧ Pw ro (i + 1) l

theorem Disj.get {ro : List Nat} {e : BitVec 64 × Nat} {i : Nat} :
    ∀ {l : List (BitVec 64 × Nat)} {j : Nat}, Disj ro e i j l → ∀ {t : Nat} {e' : BitVec 64 × Nat},
      l[t]? = some e' → (ro.contains i && ro.contains (j + t)) = false → Apart e.1 e.2 e'.1 e'.2
  | [], _, _, _, _, h, _ => by cases h
  | a :: l, j, hd, t, e', h, hr => by
    cases t with
    | zero =>
      cases h
      have := hd.1
      rw [Nat.add_zero] at hr
      rw [hr] at this
      exact this
    | succ t => exact Disj.get hd.2 h (by rw [← hr]; congr 2; omega)

theorem Pw.get {ro : List Nat} : ∀ {l : List (BitVec 64 × Nat)} {i : Nat}, Pw ro i l →
    ∀ {s t : Nat} {e e' : BitVec 64 × Nat}, l[s]? = some e → l[t]? = some e' → s < t →
      (ro.contains (i + s) && ro.contains (i + t)) = false → Apart e.1 e.2 e'.1 e'.2
  | [], _, _, _, _, _, _, h, _, _, _ => by cases h
  | a :: l, i, hp, s, t, e, e', h, h', hlt, hr => by
    cases t with
    | zero => omega
    | succ t =>
      cases s with
      | zero =>
        cases h
        exact Disj.get hp.1 h' (by rw [← hr]; congr 2; omega)
      | succ s =>
        exact Pw.get hp.2 h h' (by omega) (by
          rw [← hr]; congr 2 <;> omega)

theorem Pw.all {ro : List Nat} {l : List (BitVec 64 × Nat)} (hp : Pw ro 0 l) (r r' : Nat)
    (b b' : BitVec 64) (n n' : Nat) (hr : r ∉ ro) (hne : r ≠ r') (h : l[r]? = some (b, n))
    (h' : l[r']? = some (b', n')) : b.toNat + n ≤ b'.toNat ∨ b'.toNat + n' ≤ b.toNat := by
  have hc : ro.contains r = false := by
    rw [List.contains_eq_mem]; exact decide_eq_false hr
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp.get h h' hlt (by rw [Nat.zero_add, hc, Bool.false_and])
  · exact (hp.get h' h hlt (by rw [Nat.zero_add, Nat.zero_add, hc, Bool.and_false])).symm

theorem nwAll {l : List (BitVec 64 × Nat)}
    (h : AllOf (fun e : BitVec 64 × Nat => NoWrap e.1 e.2) l) (r : Nat) (b : BitVec 64) (n : Nat)
    (hr : l[r]? = some (b, n)) : b.toNat + n ≤ 2 ^ 64 :=
  mem_of_allOf h (List.mem_of_getElem? hr)

section
variable [Host] {k : Nat} {m₀ : MachineData}

/-! ### Entry and return with an `n`-byte stack -/

/-- The lowest address of the `n` bytes below RSP. -/
abbrev lowOf (m : MachineData) (n : Nat) : BitVec 64 := rspOf m - BitVec.ofNat 64 n

omit [Host] in
theorem low_toNat {m : MachineData} {n : Nat} (h : StackOk m n) :
    (lowOf m n).toNat + n = (rspOf m).toNat := by
  have h1 := h.1
  have := (rspOf m).isLt
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn]; exact h1), hn]
  omega

omit [Host] in
theorem low_add (m : MachineData) (n j : Nat) :
    lowOf m n + BitVec.ofNat 64 (n + j) = rspOf m + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

omit [Host] in
theorem low_noWrap {m : MachineData} {n : Nat} (h : StackOk m n) : NoWrap (lowOf m n) (n + 8) := by
  have h1 := low_toNat h
  have h2 := h.2.1
  unfold NoWrap
  omega

omit [Host] in
/-- The return address, as a word of the frame. -/
theorem lowRet {m : MachineData} {n : Nat} (h : StackOk m n) (i : Nat) (hi : i < 8) :
    m.dmem.get? (lowOf m n + BitVec.ofNat 64 (n + i)) = some (byteOf (retOf m).toBitVec i) := by
  rw [low_add]
  refine retBytes (fun j hj => ?_) i hi
  rw [← low_add m n j]
  exact h.2.2 _ (by omega)

/-- The state at the final `ret`. -/
theorem doneOf {i i' : Nat} {G : Geo} {o : Int} {e : Env} {next : Int64} {R : BitVec 64 → Prop}
    {st : MachineState} (hv : G.vars = mv m₀ i) (ho : G.base 0 + BitVec.ofInt 64 o = rspOf m₀ + 8#64)
    (he : e.vars = mv m₀ i') (h : Sat G ⟨(.rsp, .ptr 0 o) :: keep.tail, []⟩ st.data)
    (hf : Fr m₀ R st.data) (hpc : PcOk e (.ret (.var 11)) next st) : Done R m₀ st := by
  obtain ⟨B, v, ro⟩ := G
  cases hv
  refine ⟨hpc.trans ?_, ?_, fun r hr => ?_, hf.same, hf.kept⟩
  · show Int64.ofBitVec (e.vars 11) = _
    rw [he]
    exact Int64.ofBitVec_toBitVec _
  · exact (h.regs .rsp _ rfl).trans ho
  · cases r <;> first
      | (cases hr; done)
      | exact h.regs .rbx _ rfl
      | exact h.regs .rbp _ rfl
      | exact h.regs .r12 _ rfl
      | exact h.regs .r13 _ rfl
      | exact h.regs .r14 _ rfl
      | exact h.regs .r15 _ rfl

/-- The round constants' address. -/
abbrev rcAt : BitVec 64 := (Labels.label NativeRustcX64.roundConstantsLabel).toBitVec

/-- What `keccak_f` needs: its stack, the 200 bytes at RDI and the round constants mapped and
apart. -/
def KfPre (m : MachineData) : Prop :=
  StackOk m 288 ∧ Mapped m.dmem (reg m .rdi) 200 ∧ NoWrap (reg m .rdi) 200 ∧
    Apart (reg m .rdi) 200 (lowOf m 288) 296 ∧ Mapped m.dmem rcAt 192 ∧ NoWrap rcAt 192 ∧
    Apart rcAt 192 (lowOf m 288) 296 ∧ Apart (reg m .rdi) 200 rcAt 192

def KfR (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m .rdi) 200 p ∨ InRange (lowOf m 288) 288 p

def kfGeo (m : MachineData) : Geo :=
  ⟨[(lowOf m 288, 296), (reg m .rdi, 200), (rcAt, 192)], mv m 0, [2]⟩

theorem kfOk (h : KfPre m₀) : (kfGeo m₀).Ok kfSh := by
  obtain ⟨hs, -, hn, ha, -, hrn, hra, har⟩ := h
  exact
    { sizes := ⟨rfl, rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨low_noWrap hs, hn, hrn, trivial⟩
      apart := Pw.all ⟨⟨ha.symm, hra.symm, trivial⟩, ⟨har, trivial⟩, trivial, trivial⟩
      labels := ⟨rfl, trivial⟩
      bounds := trivial
      aliases := trivial }

theorem kfExact (hp : Placed Common.KeccakF.code k) :
    Exact (Host.addrOf k) (At Common.KeccakF.code k) KfPre KfR (fun _ => 6005) := by
  intro m₀ hpre
  have hG := kfOk hpre
  obtain ⟨hs, hm, hn, ha, hrm, hrn, hra, har⟩ := hpre
  have hnw := low_noWrap hs
  unfold NoWrap at hnw hn
  have w0 : ∀ p, Win (kfGeo m₀).regions [(0, 0, 288)] p → KfR m₀ p := fun p hp => .inr (by
    have := win0 hp
    rw [inRange_iff (by omega)]
    omega)
  have w1 : ∀ p, Win (kfGeo m₀).regions [(1, 0, 200)] p → KfR m₀ p := by
    rintro p ⟨a, h, b, n, hb, h1, h2⟩
    cases List.mem_singleton.mp h
    cases hb
    exact .inl (by rw [inRange_iff hn]; dsimp only at h1 h2; omega)
  have hs0 : Sat (kfGeo m₀) kfIn m₀ :=
    satMk ⟨(BitVec.add_zero _).symm, by
        have := low_add m₀ 288 0
        rw [BitVec.add_zero] at this
        exact this.symm, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨fun i hi => lowRet hs i hi, trivial⟩ ⟨hs.2.2, hm, hrm, trivial⟩
  have loop : ∀ r i (m : MachineData), i + (r + 1) = 12 → Sat (kfGeo m₀) (kfAt (8 + 16 * i)) m →
      Fr m₀ (KfR m₀) m → Run (In (At Common.KeccakF.code k) m₀ (KfR m₀))
        (fun st => (Sat (kfGeo m₀) (kfAt 200) st.data ∧ Fr m₀ (KfR m₀) st.data) ∧
          st.pc = Host.addrOf (k + 566)) (490 * (r + 1)) ⟨m, Host.addrOf (k + 75)⟩ := by
    intro r
    induction r with
    | zero =>
      intro i m hi h1 h2
      have hi : i = 11 := by omega
      subst hi
      exact Run.mono (fun _ h => h) (fun st h => h) _ _
        (segF 0 hG hp (by decide +kernel) (kfB 11 (by omega)) h1 h2 nofun (fun _ h => h) w0)
    | succ r ih =>
      intro i m hi h1 h2
      refine (segF 0 hG hp (by decide +kernel) (kfB i (by omega)) h1 h2 nofun (fun _ h => h) w0).seq
        (490 * (r + 1)) (fun st h => ?_) (by omega)
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      have h3 : pc = Host.addrOf (k + 75) := by
        refine h3.trans ?_
        rw [show (SBool.lit (decide (i < 11))).eval ((kfGeo m₀).env _ 0) = true from
          decide_eq_true (by omega)]
        exact hp.label (j := 75) rfl
      subst h3
      exact ih (i + 1) m (by omega) h1 h2
  refine (segF (i := 0) (j := 75) 0 hG hp (by decide +kernel) kfA hs0 (Fr.refl m₀ _) nofun
    (fun _ h => h) w0).seq (5880 + 51) (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  refine (loop 11 0 m rfl h1 h2).seq 51 (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
    (segF 0 hG hp (by decide +kernel) kfZ h1 h2 nofun (fun _ h => h) w1)
  exact doneOf (G := kfGeo m₀) (o := 296) rfl (low_add m₀ 288 8) rfl h.1.1 h.1.2 h.2

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym

/-! ## Callers -/

theorem mappedSub {d : DataMem} {a : BitVec 64} {N j n : Nat} (h : Mapped d a N) (hj : j + n ≤ N) :
    Mapped d (a + BitVec.ofNat 64 j) n := fun i hi => by
  rw [addr_add]; exact h _ (by omega)

/-- RSP `r + n` bytes into the frame at `B`: `n` bytes of stack are left. -/
theorem spAt {m : MachineData} {B : BitVec 64} {N n r : Nat} (hB : B.toNat + N ≤ 2 ^ 64)
    (hm : Mapped m.dmem B N) (hsp : rspOf m = B + BitVec.ofNat 64 (r + n)) (hle : r + n + 8 ≤ N) :
    lowOf m n = B + BitVec.ofNat 64 r ∧ StackOk m n := by
  have h1 : lowOf m n = B + BitVec.ofNat 64 r := by
    unfold lowOf
    rw [hsp, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  · show Mapped m.dmem (lowOf m n) (n + 8)
    rw [h1]
    exact mappedSub hm (by omega)

theorem winLow {B : BitVec 64} {N n : Nat} {l : List (BitVec 64 × Nat)} {W : List (Nat × Nat × Nat)}
    (hB : B.toNat + n ≤ 2 ^ 64) (hW : W.all (fun a => a.1 == 0 && Nat.ble a.2.2 n) = true)
    (p : BitVec 64) (h : Win ((B, N) :: l) W p) : InRange B n p := by
  obtain ⟨a, ha, b, n', hb, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hW a ha)
  rw [show a.1 = 0 from by simpa using h3] at hb
  cases hb
  have := Nat.ble_eq.mp h4
  rw [inRange_iff hB]
  omega

/-- A callee's range in a window of region 0. -/
theorem rangeWin {B a : BitVec 64} {N n lo hi : Nat} {l : List (BitVec 64 × Nat)} {p : BitVec 64}
    (ha : a.toNat + n ≤ 2 ^ 64) (h1 : B.toNat + lo ≤ a.toNat) (h2 : a.toNat + n ≤ B.toNat + hi)
    (h : InRange a n p) : Win ((B, N) :: l) [(0, lo, hi)] p := by
  rw [inRange_iff ha] at h
  exact ⟨_, List.mem_singleton.mpr rfl, B, N, rfl, by dsimp only; omega, by dsimp only; omega⟩

theorem addEval [Labels] (e : Env) (a b : Sym) :
    (Sym.bin .add .W64 a b).eval e = a.eval e + b.eval e := by
  show ext .W64 (low .W64 (a.eval e) + low .W64 (b.eval e)) = _
  rw [ext_W64, low_W64, low_W64]

theorem subEval [Labels] (e : Env) (a b : Sym) :
    (Sym.bin .sub .W64 a b).eval e = a.eval e - b.eval e := by
  show ext .W64 (low .W64 (a.eval e) - low .W64 (b.eval e)) = _
  rw [ext_W64, low_W64, low_W64]

theorem gotWord [Labels] {m : MachineData} {l : Label}
    (h : BytesAt m.dmem (gotAddr l) (Int.toBytes 8 (Labels.label l).toBitVec.toInt)) (i : Nat)
    (hi : i < 8) : m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (Labels.label l).toBitVec i) := by
  rw [Nat.zero_add]
  have hl : i < (Int.toBytes 8 (Labels.label l).toBitVec.toInt).length := by
    rw [Int.toBytes_length]; exact hi
  rw [h i hl, ← List.getElem?_eq_getElem hl, toBytes_byteOf, List.getElem?_map,
    List.getElem?_range hi]
  rfl

theorem gotMapped [Labels] {m : MachineData} {l : Label}
    (h : BytesAt m.dmem (gotAddr l) (Int.toBytes 8 (Labels.label l).toBitVec.toInt)) :
    Mapped m.dmem (gotAddr l) 8 := fun i hi => by
  have := gotWord h i hi
  rw [Nat.zero_add] at this
  rw [this]; rfl

section
variable [Host] {k : Nat} {m₀ : MachineData}

/-- The pc is at an instruction of one of the placed functions `l`. -/
def AtL (l : List (List Directive × Nat)) (pc : Int64) : Prop := ∃ f ∈ l, At f.1 f.2 pc

theorem Exact.entry {e e' : Int64} {C : Int64 → Prop} {P : MachineData → Prop}
    {R : MachineData → BitVec 64 → Prop} {N : MachineData → Nat} (h : e = e')
    (he : Exact e C P R N) : Exact e' C P R N := h ▸ he

/-! ## `keccak256::hash` -/

def RcOk (m : MachineData) (n : Nat) : Prop :=
  Mapped m.dmem rcAt 192 ∧ NoWrap rcAt 192 ∧ Apart rcAt 192 (lowOf m n) (n + 8)

/-- What `keccak256::hash` needs. -/
def HhPre (m : MachineData) : Prop :=
  (reg m .rdx).toNat < 136 ∧ StackOk m 656 ∧ RcOk m 656 ∧
    Mapped m.dmem (reg m .rsi) (reg m .rdx).toNat ∧ NoWrap (reg m .rsi) (reg m .rdx).toNat ∧
    Mapped m.dmem (reg m .rdi) 32 ∧ NoWrap (reg m .rdi) 32 ∧
    Apart (reg m .rsi) (reg m .rdx).toNat (lowOf m 656) 664 ∧
    Apart (reg m .rdi) 32 (lowOf m 656) 664 ∧ GotAt m 656 [] ["memcpy", "memset"]

def HhR (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m .rdi) 32 p ∨ InRange (lowOf m 656) 656 p

/-- The steps of `keccak256::hash`. -/
def hhCost (a d n : Nat) : Nat :=
  20 + (stCost (a + n) (136 - n) + (4 + (cpCost a d n + (38 + (6005 + 13)))))

def hhGeo (m : MachineData) : Geo :=
  ⟨[(lowOf m 656, 664), (gotAddr "memset", 8), (gotAddr "memcpy", 8)], mv m 0, [1, 2]⟩
def hhSh : Shape :=
  { sizes := [664, 8, 8], ro := [1, 2], gots := [("memset", 1), ("memcpy", 2)], bounds := [(2, 136)] }
def hhGeo' (m : MachineData) : Geo := ⟨[(lowOf m 656, 664), (reg m .rdi, 32)], mv m 0, []⟩
def hhSh' : Shape := { sizes := [664, 32] }

def hhGot : List Write := [⟨1, 0, 8, .label "memset"⟩, ⟨2, 0, 8, .label "memcpy"⟩]
def hhSaved : List Write :=
  [⟨0, 632, 8, .var 5⟩, ⟨0, 640, 8, .var 9⟩, ⟨0, 648, 8, .var 10⟩, ⟨0, 656, 8, .var 11⟩]
def hhIn : Abs :=
  ⟨(.rdi, .var 0) :: (.rsi, .var 1) :: (.rdx, .var 2) :: (.rsp, .ptr 0 656) :: keep.tail,
    ⟨0, 656, 8, .var 11⟩ :: hhGot⟩
def hhRegs (o : Int) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 o), (.rbx, .var 0), (.r14, .var 2), (.r15, .var 1), (.rbp, .var 6), (.r12, .var 7),
    (.r13, .var 8)]
def hhMid : Abs := ⟨hhRegs 296, hhSaved ++ hhGot⟩
def hhC1 : Abs := ⟨(.rdi, .bin .add .W64 (.ptr 0 296) (.var 2)) ::
  (.rdx, .bin .sub .W64 (.lit 136) (.var 2)) :: hhRegs 288, hhSaved ++ hhGot⟩
def hhC2 : Abs := ⟨(.rdi, .ptr 0 296) :: (.rsi, .var 1) :: (.rdx, .var 2) :: hhRegs 288,
  hhSaved ++ hhGot⟩
def hhC3 : Abs := ⟨(.rdi, .ptr 0 432) :: hhRegs 288, hhSaved⟩
def hhEnd : Abs :=
  ⟨[(.rsp, .ptr 0 296), (.rbx, .ptr 1 0), (.rbp, .var 6), (.r12, .var 7), (.r13, .var 8)], hhSaved⟩
def hhOut : Abs := ⟨(.rsp, .ptr 0 664) :: keep.tail, []⟩

theorem hhA : check hhSh [(0, 0, 656)] hhIn ((Common.Hash.code.drop 0).take (21 - 0)) hhC1 =
    some (.call "memset", 20) := by decide +kernel
theorem hhB : check hhSh [(0, 0, 656)] hhMid ((Common.Hash.code.drop 21).take (25 - 21)) hhC2 =
    some (.call "memcpy", 4) := by decide +kernel
theorem hhD : check hhSh [(0, 0, 656)] hhMid ((Common.Hash.code.drop 25).take (26 - 25)) hhMid =
    some (.fall, 1) := by decide +kernel
theorem hhE : check hhSh [(0, 0, 656)] hhMid ((Common.Hash.code.drop 26).take (63 - 26)) hhC3 =
    some (.call Common.KeccakF.entryLabel, 37) := by decide +kernel
theorem hhF : check hhSh' [(1, 0, 32)] hhEnd ((Common.Hash.code.drop 63).take (76 - 63)) hhOut =
    some (.ret (.var 11), 13) := by decide +kernel

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host] {k : Nat} {m₀ : MachineData}

theorem hhExact {kc ks kk : Nat} (hp : Placed Common.Hash.code k) (hc : Placed Common.Memcpy.code kc)
    (hs : Placed Common.Memset.code ks) (hk : Placed Common.KeccakF.code kk) :
    Exact (Host.addrOf k) (AtL [(Common.Hash.code, k), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)]) HhPre HhR
      (fun m => hhCost ((rspOf m).toNat - 360) (reg m .rsi).toNat (reg m .rdx).toNat) := by
  intro m₀ ⟨hn, hstk, ⟨hrm, hrn, hra⟩, hdm, hdn, hom, hon, hds, hos, hgot⟩
  have c0 : ∀ pc, At Common.Hash.code k pc → AtL [(Common.Hash.code, k), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc :=
    fun pc h => ⟨_, .head _, h⟩
  obtain ⟨gc1, gc2, gc3, -⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨gs1, gs2, gs3, -⟩ := hgot.1 "memset" (.tail _ (.head _))
  have ec := cpExact hc
  have es := (stExact hs).exact
  have ek := kfExact hk
  rw [show Host.addrOf kc = Labels.label "memcpy" from (hc.label (j := 0) rfl).symm] at ec
  rw [show Host.addrOf ks = Labels.label "memset" from (hs.label (j := 0) rfl).symm] at es
  rw [show Host.addrOf kk = Labels.label Common.KeccakF.entryLabel from
    (hk.label (j := 0) rfl).symm] at ek
  have hB := low_toNat hstk
  have hnw := low_noWrap hstk
  have hG : (hhGeo m₀).Ok hhSh :=
    { sizes := ⟨rfl, rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨hnw, gs2, gc2, trivial⟩
      apart := Pw.all ⟨⟨gs3.symm, gc3.symm, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩
      labels := trivial
      bounds := ⟨hn, trivial⟩
      aliases := trivial
      gots := ⟨rfl, rfl, trivial⟩ }
  have hG' : (hhGeo' m₀).Ok hhSh' :=
    { sizes := ⟨rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨hnw, hon, trivial⟩
      apart := Pw.all ⟨⟨hos.symm, trivial⟩, trivial, trivial⟩
      labels := trivial
      bounds := trivial
      aliases := trivial }
  unfold NoWrap at hnw hrn hdn hon
  unfold Apart at hra hds hos
  have at' : ∀ j, j ≤ 663 → (lowOf m₀ 656 + BitVec.ofNat 64 j).toNat = (lowOf m₀ 656).toNat + j :=
    fun j hj => toNat_add_ofNat _ _ (by omega)
  have w0 : ∀ p, Win (hhGeo m₀).regions [(0, 0, 656)] p → HhR m₀ p := fun p hp =>
    .inr (winLow (by omega) (by decide) p hp)
  have w0' : ∀ lo hi, hi ≤ 656 → ∀ p, Win (hhGeo m₀).regions [(0, lo, hi)] p → HhR m₀ p :=
    fun lo hi h p hp => .inr (winLow (by omega) (by simpa using h) p hp)
  have w1 : ∀ p, Win (hhGeo' m₀).regions [(1, 0, 32)] p → HhR m₀ p := by
    rintro p ⟨a, h, b, n, hb, h1, h2⟩
    cases List.mem_singleton.mp h
    cases hb
    exact .inl (by rw [inRange_iff hon]; dsimp only at h1 h2; omega)
  have hs0 : Sat (hhGeo m₀) hhIn m₀ :=
    satMk ⟨rfl, rfl, rfl, by
        have := low_add m₀ 656 0
        rw [BitVec.add_zero] at this
        exact this.symm, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨fun i hi => lowRet hstk i hi, fun i hi => gotWord gs1 i hi, fun i hi => gotWord gc1 i hi,
        trivial⟩ ⟨hstk.2.2, gotMapped gs1, gotMapped gc1, trivial⟩
  -- up to `memset`
  refine (segF (i := 0) (j := 21) (Host.addrOf (k + 21)).toBitVec hG hp (by decide +kernel) hhA hs0
    (Fr.refl m₀ _) (fun _ _ => rfl) c0 w0).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have ra : reg st.data .rdi = lowOf m₀ 656 + BitVec.ofNat 64 (296 + (reg m₀ .rdx).toNat) := by
    refine (h1.regs .rdi _ rfl).trans ?_
    rw [addEval, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have rb : (reg st.data .rdx).toNat = 136 - (reg m₀ .rdx).toNat := by
    rw [show reg st.data .rdx = _ from h1.regs .rdx _ rfl, subEval]
    show (136#64 - reg m₀ .rdx).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show _ ≤ 136; omega)]
    rfl
  have rs : rspOf st.data = lowOf m₀ 656 + BitVec.ofNat 64 (288 + 0) := h1.regs .rsp _ rfl
  obtain ⟨-, sk⟩ := spAt (n := 0) (r := 288) hnw (h1.mapped 0 _ _ rfl) rs (by omega)
  have ta := at' (296 + (reg m₀ .rdx).toNat) (by omega)
  have ts := at' (288 + 0) (by omega)
  refine (Run.cast (b := stCost ((rspOf m₀).toNat - 360 + (reg m₀ .rdx).toNat)
      (136 - (reg m₀ .rdx).toNat)) ?_
    (callF (A' := hhMid) (W := [(0, 296, 432)]) es hG ⟨h3, h4⟩ h1 h2 ?_ ?_ (w0' _ _ (by omega)) ?_
      (by decide +kernel))).seq _ (fun st h => ?_) rfl
  · rw [ra, rb, ta, show (lowOf m₀ 656).toNat + (296 + (reg m₀ .rdx).toNat) =
      (rspOf m₀).toNat - 360 + (reg m₀ .rdx).toNat from by omega]
  · refine ⟨sk, ?_, ?_, ?_⟩
    · rw [ra, rb]
      exact mappedSub (h1.mapped 0 _ _ rfl) (by omega)
    · unfold NoWrap; rw [ra, rb, ta]; omega
    · unfold Apart; rw [ra, rb, ta, rs, ts]; omega
  · intro p hp
    rw [ra, rb] at hp
    exact rangeWin (by rw [ta]; omega) (by rw [ta]; omega) (by rw [ta]; omega) hp
  · exact fun pc h => ⟨_, .tail _ (.tail _ (.head _)), h⟩
  -- up to `memcpy`
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  refine (segF (i := 21) (j := 25) (Host.addrOf (k + 25)).toBitVec hG hp (by decide +kernel) hhB h1
    h2 (fun _ _ => rfl) c0 w0).seq _ (fun st h => ?_) rfl
  clear h1 h2 ra rb rs sk ta ts h4
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have ra : reg st.data .rdi = lowOf m₀ 656 + BitVec.ofNat 64 296 := h1.regs .rdi _ rfl
  have rb : reg st.data .rdx = reg m₀ .rdx := h1.regs .rdx _ rfl
  have rc : reg st.data .rsi = reg m₀ .rsi := h1.regs .rsi _ rfl
  have rs : rspOf st.data = lowOf m₀ 656 + BitVec.ofNat 64 (288 + 0) := h1.regs .rsp _ rfl
  obtain ⟨-, sk⟩ := spAt (n := 0) (r := 288) hnw (h1.mapped 0 _ _ rfl) rs (by omega)
  have ta := at' 296 (by omega)
  have ts := at' (288 + 0) (by omega)
  refine (Run.cast (b := cpCost ((rspOf m₀).toNat - 360) (reg m₀ .rsi).toNat (reg m₀ .rdx).toNat) ?_
    (callF (A' := hhMid) (W := [(0, 296, 432)]) ec hG ⟨h3, h4⟩ h1 h2 ?_ ?_ (w0' _ _ (by omega)) ?_
      (by decide +kernel))).seq _ (fun st h => ?_) rfl
  · rw [ra, rb, rc, ta, show (lowOf m₀ 656).toNat + 296 = (rspOf m₀).toNat - 360 from by omega]
  · refine ⟨sk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ra, rb]
      exact mappedSub (h1.mapped 0 _ _ rfl) (by omega)
    · rw [rc, rb]
      exact fun i hi => h2.kept _ (hdm i hi)
    · unfold NoWrap; rw [ra, rb, ta]; omega
    · unfold NoWrap; rw [rc, rb]; omega
    · unfold Apart; rw [ra, rb, rc, ta]; omega
    · unfold Apart; rw [ra, rb, ta, rs, ts]; omega
  · intro p hp
    rw [ra, rb] at hp
    exact rangeWin (by rw [ta]; omega) (by rw [ta]; omega) (by rw [ta]; omega) hp
  · exact fun pc h => ⟨_, .tail _ (.head _), h⟩
  -- up to `keccak_f`
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  refine (segF (i := 25) (j := 26) 0 hG hp (by decide +kernel) hhD h1 h2 nofun c0 w0).seq
    (37 + (6005 + 13)) (fun st h => ?_) (by omega)
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  refine (segF (i := 26) (j := 63) (Host.addrOf (k + 63)).toBitVec hG hp (by decide +kernel) hhE h1
    h2 (fun _ _ => rfl) c0 w0).seq _ (fun st h => ?_) rfl
  clear h1 h2 ra rb rc rs sk ta ts h4
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have ra : reg st.data .rdi = lowOf m₀ 656 + BitVec.ofNat 64 432 := h1.regs .rdi _ rfl
  have rs : rspOf st.data = lowOf m₀ 656 + BitVec.ofNat 64 (0 + 288) := h1.regs .rsp _ rfl
  obtain ⟨sl, sk⟩ := spAt (n := 288) (r := 0) hnw (h1.mapped 0 _ _ rfl) rs (by omega)
  have ta := at' 432 (by omega)
  have sl : lowOf st.data 288 = lowOf m₀ 656 := sl.trans (BitVec.add_zero _)
  refine (callF (A' := ⟨hhRegs 296, hhSaved⟩) (W := [(0, 0, 632)]) ek hG ⟨h3, h4⟩ h1 h2 ?_ ?_
    (w0' _ _ (by omega)) ?_ (by decide +kernel)).seq 13 (fun st h => ?_) rfl
  · refine ⟨sk, ?_, ?_, ?_, fun i hi => h2.kept _ (hrm i hi), hrn, ?_, ?_⟩
    · rw [ra]
      exact mappedSub (h1.mapped 0 _ _ rfl) (by omega)
    · unfold NoWrap; rw [ra, ta]; omega
    · unfold Apart; rw [ra, ta, sl]; omega
    · unfold Apart; rw [sl]; omega
    · unfold Apart; rw [ra, ta]; omega
  · rintro p (hp | hp)
    · rw [ra] at hp
      exact rangeWin (by rw [ta]; omega) (by omega) (by rw [ta]; omega) hp
    · rw [sl] at hp
      exact rangeWin (by omega) (by omega) (by omega) hp
  · exact fun pc h => ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h⟩
  -- the return
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  have h5 : Sat (hhGeo' m₀) hhEnd m :=
    satMk ⟨h1.regs .rsp _ rfl, (h1.regs .rbx _ rfl).trans (BitVec.add_zero _).symm,
        h1.regs .rbp _ rfl, h1.regs .r12 _ rfl, h1.regs .r13 _ rfl, trivial⟩
      ⟨h1.slots _ (.head _), h1.slots _ (.tail _ (.head _)), h1.slots _ (.tail _ (.tail _ (.head _))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.head _)))), trivial⟩
      ⟨h1.mapped 0 _ _ rfl, fun i hi => h2.kept _ (hom i hi), trivial⟩
  refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
    (segF 0 hG' hp (by decide +kernel) hhF h5 h2 nofun c0 w1)
  exact doneOf (G := hhGeo' m₀) (o := 664) rfl (low_add m₀ 656 8) rfl h.1.1 h.1.2 h.2

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host] {k : Nat} {m₀ : MachineData} {G : Geo} {Sh : Shape} {A A' : Abs}

omit [Host] in
/-- A callee's range in one of the windows. -/
theorem inWin {B a : BitVec 64} {r N n lo hi : Nat} {l : List (BitVec 64 × Nat)}
    {W : List (Nat × Nat × Nat)} {p : BitVec 64} (hr : l[r]? = some (B, N)) (hw : (r, lo, hi) ∈ W)
    (ha : a.toNat + n ≤ 2 ^ 64) (h1 : B.toNat + lo ≤ a.toNat) (h2 : a.toNat + n ≤ B.toNat + hi)
    (h : InRange a n p) : Win l W p := by
  rw [inRange_iff ha] at h
  exact ⟨_, hw, B, N, hr, by dsimp only; omega, by dsimp only; omega⟩

/-- A call of `memcpy` with RSP 288 bytes into the frame at `B`. -/
theorem callCp {C C' : Int64 → Prop} (ec : Exact (Labels.label "memcpy") C' MemcpyPre
      (fun m => InRange (reg m .rdi) (reg m .rdx).toNat)
      (fun m => cpCost (reg m .rdi).toNat (reg m .rsi).toNat (reg m .rdx).toNat))
    (hG : G.Ok Sh) {next : Int64} {e : Env} {st : MachineState} {R : BitVec 64 → Prop}
    (hpc : PcOk e (.call "memcpy") next st) (hm : Sat G A st.data) (h0 : Fr m₀ R st.data)
    {B : BitVec 64} {N d s n r lo : Nat} (h0B : G.regions[0]? = some (B, N)) (hN : 296 ≤ N)
    (hsp : rspOf st.data = B + BitVec.ofNat 64 288) (rd : (reg st.data .rdi).toNat = d)
    (rs : (reg st.data .rsi).toNat = s) (rn : (reg st.data .rdx).toNat = n)
    {B' : BitVec 64} {N' wl hi : Nat} (hB' : G.regions[r]? = some (B', N')) (hd : d = B'.toNat + lo)
    (hwl : wl ≤ lo) (hhi : lo + n ≤ hi) (hlo : hi ≤ N') (hsm : Mapped st.data.dmem (reg st.data .rsi) n) (hsn : s + n ≤ 2 ^ 64)
    (hds : d + n ≤ s ∨ s + n ≤ d) (hdr : d + n ≤ B.toNat + 288 ∨ B.toNat + 296 ≤ d)
    (hR : ∀ p, Win G.regions [(r, wl, hi)] p → R p) (hC : ∀ pc, C' pc → C pc)
    (hc : (survive [(r, wl, hi)] A A' && winOk Sh [(r, wl, hi)] && slotsIn Sh A) = true) :
    Run (In C m₀ R) (fun st' => (Sat G A' st'.data ∧ Fr m₀ R st'.data) ∧ st'.pc = next)
      (cpCost d s n) st := by
  have hnw := hG.noWrap 0 B N h0B
  have hnw' := hG.noWrap r B' N' hB'
  obtain ⟨-, sk⟩ := spAt (n := 0) (r := 288) hnw (hm.mapped 0 B N h0B) hsp (by omega)
  have ts : (rspOf st.data).toNat = B.toNat + 288 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have ha : reg st.data .rdi = B' + BitVec.ofNat 64 lo := by
    apply BitVec.eq_of_toNat_eq
    by_cases hlt : B'.toNat + lo < 2 ^ 64
    · rw [rd, hd, toNat_add_ofNat _ _ hlt]
    · have := (reg st.data .rdi).isLt
      omega
  refine Run.cast (by rw [rd, rs, rn]) (callF ec hG hpc hm h0 ?_ ?_ hR hC hc)
  · refine ⟨sk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rn, ha]
      exact fun i hi => by rw [addr_add]; exact hm.mapped r B' N' hB' _ (by omega)
    · rw [rn]; exact hsm
    · unfold NoWrap; rw [rd, rn]; omega
    · unfold NoWrap; rw [rs, rn]; omega
    · unfold Apart; rw [rd, rn, rs]; exact hds
    · unfold Apart; rw [rd, rn, ts]; omega
  · intro p hp
    rw [rn] at hp
    exact inWin hB' (.head _) (by rw [rd]; omega) (by rw [rd]; omega) (by rw [rd]; omega) hp

/-- A call of `memset` with RSP `z` bytes into the frame at `B`. -/
theorem callSt {E : MachineData → MachineData → Prop} (z : Nat) {C C' : Int64 → Prop}
    (es : ExactP (Labels.label "memset") C' MemsetPre
      (fun m => InRange (reg m .rdi) (reg m .rdx).toNat)
      (fun m => stCost (reg m .rdi).toNat (reg m .rdx).toNat) E)
    (hG : G.Ok Sh) {next : Int64} {e : Env} {st : MachineState} {R : BitVec 64 → Prop}
    (hpc : PcOk e (.call "memset") next st) (hm : Sat G A st.data) (h0 : Fr m₀ R st.data)
    {B : BitVec 64} {N d n r lo : Nat} (h0B : G.regions[0]? = some (B, N)) (hN : z + 8 ≤ N)
    (hsp : rspOf st.data = B + BitVec.ofNat 64 z) (rd : (reg st.data .rdi).toNat = d)
    (rn : (reg st.data .rdx).toNat = n)
    {B' : BitVec 64} {N' wl hi : Nat} (hB' : G.regions[r]? = some (B', N')) (hd : d = B'.toNat + lo)
    (hwl : wl ≤ lo) (hhi : lo + n ≤ hi) (hlo : hi ≤ N') (hdr : d + n ≤ B.toNat + z ∨ B.toNat + (z + 8) ≤ d)
    (hR : ∀ p, Win G.regions [(r, wl, hi)] p → R p) (hC : ∀ pc, C' pc → C pc)
    (hc : (survive [(r, wl, hi)] A A' && winOk Sh [(r, wl, hi)] && slotsIn Sh A) = true) :
    Run (In C m₀ R) (fun st' => ((Sat G A' st'.data ∧ Fr m₀ R st'.data) ∧ st'.pc = next) ∧
      E st.data st'.data)
      (stCost d n) st := by
  have hnw := hG.noWrap 0 B N h0B
  have hnw' := hG.noWrap r B' N' hB'
  obtain ⟨-, sk⟩ := spAt (n := 0) (r := z) hnw (hm.mapped 0 B N h0B) hsp (by omega)
  have ts : (rspOf st.data).toNat = B.toNat + z := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have ha : reg st.data .rdi = B' + BitVec.ofNat 64 lo := by
    apply BitVec.eq_of_toNat_eq
    by_cases hlt : B'.toNat + lo < 2 ^ 64
    · rw [rd, hd, toNat_add_ofNat _ _ hlt]
    · have := (reg st.data .rdi).isLt
      omega
  refine Run.cast (by rw [rd, rn]) (callP es hG hpc hm h0 ?_ ?_ hR hC hc)
  · refine ⟨sk, ?_, ?_, ?_⟩
    · rw [rn, ha]
      exact fun i hi => by rw [addr_add]; exact hm.mapped r B' N' hB' _ (by omega)
    · unfold NoWrap; rw [rd, rn]; omega
    · unfold Apart; rw [rd, rn, ts]; omega
  · intro p hp
    rw [rn] at hp
    exact inWin hB' (.head _) (by rw [rd]; omega) (by rw [rd]; omega) (by rw [rd]; omega) hp

/-- A call of `keccak_f` with RSP 288 bytes into the frame at `B`. -/
theorem callKf {C C' : Int64 → Prop} (ek : Exact (Labels.label Common.KeccakF.entryLabel) C' KfPre KfR
      (fun _ => 6005))
    (hG : G.Ok Sh) {next : Int64} {e : Env} {st : MachineState} {R : BitVec 64 → Prop}
    (hpc : PcOk e (.call Common.KeccakF.entryLabel) next st) (hm : Sat G A st.data)
    (h0 : Fr m₀ R st.data)
    {B : BitVec 64} {N r lo : Nat} (h0B : G.regions[0]? = some (B, N)) (hN : 296 ≤ N)
    (hsp : rspOf st.data = B + BitVec.ofNat 64 288)
    {B' : BitVec 64} {N' : Nat} (hB' : G.regions[r]? = some (B', N'))
    (rd : reg st.data .rdi = B' + BitVec.ofNat 64 lo) (hlo : lo + 200 ≤ N')
    (hdr : B'.toNat + lo + 200 ≤ B.toNat ∨ B.toNat + 296 ≤ B'.toNat + lo)
    (hrm : Mapped m₀.dmem rcAt 192) (hrn : NoWrap rcAt 192) (hrB : Apart rcAt 192 B 296)
    (hrd : B'.toNat + lo + 200 ≤ rcAt.toNat ∨ rcAt.toNat + 192 ≤ B'.toNat + lo)
    (hR : ∀ p, Win G.regions [(0, 0, 288), (r, lo, lo + 200)] p → R p) (hC : ∀ pc, C' pc → C pc)
    (hc : (survive [(0, 0, 288), (r, lo, lo + 200)] A A' &&
      winOk Sh [(0, 0, 288), (r, lo, lo + 200)] && slotsIn Sh A) = true) :
    Run (In C m₀ R) (fun st' => (Sat G A' st'.data ∧ Fr m₀ R st'.data) ∧ st'.pc = next)
      6005 st := by
  have hnw := hG.noWrap 0 B N h0B
  have hnw' := hG.noWrap r B' N' hB'
  obtain ⟨sl, sk⟩ := spAt (n := 288) (r := 0) hnw (hm.mapped 0 B N h0B) hsp (by omega)
  have sl : lowOf st.data 288 = B := sl.trans (BitVec.add_zero _)
  have ta : (reg st.data .rdi).toNat = B'.toNat + lo := by
    rw [rd, toNat_add_ofNat _ _ (by omega)]
  unfold Apart at hrB
  refine callF ek hG hpc hm h0 ?_ ?_ hR hC hc
  · refine ⟨sk, ?_, ?_, ?_, fun i hi => h0.kept _ (hrm i hi), hrn, ?_, ?_⟩
    · rw [rd]
      exact fun i hi => by rw [addr_add]; exact hm.mapped r B' N' hB' _ (by omega)
    · unfold NoWrap; rw [ta]; omega
    · unfold Apart; rw [ta, sl]; omega
    · unfold Apart; rw [sl]; omega
    · unfold Apart; rw [ta]; omega
  · rintro p (hp | hp)
    · exact inWin hB' (.tail _ (.head _)) (by rw [ta]; omega) (by rw [ta]; omega)
        (by rw [ta]; omega) hp
    · rw [sl] at hp
      exact inWin h0B (.head _) (by omega) (by omega) (by omega) hp

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym

/-! ## `Hasher::finalize` -/

/-- A hasher's position in its buffer: its word at byte 336. -/
def posOf (m : MachineData) (h : BitVec 64) : Nat := (wordAt m (h + 336#64)).toNat

def fiGot : List Write :=
  [⟨1, 0, 8, .label "memset"⟩, ⟨2, 0, 8, .label "memcpy"⟩, ⟨3, 336, 8, .var 3⟩]
def fiSaved : List Write :=
  [⟨0, 640, 8, .var 5⟩, ⟨0, 648, 8, .var 7⟩, ⟨0, 656, 8, .var 9⟩, ⟨0, 664, 8, .var 10⟩,
    ⟨0, 672, 8, .var 11⟩]
def fiSh : Shape :=
  { sizes := [680, 8, 8, 344], ro := [1, 2, 3], gots := [("memset", 1), ("memcpy", 2)],
    bounds := [(3, 136)] }
def fiSh' : Shape := { sizes := [680, 32] }
def fiIn : Abs :=
  ⟨(.rdi, .var 0) :: (.rsi, .ptr 3 0) :: (.rsp, .ptr 0 672) :: keep.tail,
    ⟨0, 672, 8, .var 11⟩ :: fiGot⟩
def fiR1 (o : Int) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 o), (.rbx, .var 0), (.r14, .ptr 3 0), (.rbp, .var 6), (.r13, .var 8)]
def fiR2 (o : Int) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 o), (.rbx, .var 0), (.r12, .ptr 0 304), (.r14, .ptr 3 200), (.r15, .var 3),
    (.rbp, .var 6), (.r13, .var 8)]
def fiC1 : Abs :=
  ⟨(.rdi, .ptr 0 440) :: (.rsi, .ptr 3 0) :: (.rdx, .lit 200) :: fiR1 288, fiSaved ++ fiGot⟩
def fiC2 : Abs := ⟨(.rdi, .ptr 0 304) :: (.rdx, .lit 136) :: fiR2 288, fiSaved ++ fiGot⟩
def fiC3 : Abs :=
  ⟨(.rdi, .ptr 0 304) :: (.rsi, .ptr 3 200) :: (.rdx, .var 3) :: fiR2 288, fiSaved ++ fiGot⟩
def fiC4 : Abs := ⟨(.rdi, .ptr 0 440) :: fiR2 288, fiSaved⟩
def fiM1 : Abs := ⟨fiR1 296, fiSaved ++ fiGot⟩
def fiM1' : Abs := ⟨(.r15, .var 3) :: fiR1 296, fiSaved ++ fiGot⟩
def fiM2 : Abs := ⟨fiR2 296, fiSaved ++ fiGot⟩
def fiEnd : Abs := ⟨[(.rsp, .ptr 0 296), (.rbx, .ptr 1 0), (.rbp, .var 6), (.r13, .var 8)], fiSaved⟩
def fiOut : Abs := ⟨(.rsp, .ptr 0 680) :: keep.tail, []⟩

theorem fiA : check fiSh [(0, 0, 672)] fiIn ((Common.Finalize.code.drop 0).take (11 - 0)) fiC1 =
    some (.call "memcpy", 10) := by decide +kernel
theorem fiB : check fiSh [(0, 0, 672)] fiM1 ((Common.Finalize.code.drop 11).take (14 - 11)) fiM1' =
    some (.cond (.not (.cmp .ult .W64 (.var 3) (.lit 137))) ".LFinalize_3", 3) := by decide +kernel
theorem fiC : check fiSh [(0, 0, 672)] fiM1' ((Common.Finalize.code.drop 14).take (16 - 14)) fiM1' =
    some (.cond (.cmp .eq .W64 (.var 3) (.lit 136)) ".LFinalize_4", 2) := by decide +kernel
theorem fiD : check fiSh [(0, 0, 672)] fiM1' ((Common.Finalize.code.drop 16).take (22 - 16)) fiC2 =
    some (.call "memset", 6) := by decide +kernel
theorem fiE : check fiSh [(0, 0, 672)] fiM2 ((Common.Finalize.code.drop 22).take (26 - 22)) fiC3 =
    some (.call "memcpy", 4) := by decide +kernel
theorem fiF : check fiSh [(0, 0, 672)] fiM2 ((Common.Finalize.code.drop 26).take (27 - 26)) fiM2 =
    some (.fall, 1) := by decide +kernel
theorem fiG : check fiSh [(0, 0, 672)] fiM2 ((Common.Finalize.code.drop 27).take (64 - 27)) fiC4 =
    some (.call Common.KeccakF.entryLabel, 37) := by decide +kernel
theorem fiH : check fiSh' [(1, 0, 32)] fiEnd ((Common.Finalize.code.drop 64).take (78 - 64)) fiOut =
    some (.ret (.var 11), 14) := by decide +kernel
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host] {k : Nat} {m₀ : MachineData}

/-- The entries of the three functions the hasher calls. -/
theorem entries {kc ks kk : Nat} (hc : Placed Common.Memcpy.code kc)
    (hs : Placed Common.Memset.code ks) (hk : Placed Common.KeccakF.code kk) :
    Exact (Labels.label "memcpy") (At Common.Memcpy.code kc) MemcpyPre
      (fun m => InRange (reg m .rdi) (reg m .rdx).toNat)
      (fun m => cpCost (reg m .rdi).toNat (reg m .rsi).toNat (reg m .rdx).toNat) ∧
    ExactP (Labels.label "memset") (At Common.Memset.code ks) MemsetPre
      (fun m => InRange (reg m .rdi) (reg m .rdx).toNat)
      (fun m => stCost (reg m .rdi).toNat (reg m .rdx).toNat)
      (fun m m' => Fill m (reg m .rdx).toNat m') ∧
    Exact (Labels.label Common.KeccakF.entryLabel) (At Common.KeccakF.code kk) KfPre KfR
      (fun _ => 6005) :=
  ⟨(cpExact hc).entry (hc.label (j := 0) rfl).symm, (hs.label (j := 0) rfl).symm ▸ stExact hs,
    (kfExact hk).entry (hk.label (j := 0) rfl).symm⟩

/-- What `Hasher::finalize` needs. -/
def FiPre (m : MachineData) : Prop :=
  posOf m (reg m .rsi) < 136 ∧ StackOk m 672 ∧ RcOk m 672 ∧
    Mapped m.dmem (reg m .rsi) 344 ∧ NoWrap (reg m .rsi) 344 ∧
    Mapped m.dmem (reg m .rdi) 32 ∧ NoWrap (reg m .rdi) 32 ∧
    Apart (reg m .rsi) 344 (lowOf m 672) 680 ∧ Apart (reg m .rdi) 32 (lowOf m 672) 680 ∧
    GotAt m 672 [] ["memcpy", "memset"]

def FiR (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m .rdi) 32 p ∨ InRange (lowOf m 672) 672 p

/-- The steps of `Hasher::finalize`: `a` its frame, `h` the hasher, `p` its position. -/
def fiCost (a h p : Nat) : Nat :=
  10 + (cpCost (a + 144) h 200 + (3 + (2 + (6 + (stCost (a + 8) 136 +
    (4 + (cpCost (a + 8) (h + 200) p + (1 + (37 + (6005 + 14))))))))))

def fiGeo (m : MachineData) : Geo :=
  ⟨[(lowOf m 672, 680), (gotAddr "memset", 8), (gotAddr "memcpy", 8), (reg m .rsi, 344)],
    mv m (posOf m (reg m .rsi)), [1, 2, 3]⟩
def fiGeo' (m : MachineData) : Geo :=
  ⟨[(lowOf m 672, 680), (reg m .rdi, 32)], mv m (posOf m (reg m .rsi)), []⟩

theorem ltEval (e : Env) (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval e = decide ((a.eval e).toNat < (b.eval e).toNat) := by
  show (low .W64 (a.eval e)).ult (low .W64 (b.eval e)) = _
  rw [low_W64, low_W64]
  rfl

theorem eqEval (e : Env) (a b : Sym) :
    (SBool.cmp .eq .W64 a b).eval e = decide ((a.eval e).toNat = (b.eval e).toNat) := by
  show (low .W64 (a.eval e) == low .W64 (b.eval e)) = _
  rw [low_W64, low_W64]
  exact decide_eq_decide.mpr BitVec.toNat_inj.symm

theorem posVar (m : MachineData) (h : BitVec 64) :
    (BitVec.ofNat 64 (posOf m h)).toNat = posOf m h := by
  unfold posOf
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A hasher's position, as a word of its region. -/
theorem posSlot {m : MachineData} {h : BitVec 64} (hm : Mapped m.dmem h 344) (i : Nat) (hi : i < 8) :
    m.dmem.get? (h + BitVec.ofNat 64 (336 + i)) =
      some (byteOf (BitVec.ofNat 64 (posOf m h)) i) := by
  rw [← addr_add, posOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact wordBytes (mappedSub hm (by omega)) i hi

theorem fiExact {kc ks kk : Nat} (hp : Placed Common.Finalize.code k)
    (hc : Placed Common.Memcpy.code kc) (hs : Placed Common.Memset.code ks)
    (hk : Placed Common.KeccakF.code kk) :
    Exact (Host.addrOf k) (AtL [(Common.Finalize.code, k), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)]) FiPre FiR
      (fun m => fiCost ((rspOf m).toNat - 376) (reg m .rsi).toNat (posOf m (reg m .rsi))) := by
  intro m₀ ⟨hn, hstk, ⟨hrm, hrn, hra⟩, hhm, hhn, hom, hon, hhs, hos, hgot⟩
  have c0 : ∀ pc, At Common.Finalize.code k pc → AtL [(Common.Finalize.code, k),
      (Common.Memcpy.code, kc), (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc :=
    fun pc h => ⟨_, .head _, h⟩
  have c1 : ∀ pc, At Common.Memcpy.code kc pc → AtL [(Common.Finalize.code, k),
      (Common.Memcpy.code, kc), (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc :=
    fun pc h => ⟨_, .tail _ (.head _), h⟩
  obtain ⟨gc1, gc2, gc3, -⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨gs1, gs2, gs3, -⟩ := hgot.1 "memset" (.tail _ (.head _))
  obtain ⟨ec, es, ek⟩ := entries hc hs hk
  have hB := low_toNat hstk
  have hnw := low_noWrap hstk
  have hG : (fiGeo m₀).Ok fiSh :=
    { sizes := ⟨rfl, rfl, rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨hnw, gs2, gc2, hhn, trivial⟩
      apart := Pw.all ⟨⟨gs3.symm, gc3.symm, hhs.symm, trivial⟩, ⟨trivial, trivial, trivial⟩,
        ⟨trivial, trivial⟩, trivial, trivial⟩
      labels := trivial
      bounds := ⟨lt_of_eq_of_lt (posVar _ _) hn, trivial⟩
      aliases := trivial
      gots := ⟨rfl, rfl, trivial⟩ }
  have hG' : (fiGeo' m₀).Ok fiSh' :=
    { sizes := ⟨rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨hnw, hon, trivial⟩
      apart := Pw.all ⟨⟨hos.symm, trivial⟩, trivial, trivial⟩
      labels := trivial
      bounds := trivial
      aliases := trivial }
  unfold NoWrap at hnw hhn hon
  unfold Apart at hhs hos
  have w0 : ∀ W, W.all (fun a => a.1 == 0 && Nat.ble a.2.2 672) = true →
      ∀ p, Win (fiGeo m₀).regions W p → FiR m₀ p :=
    fun W hW p hp => .inr (winLow (by omega) hW p hp)
  have w1 : ∀ p, Win (fiGeo' m₀).regions [(1, 0, 32)] p → FiR m₀ p := by
    rintro p ⟨a, h, b, n, hb, h1, h2⟩
    cases List.mem_singleton.mp h
    cases hb
    exact .inl (by rw [inRange_iff hon]; dsimp only at h1 h2; omega)
  have hs0 : Sat (fiGeo m₀) fiIn m₀ :=
    satMk ⟨rfl, (BitVec.add_zero _).symm, by
        have := low_add m₀ 672 0
        rw [BitVec.add_zero] at this
        exact this.symm, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨fun i hi => lowRet hstk i hi, fun i hi => gotWord gs1 i hi, fun i hi => gotWord gc1 i hi,
        fun i hi => posSlot hhm i hi, trivial⟩
      ⟨hstk.2.2, gotMapped gs1, gotMapped gc1, hhm, trivial⟩
  have at' : ∀ j, j ≤ 672 → (lowOf m₀ 672 + BitVec.ofNat 64 j).toNat = (lowOf m₀ 672).toNat + j :=
    fun j hj => toNat_add_ofNat _ _ (by omega)
  have h200 : (reg m₀ .rsi + 200#64).toNat = (reg m₀ .rsi).toNat + 200 :=
    toNat_add_ofNat _ _ (by omega)
  have e1 : (rspOf m₀).toNat - 376 + 144 = (lowOf m₀ 672).toNat + 440 := by omega
  have e2 : (rspOf m₀).toNat - 376 + 8 = (lowOf m₀ 672).toNat + 304 := by omega
  -- the first `memcpy`
  refine (segF (i := 0) (j := 11) (Host.addrOf (k + 11)).toBitVec hG hp (by decide +kernel) fiA hs0
    (Fr.refl m₀ _) (fun _ _ => rfl) c0 (w0 _ (by decide))).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (Run.cast (by rw [e1]) (callCp (A' := fiM1) (wl := 440) (hi := 640) (n := 200) (r := 0) (lo := 440)
    (d := (lowOf m₀ 672).toNat + 440) (s := (reg m₀ .rsi).toNat) ec hG h3 h1 h2 rfl
    (by omega) (h1.regs .rsp _ rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi _ rfl)).trans (at' 440 (by omega)))
    (congrArg BitVec.toNat ((h1.regs .rsi _ rfl).trans (BitVec.add_zero _)))
    (congrArg BitVec.toNat (h1.regs .rdx _ rfl)) rfl rfl (by omega) (by omega) (by omega)
    (by
      rw [show reg st.data .rsi = reg m₀ .rsi from (h1.regs .rsi _ rfl).trans (BitVec.add_zero _)]
      exact fun i hi => h2.kept _ (hhm i (by omega))) (by omega) (by omega) (by omega)
    (w0 _ (by decide)) c1 (by decide +kernel))).seq _ (fun st h => ?_) rfl
  clear h1 h2 h3
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- the bounds checks
  refine (segF (i := 11) (j := 14) 0 hG hp (by decide +kernel) fiB h1 h2 nofun c0
    (w0 _ (by decide))).seq _ (fun st h => ?_) rfl
  clear h1 h2
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have pv : ∀ m', ((Sym.var 3).eval ((fiGeo m₀).env m' 0)).toNat = posOf m₀ (reg m₀ .rsi) :=
    fun _ => posVar _ _
  have h3 : pc = Host.addrOf (k + 14) := by
    refine h3.trans ?_
    rw [show (SBool.not (.cmp .ult .W64 (.var 3) (.lit 137))).eval ((fiGeo m₀).env _ 0) = false from by
      show (!_) = false
      rw [ltEval, pv, show ((Sym.lit 137).eval ((fiGeo m₀).env _ 0)).toNat = 137 from rfl,
        decide_eq_true (by omega)]
      rfl]
    rfl
  subst h3
  refine (segF (i := 14) (j := 16) 0 hG hp (by decide +kernel) fiC h1 h2 nofun c0
    (w0 _ (by decide))).seq _ (fun st h => ?_) rfl
  clear h1 h2
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 : pc = Host.addrOf (k + 16) := by
    refine h3.trans ?_
    rw [show (SBool.cmp .eq .W64 (.var 3) (.lit 136)).eval ((fiGeo m₀).env _ 0) = false from by
      rw [eqEval, pv, show ((Sym.lit 136).eval ((fiGeo m₀).env _ 0)).toNat = 136 from rfl,
        decide_eq_false (by omega)]]
    rfl
  subst h3
  -- `memset`
  refine (segF (i := 16) (j := 22) (Host.addrOf (k + 22)).toBitVec hG hp (by decide +kernel) fiD h1
    h2 (fun _ _ => rfl) c0 (w0 _ (by decide))).seq _ (fun st h => ?_) rfl
  clear h1 h2
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (Run.cast (by rw [e2]) (callSt 288 (A' := fiM2) (wl := 304) (hi := 440) (n := 136) (r := 0) (lo := 304)
    (d := (lowOf m₀ 672).toNat + 304) es hG h3 h1 h2 rfl
    (by omega) (h1.regs .rsp _ rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi _ rfl)).trans (at' 304 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx _ rfl)) rfl rfl (by omega) (by omega) (by omega)
    (by omega) (w0 _ (by decide)) (fun pc h => ⟨_, .tail _ (.tail _ (.head _)), h⟩) (by decide +kernel))).seq _
    (fun st h => ?_) rfl
  clear h1 h2 h3
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- the second `memcpy`
  refine (segF (i := 22) (j := 26) (Host.addrOf (k + 26)).toBitVec hG hp (by decide +kernel) fiE h1
    h2 (fun _ _ => rfl) c0 (w0 _ (by decide))).seq _ (fun st h => ?_) rfl
  clear h1 h2
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have rs : reg st.data .rsi = reg m₀ .rsi + 200#64 := h1.regs .rsi _ rfl
  refine (Run.cast (by rw [e2]) (callCp (A' := fiM2) (wl := 304) (hi := 440)
    (n := posOf m₀ (reg m₀ .rsi)) (r := 0) (lo := 304)
    (d := (lowOf m₀ 672).toNat + 304) (s := (reg m₀ .rsi).toNat + 200) ec hG h3 h1 h2 rfl
    (by omega) (h1.regs .rsp _ rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi _ rfl)).trans (at' 304 (by omega)))
    ((congrArg BitVec.toNat rs).trans h200)
    ((congrArg BitVec.toNat (h1.regs .rdx _ rfl)).trans (posVar _ _)) rfl rfl (by omega) (by omega)
    (by omega)
    (by
      rw [rs]
      exact fun i hi => by rw [addr_add]; exact h2.kept _ (hhm _ (by omega)))
    (by omega) (by omega) (by omega)
    (w0 _ (by decide)) c1 (by decide +kernel))).seq _ (fun st h => ?_) rfl
  clear h1 h2 h3 rs
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- `keccak_f`
  refine (segF (i := 26) (j := 27) 0 hG hp (by decide +kernel) fiF h1 h2 nofun c0
    (w0 _ (by decide))).seq _ (fun st h => ?_) rfl
  clear h1 h2
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  refine (segF (i := 27) (j := 64) (Host.addrOf (k + 64)).toBitVec hG hp (by decide +kernel) fiG h1
    h2 (fun _ _ => rfl) c0 (w0 _ (by decide))).seq _ (fun st h => ?_) rfl
  clear h1 h2
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold Apart at hra
  refine (callKf (A' := ⟨fiR2 296, fiSaved⟩) (r := 0) (lo := 440) ek hG h3 h1 h2 rfl (by omega)
    (h1.regs .rsp _ rfl) rfl (h1.regs .rdi _ rfl) (by omega) (by omega) hrm hrn
    (by unfold Apart; omega) (by omega) (w0 _ (by decide))
    (fun pc h => ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h⟩) (by decide +kernel)).seq 14
    (fun st h => ?_) rfl
  clear h1 h2 h3
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- the return
  have h5 : Sat (fiGeo' m₀) fiEnd m :=
    satMk ⟨h1.regs .rsp _ rfl, (h1.regs .rbx _ rfl).trans (BitVec.add_zero _).symm,
        h1.regs .rbp _ rfl, h1.regs .r13 _ rfl, trivial⟩
      ⟨h1.slots _ (.head _), h1.slots _ (.tail _ (.head _)), h1.slots _ (.tail _ (.tail _ (.head _))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.head _)))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), trivial⟩
      ⟨h1.mapped 0 _ _ rfl, fun i hi => h2.kept _ (hom i hi), trivial⟩
  refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
    (segF 0 hG' hp (by decide +kernel) fiH h5 h2 nofun c0 w1)
  exact doneOf (G := fiGeo' m₀) (o := 680) (i := posOf m₀ (reg m₀ .rsi)) rfl (low_add m₀ 672 8) rfl
    h.1.1 h.1.2 h.2

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym

/-! ## `Hasher::update` -/

/-- The entry's registers; the position, the bytes left, the data left and the bytes to copy. -/
def uv (m : MachineData) (p r : Nat) (d : BitVec 64) (t : Nat) : Nat → BitVec 64
  | 3 => BitVec.ofNat 64 p | 13 => BitVec.ofNat 64 r | 14 => d | 15 => BitVec.ofNat 64 t
  | i => mv m 0 i

def upGot : Write := ⟨2, 0, 8, .label "memcpy"⟩
def upSaved : List Write :=
  [⟨0, 352, 8, .var 5⟩, ⟨0, 360, 8, .var 7⟩, ⟨0, 368, 8, .var 8⟩, ⟨0, 376, 8, .var 9⟩,
    ⟨0, 384, 8, .var 10⟩, ⟨0, 392, 8, .var 6⟩, ⟨0, 400, 8, .var 11⟩]
def upSh : Shape := { sizes := [408, 344, 8], ro := [2], gots := [("memcpy", 2)] }
def upIn : Abs :=
  ⟨(.rdi, .ptr 1 0) :: (.rsi, .var 14) :: (.rdx, .var 13) :: (.rsp, .ptr 0 400) :: keep.tail,
    [⟨0, 400, 8, .var 11⟩, upGot, ⟨1, 336, 8, .var 3⟩]⟩
def upRegs (o : Int) (b d : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 o), (.rbx, b), (.r15, d), (.r14, .ptr 1 0), (.r13, .ptr 1 200),
    (.rbp, .label "memcpy")]
def upSlots (q : Sym) : List Write := upGot :: ⟨1, 336, 8, q⟩ :: upSaved
/-- At the loop's head and at its tail. -/
def upHead (b d q : Sym) : Abs := ⟨(.rdi, q) :: upRegs 296 b d, upSlots q⟩
def upTail (q : Sym) : Abs := ⟨(.rdi, q) :: (.r12, .var 15) :: upRegs 296 (.var 13) (.var 14), upSlots q⟩
def upMinS : Sym :=
  .ite (.cmp .ult .W64 (.var 13) (.bin .sub .W64 (.lit 136) (.var 3))) (.var 13)
    (.bin .sub .W64 (.lit 136) (.var 3))
def upSum (t : Sym) : Sym := .bin .add .W64 t (.var 3)
def upCopy (t : Sym) : Abs :=
  ⟨(.rsi, upSum t) :: (.rdi, .var 3) :: (.r12, t) :: upRegs 296 (.var 13) (.var 14),
    upSlots (.var 3)⟩
def upCall : Abs :=
  ⟨(.rdi, .bin .add .W64 (.ptr 1 200) (.var 3)) :: (.rsi, .var 14) :: (.rdx, .var 15) ::
    (.r12, .var 15) :: upRegs 288 (.var 13) (.var 14), upSlots (.var 3)⟩
def upBack : Abs := ⟨(.r12, .var 15) :: upRegs 296 (.var 13) (.var 14), upSlots (.var 3)⟩
def upKf : Abs :=
  ⟨(.rdi, .ptr 1 0) :: (.r12, .var 15) :: upRegs 288 (.var 13) (.var 14), upGot :: upSaved⟩
def upKf' : Abs := ⟨(.r12, .var 15) :: upRegs 296 (.var 13) (.var 14), upGot :: upSaved⟩
def upOut : Abs := ⟨(.rsp, .ptr 0 408) :: keep.tail, []⟩

def upW : List (Nat × Nat × Nat) := [(0, 0, 400), (1, 0, 344)]

theorem upA : check upSh upW upIn ((Common.Update.code.drop 0).take (15 - 0))
    (upHead (.var 13) (.var 14) (.var 3)) = some (.jump ".LUpdate_1", 14) := by decide +kernel
theorem upB : check upSh upW (upHead (.var 13) (.var 14) (.var 3))
    ((Common.Update.code.drop 21).take (29 - 21)) (upCopy upMinS) =
    some (.cond (.cmp .ult .W64 (upSum upMinS) (.var 3)) ".LUpdate_7", 7) := by decide +kernel
theorem upC : check upSh upW (upCopy (.var 15)) ((Common.Update.code.drop 29).take (31 - 29))
    (upCopy (.var 15)) =
    some (.cond (.not (.cmp .ult .W64 (upSum (.var 15)) (.lit 137))) ".LUpdate_7", 2) := by
  decide +kernel
theorem upD : check upSh upW (upCopy (.var 15)) ((Common.Update.code.drop 31).take (35 - 31))
    upCall = some (.call "memcpy", 4) := by decide +kernel
theorem upE : check upSh upW upBack ((Common.Update.code.drop 35).take (40 - 35))
    (upTail (upSum (.var 15))) =
    some (.cond (.not (.cmp .eq .W64 (upSum (.var 15)) (.lit 136))) ".LUpdate_5", 5) := by
  decide +kernel
theorem upF : check upSh upW (upTail (upSum (.var 15))) ((Common.Update.code.drop 40).take (92 - 40))
    upKf = some (.call Common.KeccakF.entryLabel, 52) := by decide +kernel
theorem upG : check upSh upW upKf' ((Common.Update.code.drop 92).take (95 - 92))
    (upTail (.lit 0)) = some (.jump ".LUpdate_5", 3) := by decide +kernel
/-- The loop's tail, whatever the position. -/
def upLeft : Sym := .bin .sub .W64 (.var 13) (.var 15)
theorem upH0 : check upSh upW (upTail (.lit 0)) ((Common.Update.code.drop 16).take (21 - 16))
    (upHead upLeft (.bin .add .W64 (.var 15) (.var 14)) (.lit 0)) =
    some (.cond (.cmp .eq .W64 (.bin .and .W64 upLeft upLeft) (.lit 0)) ".LUpdate_6", 4) := by
  decide +kernel
theorem upH1 : check upSh upW (upTail (upSum (.var 15))) ((Common.Update.code.drop 16).take (21 - 16))
    (upHead upLeft (.bin .add .W64 (.var 15) (.var 14)) (upSum (.var 15))) =
    some (.cond (.cmp .eq .W64 (.bin .and .W64 upLeft upLeft) (.lit 0)) ".LUpdate_6", 4) := by
  decide +kernel
def upLast (q : Sym) : Abs := ⟨[(.rsp, .ptr 0 296)], ⟨1, 336, 8, q⟩ :: upSaved⟩
def upOut' (q : Sym) : Abs := ⟨upOut.regs, [⟨1, 336, 8, q⟩]⟩
theorem upZ0 : check upSh upW (upLast (.lit 0)) ((Common.Update.code.drop 95).take (105 - 95))
    (upOut' (.lit 0)) = some (.ret (.var 11), 9) := by decide +kernel
theorem upZ1 : check upSh upW (upLast (upSum (.var 15)))
    ((Common.Update.code.drop 95).take (105 - 95)) (upOut' (upSum (.var 15))) =
    some (.ret (.var 11), 9) := by decide +kernel

/-- The steps from the loop's head: `h` the hasher, `p` its position, `r` bytes left at `d`. -/
def upL (h p r d : Nat) : Nat :=
  if p + r < 136 then 31 + cpCost (h + 200 + p) d r
  else 6091 + cpCost (h + 200 + p) d (136 - p) +
    (p + r - 136) / 136 * (6082 + cpCost (h + 200) (d + (136 - p)) 136) +
    if (p + r) % 136 = 0 then 0 else 22 + cpCost (h + 200) (d + (136 - p)) ((p + r) % 136)

theorem cp136 (a d n : Nat) : cpCost a (d + 136) n = cpCost a d n := by
  unfold cpCost
  have : (8 ∣ a ∧ 8 ∣ d + 136 ∧ 8 ∣ n) ↔ (8 ∣ a ∧ 8 ∣ d ∧ 8 ∣ n) := by omega
  simp only [this]

theorem upStep {h p r d : Nat} (hr : 136 < p + r) :
    upL h p r d = 6082 + cpCost (h + 200 + p) d (136 - p) + upL h 0 (p + r - 136) (d + (136 - p)) := by
  obtain ⟨s, hs⟩ : ∃ s, p + r = 136 + (s + 1) := ⟨p + r - 137, by omega⟩
  unfold upL
  rw [ite_neg (by omega), hs]
  rw [show 136 + (s + 1) - 136 = s + 1 from by omega, show (136 + (s + 1)) % 136 = (s + 1) % 136 from by omega,
    Nat.add_zero, Nat.zero_add, Nat.sub_zero]
  by_cases hlt : s + 1 < 136
  · rw [ite_pos hlt, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, ite_neg (by omega)]
    omega
  · rw [ite_neg hlt, cp136, cp136, show (s + 1) / 136 = (s + 1 - 136) / 136 + 1 from by omega,
      Nat.succ_mul]
    generalize (s + 1 - 136) / 136 * (6082 + cpCost (h + 200) (d + (136 - p)) 136) = X
    omega

end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host] {k : Nat} {m₀ : MachineData}

/-- What `Hasher::update` needs. -/
def UpPre (m : MachineData) : Prop :=
  posOf m (reg m .rdi) < 136 ∧ StackOk m 400 ∧ RcOk m 400 ∧
    Mapped m.dmem (reg m .rdi) 344 ∧ NoWrap (reg m .rdi) 344 ∧
    Mapped m.dmem (reg m .rsi) (reg m .rdx).toNat ∧ NoWrap (reg m .rsi) (reg m .rdx).toNat ∧
    Apart (reg m .rdi) 344 (reg m .rsi) (reg m .rdx).toNat ∧
    Apart (reg m .rdi) 344 (lowOf m 400) 408 ∧ Apart (reg m .rdi) 344 rcAt 192 ∧
    GotAt m 400 [(reg m .rdi, 344)] ["memcpy"]

def UpR (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m .rdi) 344 p ∨ InRange (lowOf m 400) 400 p

def upGeo (m : MachineData) (p r : Nat) (d : BitVec 64) (t : Nat) : Geo :=
  ⟨[(lowOf m 400, 408), (reg m .rdi, 344), (gotAddr "memcpy", 8)], uv m p r d t, [2]⟩

theorem upOk (h : UpPre m₀) (p r : Nat) (d : BitVec 64) (t : Nat) : (upGeo m₀ p r d t).Ok upSh := by
  obtain ⟨-, hstk, -, -, hhn, -, -, -, hhs, -, hgot⟩ := h
  obtain ⟨-, gc2, gc3, gc4⟩ := hgot.1 "memcpy" (.head _)
  exact
    { sizes := ⟨rfl, rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨low_noWrap hstk, hhn, gc2, trivial⟩
      apart := Pw.all ⟨⟨hhs.symm, gc3.symm, trivial⟩, ⟨(gc4 _ (.head _)).symm, trivial⟩, trivial,
        trivial⟩
      labels := trivial
      bounds := trivial
      aliases := trivial
      gots := ⟨rfl, trivial⟩ }

theorem upWin (h : UpPre m₀) {p r : Nat} {d : BitVec 64} {t : Nat} {W : List (Nat × Nat × Nat)}
    (hW : W.all (fun a => (a.1 == 0 && Nat.ble a.2.2 400) || (a.1 == 1 && Nat.ble a.2.2 344)) = true)
    (q : BitVec 64) (hq : Win (upGeo m₀ p r d t).regions W q) : UpR m₀ q := by
  obtain ⟨-, hstk, -, -, hhn, -⟩ := h
  have hB := low_noWrap hstk
  unfold NoWrap at hB hhn
  obtain ⟨a, ha, b, n', hb, h1, h2⟩ := hq
  have h3 := List.all_eq_true.mp hW a ha
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h3
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at hb <;> cases hb
  · exact .inr (by rw [inRange_iff (by omega)]; omega)
  · exact .inl (by rw [inRange_iff hhn]; omega)

theorem ofNat_toNat' {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The number of bytes the next copy takes. -/
theorem upMin_eval {e : Env} {p r : Nat} {d : BitVec 64} (hv : e.vars = uv m₀ p r d (min (136 - p) r))
    (hp : p < 136) (hr : r < 2 ^ 64) : upMinS.eval e = BitVec.ofNat 64 (min (136 - p) r) := by
  have h13 : (Sym.var 13).eval e = BitVec.ofNat 64 r := by show e.vars 13 = _; rw [hv]; rfl
  have hs : (Sym.bin .sub .W64 (.lit 136) (.var 3)).eval e = BitVec.ofNat 64 (136 - p) := by
    rw [subEval]
    show 136#64 - e.vars 3 = _
    rw [hv]
    apply BitVec.eq_of_toNat_eq
    show (136#64 - BitVec.ofNat 64 p).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat_toNat' (by omega)]; show p ≤ 136; omega),
      ofNat_toNat' (x := p) (by omega), ofNat_toNat' (x := 136 - p) (by omega)]
    rfl
  show (if (SBool.cmp .ult .W64 (.var 13) (.bin .sub .W64 (.lit 136) (.var 3))).eval e
    then (Sym.var 13).eval e else (Sym.bin .sub .W64 (.lit 136) (.var 3)).eval e) = _
  rw [ltEval, h13, hs, ofNat_toNat' hr, ofNat_toNat' (by omega)]
  by_cases h : r < 136 - p
  · rw [decide_eq_true h, ite_pos rfl, Nat.min_eq_right (by omega)]
  · rw [decide_eq_false h, ite_neg (by decide), Nat.min_eq_left (by omega)]

theorem upSum_eval {e : Env} {p r t : Nat} {d : BitVec 64} (hv : e.vars = uv m₀ p r d t) :
    (upSum (.var 15)).eval e = BitVec.ofNat 64 (t + p) := by
  unfold upSum
  rw [addEval]
  show e.vars 15 + e.vars 3 = _
  rw [hv]
  exact ofNat_step t p

/-- A state's facts in other variables. -/
theorem upRe {p r t p' r' t' : Nat} {d d' : BitVec 64} {m : MachineData} {b x q b' x' q' : Sym}
    (h : Sat (upGeo m₀ p r d t) (upHead b x q) m)
    (hb : ∀ e : Env, e.vars = uv m₀ p r d t → ∀ e' : Env, e'.vars = uv m₀ p' r' d' t' →
      b.eval e = b'.eval e' ∧ x.eval e = x'.eval e' ∧ q.eval e = q'.eval e') :
    Sat (upGeo m₀ p' r' d' t') (upHead b' x' q') m := by
  obtain ⟨h1, h2, h3⟩ := hb ((upGeo m₀ p r d t).env m 0) rfl ((upGeo m₀ p' r' d' t').env m 0) rfl
  refine satMk ⟨(h.regs .rdi _ rfl).trans h3, h.regs .rsp _ rfl, (h.regs .rbx _ rfl).trans h1,
      (h.regs .r15 _ rfl).trans h2, h.regs .r14 _ rfl, h.regs .r13 _ rfl, h.regs .rbp _ rfl, trivial⟩
    ⟨h.slots _ (.head _), fun i hi => (h.slots _ (.tail _ (.head _)) i hi).trans ?_,
      h.slots _ (.tail _ (.tail _ (.head _))), h.slots _ (.tail _ (.tail _ (.tail _ (.head _)))),
      h.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
      h.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
      h.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
      h.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
      h.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),
      trivial⟩
    ⟨h.mapped 0 _ _ rfl, h.mapped 1 _ _ rfl, h.mapped 2 _ _ rfl, trivial⟩
  dsimp only
  rw [h3]

theorem upLeft_eval {e : Env} {p r t : Nat} {d : BitVec 64} (hv : e.vars = uv m₀ p r d t)
    (ht : t ≤ r) (hr : r < 2 ^ 64) : upLeft.eval e = BitVec.ofNat 64 (r - t) := by
  unfold upLeft
  rw [subEval]
  show e.vars 13 - e.vars 15 = _
  rw [hv]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 r - BitVec.ofNat 64 t).toNat = _
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat_toNat' (by omega), ofNat_toNat' hr]; exact ht),
    ofNat_toNat' hr, ofNat_toNat' (by omega), ofNat_toNat' (by omega)]

omit [Host] in
/-- A word is given by its bytes. -/
theorem wordOf {m : MachineData} {a v : BitVec 64}
    (h : ∀ i < 8, m.dmem.get? (a + BitVec.ofNat 64 i) = some (byteOf v i)) : wordAt m a = v := by
  unfold wordAt
  rw [loadInt_of_get? m.dmem a 8 (byteOf v) h]
  have := ofBytes_byteOf v 0 8
  simp only [Nat.zero_add] at this
  rw [this]
  show BitVec.ofInt 64 ((v.toNat / 2 ^ (8 * 0) % 2 ^ (8 * 8) : Nat) : Int) = v
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have := v.isLt
  omega

omit [Host] in
theorem posOfSlot {m : MachineData} {h v : BitVec 64}
    (hs : ∀ i < 8, m.dmem.get? (h + BitVec.ofNat 64 (336 + i)) = some (byteOf v i)) :
    posOf m h = v.toNat := by
  unfold posOf
  rw [wordOf fun i hi => by rw [addr_add]; exact hs i hi]

section Loop
variable {C : Int64 → Prop}

/-- The state after `update`: the return, with the position `p` in the hasher. -/
abbrev UpEnd (m₀ : MachineData) (p : Nat) (st : MachineState) : Prop :=
  Done (UpR m₀) m₀ st ∧ posOf st.data (reg m₀ .rdi) = p

/-- The loop's tail: the return when nothing is left, the head otherwise. -/
theorem upTurn (hp : Placed Common.Update.code k) (hpre : UpPre m₀)
    (hC : ∀ pc, At Common.Update.code k pc → C pc) {p r t p' : Nat} {d : BitVec 64} {q : Sym}
    (hck : check upSh upW (upTail q) ((Common.Update.code.drop 16).take (21 - 16))
      (upHead upLeft (.bin .add .W64 (.var 15) (.var 14)) q) =
      some (.cond (.cmp .eq .W64 (.bin .and .W64 upLeft upLeft) (.lit 0)) ".LUpdate_6", 4))
    (hz : check upSh upW (upLast q) ((Common.Update.code.drop 95).take (105 - 95)) (upOut' q) =
      some (.ret (.var 11), 9)) (hp' : p' < 136)
    (hq : ∀ e : Env, e.vars = uv m₀ p r d t → q.eval e = BitVec.ofNat 64 p')
    (ht : t ≤ r) (hr : r < 2 ^ 64) {m : MachineData} (hm : Sat (upGeo m₀ p r d t) (upTail q) m)
    (h0 : Fr m₀ (UpR m₀) m) :
    (r = t → Run (In C m₀ (UpR m₀)) (UpEnd m₀ p') 13 ⟨m, Host.addrOf (k + 16)⟩) ∧
    (t < r → Run (In C m₀ (UpR m₀)) (fun st =>
      (Sat (upGeo m₀ p' (r - t) (d + BitVec.ofNat 64 t) 0) (upHead (.var 13) (.var 14) (.var 3))
        st.data ∧ Fr m₀ (UpR m₀) st.data) ∧ st.pc = Host.addrOf (k + 21)) 4
      ⟨m, Host.addrOf (k + 16)⟩) := by
  have run := segF (i := 16) (j := 21) (C := C) 0 (upOk hpre p r d t) hp (by decide +kernel) hck hm h0
    nofun hC (upWin hpre (by decide))
  constructor
  · intro he
    refine run.seq 9 (fun st h => ?_) rfl
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, pc⟩ := st
    simp only [PcOk] at h3
    rw [ite_pos ((zeroTest upLeft).mpr (by
      rw [upLeft_eval rfl ht hr, he, Nat.sub_self]; rfl))] at h3
    have h3 := h3.trans (hp.label (j := 95) rfl)
    subst h3
    have h4 : Sat (upGeo m₀ p r d t) (upLast q) m :=
      satMk ⟨h1.regs .rsp _ rfl, trivial⟩ ⟨h1.slots _ (.tail _ (.head _)), h1.slots _ (.tail _ (.tail _ (.head _))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.head _)))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),
        trivial⟩ ⟨h1.mapped 0 _ _ rfl, h1.mapped 1 _ _ rfl, h1.mapped 2 _ _ rfl, trivial⟩
    refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
      (segF 0 (upOk hpre p r d t) hp (by decide +kernel) hz h4 h2 nofun hC (upWin hpre (by decide)))
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h5 : Sat (Geo.mk [(lowOf m₀ 400, 408)] (mv m₀ 0) []) upOut st.data :=
      satMk ⟨h1.regs .rsp _ rfl, h1.regs .rbx _ rfl, h1.regs .rbp _ rfl, h1.regs .r12 _ rfl,
        h1.regs .r13 _ rfl, h1.regs .r14 _ rfl, h1.regs .r15 _ rfl, trivial⟩ trivial
        ⟨h1.mapped 0 _ _ rfl, trivial⟩
    refine ⟨?_, (posOfSlot (h1.slots _ (.head _))).trans (by
      rw [hq _ rfl]; exact ofNat_toNat' (by omega))⟩
    exact doneOf (G := ⟨[(lowOf m₀ 400, 408)], mv m₀ 0, []⟩) (o := 408) (i := 0) (i' := 0)
      (e := (Geo.mk [(lowOf m₀ 400, 408)] (mv m₀ 0) []).env m 0) (next := 0) rfl (low_add m₀ 400 8)
      rfl h5 h2 h3
  · intro hlt
    refine Run.mono (fun _ h => h) (fun st h => ?_) _ _ run
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [PcOk] at h3
    rw [ite_neg fun h => by
      have := (zeroTest upLeft).mp h
      rw [upLeft_eval rfl ht hr, ofNat_toNat' (by omega)] at this
      omega] at h3
    refine ⟨⟨upRe h1 fun e he e' he' => ⟨?_, ?_, ?_⟩, h2⟩, h3⟩
    · rw [upLeft_eval he ht hr]
      show _ = e'.vars 13
      rw [he']; rfl
    · rw [addEval]
      show e.vars 15 + e.vars 14 = e'.vars 14
      rw [he, he', BitVec.add_comm]; rfl
    · rw [hq e he]
      show _ = e'.vars 3
      rw [he']; rfl

theorem upLoop {kc kk : Nat} (hp : Placed Common.Update.code k) (hc : Placed Common.Memcpy.code kc)
    (ks : Nat) (hs : Placed Common.Memset.code ks)
    (hk : Placed Common.KeccakF.code kk) (hpre : UpPre m₀)
    (hC : ∀ pc, At Common.Update.code k pc → C pc) (hCc : ∀ pc, At Common.Memcpy.code kc pc → C pc)
    (hCk : ∀ pc, At Common.KeccakF.code kk pc → C pc) :
    ∀ (r p : Nat) (d : BitVec 64) (m : MachineData), p < 136 → d.toNat + r ≤ 2 ^ 64 → r < 2 ^ 64 →
      Mapped m₀.dmem d r → Apart (reg m₀ .rdi) 344 d r →
      Sat (upGeo m₀ p r d 0) (upHead (.var 13) (.var 14) (.var 3)) m → Fr m₀ (UpR m₀) m →
      Run (In C m₀ (UpR m₀)) (UpEnd m₀ ((p + r) % 136)) (upL (reg m₀ .rdi).toNat p r d.toNat)
        ⟨m, Host.addrOf (k + 21)⟩ := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro p d m hp136 hdn hr hdm hap hm h0
    obtain ⟨ec, -, ek⟩ := entries hc hs hk
    have hstk := hpre.2.1
    obtain ⟨hrm, hrn, hra⟩ := hpre.2.2.1
    have hhn := hpre.2.2.2.2.1
    have hhs := hpre.2.2.2.2.2.2.2.2.1
    have hhr := hpre.2.2.2.2.2.2.2.2.2.1
    have hB := low_toNat hstk
    have hnw := low_noWrap hstk
    unfold NoWrap at hhn hnw
    unfold Apart at hhs hhr hap hra
    obtain ⟨t, ht⟩ : ∃ t, t = min (136 - p) r := ⟨_, rfl⟩
    have ht1 : t ≤ r := by omega
    have ht2 : t + p ≤ 136 := by omega
    have hG := upOk hpre p r d t
    have hm : Sat (upGeo m₀ p r d t) (upHead (.var 13) (.var 14) (.var 3)) m :=
      upRe hm fun e he e' he' => ⟨by
          show e.vars 13 = e'.vars 13; rw [he, he']; rfl, by
          show e.vars 14 = e'.vars 14; rw [he, he']; rfl, by
          show e.vars 3 = e'.vars 3; rw [he, he']; rfl⟩
    have sum := fun m' => upSum_eval (m₀ := m₀) (e := (upGeo m₀ p r d t).env m' 0) (p := p) (r := r)
      (t := t) (d := d) rfl
    -- the bytes to copy
    refine (segF (i := 21) (j := 29) (C := C) 0 hG hp (by decide +kernel) upB hm h0 nofun hC
      (upWin hpre (by decide))).seq (upL (reg m₀ .rdi).toNat p r d.toNat - 7) (fun st h => ?_) (by
        unfold upL; split <;> omega)
    clear hm h0
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, pc⟩ := st
    have hmin : ∀ m', upMinS.eval ((upGeo m₀ p r d t).env m' 0) = BitVec.ofNat 64 t := fun m' => by
      rw [upMin_eval (m₀ := m₀) (p := p) (r := r) (d := d) (by rw [← ht]; rfl) hp136 hr, ← ht]
    have hsum : ∀ m', (upSum upMinS).eval ((upGeo m₀ p r d t).env m' 0) = BitVec.ofNat 64 (t + p) :=
      fun m' => by
        unfold upSum
        rw [addEval, hmin]
        exact ofNat_step t p
    have h3 : pc = Host.addrOf (k + 29) := by
      refine h3.trans ?_
      rw [show (SBool.cmp .ult .W64 (upSum upMinS) (.var 3)).eval ((upGeo m₀ p r d t).env _ 0) = false
        from by
          rw [ltEval, hsum, ofNat_toNat' (by omega)]
          show decide (t + p < (BitVec.ofNat 64 p).toNat) = false
          rw [ofNat_toNat' (by omega)]
          exact decide_eq_false (by omega)]
      rfl
    subst h3
    have h1 : Sat (upGeo m₀ p r d t) (upCopy (.var 15)) m :=
      satMk ⟨(h1.regs .rsi _ rfl).trans ((hsum _).trans (sum _).symm), h1.regs .rdi _ rfl,
        (h1.regs .r12 _ rfl).trans (hmin _), h1.regs .rsp _ rfl, h1.regs .rbx _ rfl,
        h1.regs .r15 _ rfl, h1.regs .r14 _ rfl, h1.regs .r13 _ rfl, h1.regs .rbp _ rfl, trivial⟩
        ⟨h1.slots _ (.head _), h1.slots _ (.tail _ (.head _)), h1.slots _ (.tail _ (.tail _ (.head _))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.head _)))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
        h1.slots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),
        trivial⟩ ⟨h1.mapped 0 _ _ rfl, h1.mapped 1 _ _ rfl, h1.mapped 2 _ _ rfl, trivial⟩
    refine (segF (i := 29) (j := 31) (C := C) 0 hG hp (by decide +kernel) upC h1 h2 nofun hC
      (upWin hpre (by decide))).seq (upL (reg m₀ .rdi).toNat p r d.toNat - 9) (fun st h => ?_) (by
        unfold upL; split <;> omega)
    clear h1 h2
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, pc⟩ := st
    have h3 : pc = Host.addrOf (k + 31) := by
      refine h3.trans ?_
      rw [show (SBool.not (.cmp .ult .W64 (upSum (.var 15)) (.lit 137))).eval
        ((upGeo m₀ p r d t).env _ 0) = false from by
          show (!_) = false
          rw [ltEval, sum, ofNat_toNat' (by omega), show ((Sym.lit 137).eval _).toNat = 137 from rfl,
            decide_eq_true (by omega)]
          rfl]
      rfl
    subst h3
    -- `memcpy`
    refine (segF (i := 31) (j := 35) (C := C) (Host.addrOf (k + 35)).toBitVec hG hp (by decide +kernel)
      upD h1 h2 (fun _ _ => rfl) hC (upWin hpre (by decide))).seq
      (upL (reg m₀ .rdi).toNat p r d.toNat - 13) (fun st h => ?_) (by unfold upL; split <;> omega)
    clear h1 h2
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hbuf : (reg m₀ .rdi + BitVec.ofNat 64 (200 + p)).toNat = (reg m₀ .rdi).toNat + (200 + p) :=
      toNat_add_ofNat _ _ (by omega)
    have hrdi : reg st.data .rdi = reg m₀ .rdi + BitVec.ofNat 64 (200 + p) := by
      refine (h1.regs .rdi _ rfl).trans ?_
      rw [addEval, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    refine (callCp (A' := upBack) (r := 1) (wl := 200) (hi := 336) (lo := 200 + p) (n := t)
      (d := (reg m₀ .rdi).toNat + (200 + p)) (s := d.toNat) ec hG h3 h1 h2 rfl (by omega)
      (h1.regs .rsp _ rfl) ((congrArg BitVec.toNat hrdi).trans hbuf)
      (congrArg BitVec.toNat (h1.regs .rsi _ rfl))
      ((congrArg BitVec.toNat (h1.regs .rdx _ rfl)).trans (ofNat_toNat' (by omega))) rfl rfl
      (by omega) (by omega) (by omega)
      (by
        rw [show reg st.data .rsi = d from h1.regs .rsi _ rfl]
        exact fun i hi => h2.kept _ (hdm i (by omega)))
      (by omega) (by omega) (by omega) (upWin hpre (by decide)) hCc (by decide +kernel)).seq
      (upL (reg m₀ .rdi).toNat p r d.toNat - 13 -
        cpCost ((reg m₀ .rdi).toNat + (200 + p)) d.toNat t) (fun st h => ?_) ?_
    rotate_left
    · unfold upL
      split
      · rw [show t = r from by omega, ← Nat.add_assoc]; omega
      · rw [show t = 136 - p from by omega, ← Nat.add_assoc]; omega
    clear h1 h2 h3 hrdi
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, pc⟩ := st
    cases h3
    have run := segF (i := 35) (j := 40) (C := C) 0 hG hp (by decide +kernel) upE h1 h2 nofun hC
      (upWin hpre (by decide))
    clear h1 h2
    have cond : ∀ m', (SBool.not (.cmp .eq .W64 (upSum (.var 15)) (.lit 136))).eval
        ((upGeo m₀ p r d t).env m' 0) = !decide (t + p = 136) := fun m' => by
      show (!_) = _
      rw [eqEval, sum, ofNat_toNat' (by omega)]
      rfl
    by_cases hf : t + p = 136
    · -- a full block
      have htp : t = 136 - p := by omega
      refine run.seq (6060 + if r = t then 13 else
        4 + upL (reg m₀ .rdi).toNat 0 (r - t) (d + BitVec.ofNat 64 t).toNat) (fun st h => ?_) ?_
      · obtain ⟨⟨h1, h2⟩, h3⟩ := h
        obtain ⟨m, pc⟩ := st
        simp only [PcOk] at h3
        rw [cond, decide_eq_true hf] at h3
        have h3 : pc = Host.addrOf (k + 40) := h3
        subst h3
        refine (segF (i := 40) (j := 92) (C := C) (Host.addrOf (k + 92)).toBitVec hG hp
          (by decide +kernel) upF h1 h2 (fun _ _ => rfl) hC (upWin hpre (by decide))).seq
          (6005 + (3 + if r = t then 13 else
            4 + upL (reg m₀ .rdi).toNat 0 (r - t) (d + BitVec.ofNat 64 t).toNat)) (fun st h => ?_)
          (by omega)
        clear h1 h2
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        refine (callKf (A' := upKf') (r := 1) (lo := 0) ek hG h3 h1 h2 rfl (by omega)
          (h1.regs .rsp _ rfl) rfl (h1.regs .rdi _ rfl) (by omega) (by omega) hrm hrn
          (by unfold Apart; omega) (by omega) (upWin hpre (by decide)) hCk (by decide +kernel)).seq _
          (fun st h => ?_) rfl
        clear h1 h2 h3
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        obtain ⟨m, pc⟩ := st
        cases h3
        refine (segF (i := 92) (j := 95) (C := C) 0 hG hp (by decide +kernel) upG h1 h2 nofun hC
          (upWin hpre (by decide))).seq _ (fun st h => ?_) rfl
        clear h1 h2
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        obtain ⟨m, pc⟩ := st
        have h3 := h3.trans (hp.label (j := 16) rfl)
        subst h3
        have turn := upTurn hp hpre hC (p' := 0) upH0 upZ0 (by decide) (fun e he => rfl) ht1 hr h1 h2
        by_cases hrt : r = t
        · rw [ite_pos hrt]
          rw [show (p + r) % 136 = 0 from by omega]
          exact turn.1 hrt
        · rw [ite_neg hrt]
          refine (turn.2 (by omega)).seq _ (fun st h => ?_) rfl
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          obtain ⟨m, pc⟩ := st
          cases h3
          have hd' : (d + BitVec.ofNat 64 t).toNat = d.toNat + t := toNat_add_ofNat _ _ (by omega)
          rw [show (p + r) % 136 = (0 + (r - t)) % 136 from by omega]
          refine ih (r - t) (by omega) 0 (d + BitVec.ofNat 64 t) m (by omega) (by omega) (by omega)
            (fun i hi => by rw [addr_add]; exact hdm _ (by omega)) ?_ h1 h2
          unfold Apart
          omega
      · by_cases hrt : r = t
        · rw [ite_pos hrt]
          unfold upL
          rw [ite_neg (by omega), show p + r = 136 from by omega, show t = 136 - p from htp,
            show (reg m₀ .rdi).toNat + (200 + p) = (reg m₀ .rdi).toNat + 200 + p from by omega]
          simp only [Nat.sub_self, Nat.zero_div, Nat.zero_mul, Nat.mod_self, ite_true]
          omega
        · rw [ite_neg hrt, show (d + BitVec.ofNat 64 t).toNat = d.toNat + t from
            toNat_add_ofNat _ _ (by omega), upStep (p := p) (by omega),
            show p + r - 136 = r - t from by omega, ← htp,
            show (reg m₀ .rdi).toNat + (200 + p) = (reg m₀ .rdi).toNat + 200 + p from by omega]
          omega
    · -- the last bytes
      have hrt : r = t := by omega
      refine run.seq 13 (fun st h => ?_) ?_
      · obtain ⟨⟨h1, h2⟩, h3⟩ := h
        obtain ⟨m, pc⟩ := st
        simp only [PcOk] at h3
        rw [cond, decide_eq_false hf] at h3
        have h3 := h3.trans (hp.label (j := 16) rfl)
        subst h3
        rw [show (p + r) % 136 = t + p from by omega]
        exact (upTurn hp hpre hC upH1 upZ1 (by omega) (fun e he => upSum_eval he) ht1 hr h1 h2).1 hrt
      · unfold upL
        rw [ite_pos (by omega), show t = r from hrt.symm, ← Nat.add_assoc]
        omega

end Loop

/-- The steps of `Hasher::update`. -/
def upCost (h p n d : Nat) : Nat := 14 + upL h p n d

theorem upExact {kc ks kk : Nat} (hp : Placed Common.Update.code k)
    (hc : Placed Common.Memcpy.code kc) (hs : Placed Common.Memset.code ks)
    (hk : Placed Common.KeccakF.code kk) :
    ExactP (Host.addrOf k) (AtL [(Common.Update.code, k), (Common.Memcpy.code, kc),
      (Common.KeccakF.code, kk)]) UpPre UpR
      (fun m => upCost (reg m .rdi).toNat (posOf m (reg m .rdi)) (reg m .rdx).toNat
        (reg m .rsi).toNat)
      (fun m m' => posOf m' (reg m .rdi) = (posOf m (reg m .rdi) + (reg m .rdx).toNat) % 136) := by
  intro m₀ hpre
  have c0 : ∀ pc, At Common.Update.code k pc → AtL [(Common.Update.code, k),
      (Common.Memcpy.code, kc), (Common.KeccakF.code, kk)] pc := fun pc h => ⟨_, .head _, h⟩
  have ⟨hn, hstk, hrc, hhm, hhn, hdm, hdn, hap, hhs, hhr, hgot⟩ := hpre
  obtain ⟨gc1, -⟩ := hgot.1 "memcpy" (.head _)
  have hs0 : Sat (upGeo m₀ (posOf m₀ (reg m₀ .rdi)) (reg m₀ .rdx).toNat (reg m₀ .rsi) 0) upIn m₀ :=
    satMk ⟨(BitVec.add_zero _).symm, rfl, by
        show _ = BitVec.ofNat 64 (reg m₀ .rdx).toNat
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], by
        have := low_add m₀ 400 0
        rw [BitVec.add_zero] at this
        exact this.symm, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨fun i hi => lowRet hstk i hi, fun i hi => gotWord gc1 i hi, fun i hi => posSlot hhm i hi,
        trivial⟩
      ⟨hstk.2.2, hhm, gotMapped gc1, trivial⟩
  refine (segF (i := 0) (j := 15) 0 (upOk hpre _ _ _ _) hp (by decide +kernel) upA hs0 (Fr.refl m₀ _)
    nofun c0 (upWin hpre (by decide))).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := h3.trans (hp.label (j := 21) rfl)
  subst h3
  exact upLoop hp hc ks hs hk hpre c0 (fun pc h => ⟨_, .tail _ (.head _), h⟩)
    (fun pc h => ⟨_, .tail _ (.tail _ (.head _)), h⟩) _ _ _ m hn hdn (reg m₀ .rdx).isLt hdm hap h1 h2

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym

/-! ## `tree_fold` -/

abbrev tfCode : List Directive := Sphincs.TreeFold.code

/-- The entry's registers, the leaf index `b` and the level `i`. -/
def tv (m : MachineData) (i : Nat) (b : BitVec 64) : Nat → BitVec 64
  | 12 => reg m .r8 | 13 => reg m .r9 | 14 => b | 15 => BitVec.ofNat 64 i | j => mv m 0 j

def tfSaved : List Write :=
  [⟨0, 1216, 8, .var 5⟩, ⟨0, 1224, 8, .var 7⟩, ⟨0, 1232, 8, .var 8⟩, ⟨0, 1240, 8, .var 9⟩,
    ⟨0, 1248, 8, .var 10⟩, ⟨0, 1256, 8, .var 6⟩, ⟨0, 1264, 8, .var 11⟩]
def tfSlots : List Write :=
  ⟨1, 0, 8, .label "memset"⟩ :: ⟨3, 0, 8, .label "memcpy"⟩ :: ⟨0, 736, 8, .var 0⟩ ::
    ⟨0, 744, 8, .var 1⟩ :: ⟨0, 752, 8, .var 13⟩ :: tfSaved
/-- The hasher's position. -/
def tfPos (p : Nat) : Write := ⟨0, 1208, 8, .lit p⟩

def tfSh0 : Shape :=
  { sizes := [1272, 8, 24, 8, 20], ro := [1, 2, 3, 4], gots := [("memset", 1), ("memcpy", 3)] }
def tfSh : Shape :=
  { sizes := [1272, 8, 20, 8], ro := [1, 2, 3], gots := [("memset", 1), ("memcpy", 3)] }
def tfSh' : Shape := { sizes := [1272, 20] }

def tfIn : Abs :=
  ⟨(.rdi, .var 0) :: (.rsi, .var 1) :: (.rdx, .ptr 2 0) :: (.rcx, .ptr 4 0) :: (.r8, .var 12) ::
    (.r9, .var 13) :: (.rsp, .ptr 0 1264) :: keep.tail,
    [⟨0, 1264, 8, .var 11⟩, ⟨1, 0, 8, .label "memset"⟩, ⟨3, 0, 8, .label "memcpy"⟩]⟩
def tfRegs (o : Int) (i : Sym) (d : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 o), (.rbp, .ptr 0 872), (.r13, i), (.r14, .ptr 0 780), (.r15, d)]
def tfNext : Sym := .bin .add .W64 (.var 15) (.lit 1)
def tfStart : Abs := ⟨tfRegs 680 (.lit 0) (.var 12), tfSlots⟩
def tfHead : Abs := ⟨(.rbx, .var 14) :: tfRegs 680 (.var 15) (.ptr 2 0), tfSlots⟩
def tfBit : SBool :=
  .cmp .eq .W32 (.bin .and .W32 (.bin .shl .W64 (.lit 1) (.un .trunc .W32 (.var 15))) (.var 14)) (.lit 0)
def tfSel (l r : Sym) : Abs :=
  ⟨(.rax, l) :: (.rcx, r) :: (.rdx, .ptr 0 832) :: tfHead.regs, tfSlots⟩
def tfM : List (Reg64 × Sym) := (.rbx, .var 14) :: tfRegs 680 tfNext (.ptr 2 0)
def tfC : List (Reg64 × Sym) := (.rbx, .var 14) :: tfRegs 672 tfNext (.ptr 2 0)
def tfW : List (Nat × Nat × Nat) := [(0, 0, 1264)]

theorem tfA : check tfSh0 tfW tfIn ((tfCode.drop 0).take (27 - 0)) tfStart = some (.fall, 26) := by
  decide +kernel
theorem tfB : check tfSh tfW tfHead ((tfCode.drop 27).take (43 - 27))
    (tfSel (.ite tfBit (.ptr 2 0) (.ptr 0 832)) (.ite tfBit (.ptr 0 832) (.ptr 2 0))) =
    some (.fall, 15) := by decide +kernel
theorem tfC0 : check tfSh tfW (tfSel (.ptr 2 0) (.ptr 0 832)) ((tfCode.drop 43).take (74 - 43))
    ⟨(.rdi, .ptr 0 872) :: (.rsi, .lit 0) :: (.rdx, .lit 344) :: tfC, tfSlots⟩ =
    some (.call "memset", 31) := by decide +kernel
theorem tfC1 : check tfSh tfW (tfSel (.ptr 0 832) (.ptr 2 0)) ((tfCode.drop 43).take (74 - 43))
    ⟨(.rdi, .ptr 0 872) :: (.rsi, .lit 0) :: (.rdx, .lit 344) :: tfC, tfSlots⟩ =
    some (.call "memset", 31) := by decide +kernel
theorem tfD : check tfSh tfW ⟨tfM, tfPos 0 :: tfSlots⟩ ((tfCode.drop 74).take (78 - 74))
    ⟨(.rdi, .ptr 0 872) :: (.rsi, .var 1) :: (.rdx, .lit 20) :: tfC, tfPos 0 :: tfSlots⟩ =
    some (.call Common.Update.entryLabel, 4) := by decide +kernel
theorem tfE : check tfSh tfW ⟨tfM, tfPos 20 :: tfSlots⟩ ((tfCode.drop 78).take (82 - 78))
    ⟨(.rdi, .ptr 0 872) :: (.rsi, .ptr 0 714) :: (.rdx, .lit 22) :: tfC, tfPos 20 :: tfSlots⟩ =
    some (.call Common.Update.entryLabel, 4) := by decide +kernel
theorem tfF : check tfSh tfW ⟨tfM, tfPos 42 :: tfSlots⟩ ((tfCode.drop 82).take (86 - 82))
    ⟨(.rdi, .ptr 0 872) :: (.rsi, .ptr 0 760) :: (.rdx, .lit 40) :: tfC, tfPos 42 :: tfSlots⟩ =
    some (.call Common.Update.entryLabel, 4) := by decide +kernel
theorem tfG : check tfSh tfW ⟨tfM, tfPos 82 :: tfSlots⟩ ((tfCode.drop 86).take (89 - 86))
    ⟨(.rdi, .ptr 0 800) :: (.rsi, .ptr 0 872) :: tfC, tfPos 82 :: tfSlots⟩ =
    some (.call Common.Finalize.entryLabel, 3) := by decide +kernel
theorem tfH : check tfSh tfW ⟨tfM, tfSlots⟩ ((tfCode.drop 89).take (98 - 89))
    ⟨(.rbx, .var 14) :: tfRegs 680 tfNext (.ptr 2 20), tfSlots⟩ =
    some (.cond (.not (.cmp .eq .W64 (.var 13) tfNext)) ".LTreeFold_1", 9) := by decide +kernel
def tfEnd : Abs := ⟨[(.rsp, .ptr 0 680)], ⟨0, 736, 8, .ptr 1 0⟩ :: tfSaved⟩
def tfOut : Abs := ⟨(.rsp, .ptr 0 1272) :: keep.tail, []⟩
theorem tfZ : check tfSh' [(1, 0, 20)] tfEnd ((tfCode.drop 98).take (113 - 98)) tfOut =
    some (.ret (.var 11), 15) := by decide +kernel

/-- The steps of one level: `B` the lowest address of the stack, `s` the seed's. -/
def tfLevel (B s : Nat) : Nat :=
  15 + (31 + (stCost (B + 872) 344 + (4 + (upCost (B + 872) 0 20 s + (4 + (upCost (B + 872) 20 22 (B + 714) +
    (4 + (upCost (B + 872) 42 40 (B + 760) + (3 + (fiCost (B + 296) (B + 872) 82 + 9))))))))))

theorem tfLevel_eq (B s : Nat) : tfLevel B s = if 8 ∣ B then 7562 else 10114 := by
  have c20 : ∀ a d, cpCost a d 20 = 113 := fun a d => by unfold cpCost; rw [ite_neg (by decide), ite_neg (by omega)]
  have c22 : ∀ a d, cpCost a d 22 = 123 := fun a d => by unfold cpCost; rw [ite_neg (by decide), ite_neg (by omega)]
  have c40 : cpCost (B + 872 + 200 + 42) (B + 760) 40 = 213 := by
    unfold cpCost; rw [ite_neg (by decide), ite_neg (by omega)]
  have c82 : ∀ a d, cpCost a d 82 = 423 := fun a d => by unfold cpCost; rw [ite_neg (by decide), ite_neg (by omega)]
  have s : ∀ a n, n ≠ 0 → 8 ∣ n → (8 ∣ a ↔ 8 ∣ B) →
      stCost a n = if 8 ∣ B then 13 + 4 * (n / 8) else 11 + 4 * n := fun a n hn h8 ha => by
    unfold stCost
    rw [ite_neg hn]
    simp only [h8, ha, and_true]
  have c : cpCost (B + 296 + 144) (B + 872) 200 = if 8 ∣ B then 137 else 1013 := by
    unfold cpCost
    rw [ite_neg (show ¬ 200 = 0 by decide)]
    have : (8 ∣ B + 296 + 144 ∧ 8 ∣ B + 872 ∧ 8 ∣ 200) ↔ 8 ∣ B := by omega
    simp only [this]
  unfold tfLevel upCost upL fiCost
  rw [ite_pos (by decide), ite_pos (by decide), ite_pos (by decide), c20, c22, c40, c82, c,
    s _ _ (by decide) (by decide) (by omega), s _ _ (by decide) (by decide) (by omega)]
  by_cases h : 8 ∣ B
  · simp only [ite_pos h]
  · simp only [ite_neg h]

end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host] {k : Nat} {m₀ : MachineData} {G : Geo} {Sh : Shape} {A A' : Abs}

omit [Host] in
theorem bytesAtWord {m : MachineData} {a x : BitVec 64}
    (h : ∀ i < 8, m.dmem.get? (a + BitVec.ofNat 64 (0 + i)) = some (byteOf x i)) :
    BytesAt m.dmem a (Int.toBytes 8 x.toInt) := by
  intro i hi
  have h8 : i < 8 := by rw [Int.toBytes_length] at hi; exact hi
  rw [← List.getElem?_eq_getElem hi, toBytes_byteOf, List.getElem?_map, List.getElem?_range h8]
  have := h i h8
  rw [Nat.zero_add] at this
  exact this

theorem Sat.add {w : Write} {S : List Write} {L : List (Reg64 × Sym)} {m : MachineData}
    (h : Sat G ⟨L, S⟩ m) (hw : ∀ i < w.n, m.dmem.get? (G.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (G.env m 0)) i)) : Sat G ⟨L, w :: S⟩ m where
  regs := h.regs
  slots u hu := by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hw
    · exact h.slots u hu
  mapped := h.mapped

/-- A call of `Hasher::update` on the hasher at `lo` in the frame at `B`. -/
theorem callUp {C C' : Int64 → Prop} (z : Nat)
    (eu : ExactP (Labels.label Common.Update.entryLabel) C' UpPre UpR
      (fun m => upCost (reg m .rdi).toNat (posOf m (reg m .rdi)) (reg m .rdx).toNat (reg m .rsi).toNat)
      (fun m m' => posOf m' (reg m .rdi) = (posOf m (reg m .rdi) + (reg m .rdx).toNat) % 136))
    (hG : G.Ok Sh) {next : Int64} {e : Env} {st : MachineState} {R : BitVec 64 → Prop}
    (hpc : PcOk e (.call Common.Update.entryLabel) next st) (hm : Sat G A st.data)
    (h0 : Fr m₀ R st.data)
    {B : BitVec 64} {N lo n p : Nat} {d : BitVec 64} (h0B : G.regions[0]? = some (B, N))
    (hz : 400 ≤ z) (hlo : z + 8 ≤ lo) (hN : lo + 344 ≤ N)
    (hsp : rspOf st.data = B + BitVec.ofNat 64 z)
    (rd : reg st.data .rdi = B + BitVec.ofNat 64 lo) (rs : reg st.data .rsi = d)
    (rn : (reg st.data .rdx).toNat = n) (hp : posOf st.data (B + BitVec.ofNat 64 lo) = p)
    (hp' : p < 136) (hsm : Mapped st.data.dmem d n) (hsn : NoWrap d n)
    (hds : B.toNat + lo + 344 ≤ d.toNat ∨ d.toNat + n ≤ B.toNat + lo)
    (hrm : Mapped m₀.dmem rcAt 192) (hrn : NoWrap rcAt 192) (hrB : Apart rcAt 192 B N)
    (hg : BytesAt st.data.dmem (gotAddr "memcpy") (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt))
    (hgn : NoWrap (gotAddr "memcpy") 8) (hgB : Apart (gotAddr "memcpy") 8 B N)
    (hR : ∀ q, Win G.regions [(0, z - 400, z), (0, lo, lo + 344)] q → R q) (hC : ∀ pc, C' pc → C pc)
    (hc : (survive [(0, z - 400, z), (0, lo, lo + 344)] A A' &&
      winOk Sh [(0, z - 400, z), (0, lo, lo + 344)] && slotsIn Sh A) = true) :
    Run (In C m₀ R) (fun st' => ((Sat G A' st'.data ∧ Fr m₀ R st'.data) ∧ st'.pc = next) ∧
      posOf st'.data (B + BitVec.ofNat 64 lo) = (p + n) % 136) (upCost (B.toNat + lo) p n d.toNat) st := by
  have hnw := hG.noWrap 0 B N h0B
  have tz : (B + BitVec.ofNat 64 (z - 400)).toNat = B.toNat + (z - 400) :=
    toNat_add_ofNat _ _ (by omega)
  have tl : (B + BitVec.ofNat 64 lo).toNat = B.toNat + lo := toNat_add_ofNat _ _ (by omega)
  obtain ⟨sl, sk⟩ := spAt (n := 400) (r := z - 400) hnw (hm.mapped 0 B N h0B)
    (by rw [hsp, show z - 400 + 400 = z from by omega]) (by omega)
  unfold Apart at hrB hgB
  unfold NoWrap at hsn
  have hcost : upCost (reg st.data .rdi).toNat (posOf st.data (reg st.data .rdi))
      (reg st.data .rdx).toNat (reg st.data .rsi).toNat = upCost (B.toNat + lo) p n d.toNat := by
    simp only [rd, rs, rn, hp, tl]
  refine Run.cast hcost (Run.mono (fun _ h => h) (fun st' h => ?_) _ _
    (callP eu hG hpc hm h0 ?_ ?_ hR hC hc))
  · refine ⟨h.1, ?_⟩
    have := h.2
    rw [rd, rn, hp] at this
    exact this
  · refine ⟨by rw [rd, hp]; exact hp', sk, ⟨fun i hi => h0.kept _ (hrm i hi), hrn, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, .cons nofun .nil⟩
    · unfold Apart; rw [sl, tz]; omega
    · rw [rd]; exact mappedSub (hm.mapped 0 B N h0B) hN
    · unfold NoWrap; rw [rd, tl]; omega
    · rw [rs, rn]; exact hsm
    · unfold NoWrap; rw [rs, rn]; exact hsn
    · unfold Apart; rw [rd, rs, rn, tl]; exact hds
    · unfold Apart; rw [rd, tl, sl, tz]; omega
    · unfold Apart; rw [rd, tl]; omega
    · intro l hl
      cases List.mem_singleton.mp hl
      refine ⟨hg, hgn, ?_, fun a ha => ?_⟩
      · show Apart _ _ (lowOf st.data 400) _
        unfold Apart; rw [sl, tz]; omega
      · cases List.mem_singleton.mp ha
        unfold Apart; dsimp only; rw [rd, tl]; omega
  · rintro q (hq | hq)
    · rw [rd] at hq
      exact inWin h0B (.tail _ (.head _)) (by rw [tl]; omega) (by rw [tl]; omega) (by rw [tl]; omega) hq
    · rw [sl] at hq
      exact inWin h0B (.head _) (by rw [tz]; omega) (by rw [tz]; omega) (by rw [tz]; omega) hq

/-- A call of `Hasher::finalize` with RSP 672 bytes into the frame at `B`. -/
theorem callFi {C C' : Int64 → Prop}
    (ef : Exact (Labels.label Common.Finalize.entryLabel) C' FiPre FiR
      (fun m => fiCost ((rspOf m).toNat - 376) (reg m .rsi).toNat (posOf m (reg m .rsi))))
    (hG : G.Ok Sh) {next : Int64} {e : Env} {st : MachineState} {R : BitVec 64 → Prop}
    (hpc : PcOk e (.call Common.Finalize.entryLabel) next st) (hm : Sat G A st.data)
    (h0 : Fr m₀ R st.data)
    {B : BitVec 64} {N lo o p : Nat} (h0B : G.regions[0]? = some (B, N))
    (ho : 680 ≤ o) (hoN : o + 32 ≤ N) (hlo : 680 ≤ lo) (hN : lo + 344 ≤ N)
    (hsp : rspOf st.data = B + BitVec.ofNat 64 672)
    (rd : reg st.data .rdi = B + BitVec.ofNat 64 o) (rs : reg st.data .rsi = B + BitVec.ofNat 64 lo)
    (hp : posOf st.data (B + BitVec.ofNat 64 lo) = p) (hp' : p < 136)
    (hrm : Mapped m₀.dmem rcAt 192) (hrn : NoWrap rcAt 192) (hrB : Apart rcAt 192 B N)
    (hgot : ∀ l ∈ ["memcpy", "memset"],
      BytesAt st.data.dmem (gotAddr l) (Int.toBytes 8 (Labels.label l).toBitVec.toInt) ∧
        NoWrap (gotAddr l) 8 ∧ Apart (gotAddr l) 8 B N)
    (hgg : ["memcpy", "memset"].Pairwise fun l l' => Apart (gotAddr l) 8 (gotAddr l') 8)
    (hR : ∀ q, Win G.regions [(0, 0, 672), (0, o, o + 32)] q → R q) (hC : ∀ pc, C' pc → C pc)
    (hc : (survive [(0, 0, 672), (0, o, o + 32)] A A' &&
      winOk Sh [(0, 0, 672), (0, o, o + 32)] && slotsIn Sh A) = true) :
    Run (In C m₀ R) (fun st' => (Sat G A' st'.data ∧ Fr m₀ R st'.data) ∧ st'.pc = next)
      (fiCost (B.toNat + 296) (B.toNat + lo) p) st := by
  have hnw := hG.noWrap 0 B N h0B
  have to' : (B + BitVec.ofNat 64 o).toNat = B.toNat + o := toNat_add_ofNat _ _ (by omega)
  have tl : (B + BitVec.ofNat 64 lo).toNat = B.toNat + lo := toNat_add_ofNat _ _ (by omega)
  have ts : (rspOf st.data).toNat = B.toNat + 672 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  obtain ⟨sl, sk⟩ := spAt (n := 672) (r := 0) hnw (hm.mapped 0 B N h0B) hsp (by omega)
  have sl : lowOf st.data 672 = B := sl.trans (BitVec.add_zero _)
  unfold Apart at hrB
  refine Run.cast (by rw [rs, hp, tl, ts, show B.toNat + 672 - 376 = B.toNat + 296 from by omega])
    (callF ef hG hpc hm h0 ?_ ?_ hR hC hc)
  · refine ⟨by rw [rs, hp]; exact hp', sk, ⟨fun i hi => h0.kept _ (hrm i hi), hrn, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, ?_, fun l hl => ?_, hgg⟩
    · unfold Apart; rw [sl]; omega
    · rw [rs]; exact mappedSub (hm.mapped 0 B N h0B) hN
    · unfold NoWrap; rw [rs, tl]; omega
    · rw [rd]; exact mappedSub (hm.mapped 0 B N h0B) hoN
    · unfold NoWrap; rw [rd, to']; omega
    · unfold Apart; rw [rs, tl, sl]; omega
    · unfold Apart; rw [rd, to', sl]; omega
    · obtain ⟨g1, g2, g3⟩ := hgot l hl
      refine ⟨g1, g2, ?_, nofun⟩
      show Apart _ _ (lowOf st.data 672) _
      unfold Apart at g3 ⊢; rw [sl]; omega
  · rintro q (hq | hq)
    · rw [rd] at hq
      exact inWin h0B (.tail _ (.head _)) (by rw [to']; omega) (by rw [to']; omega)
        (by rw [to']; omega) hq
    · rw [sl] at hq
      exact inWin h0B (.head _) (by omega) (by omega) (by omega) hq

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host] {k : Nat} {m₀ : MachineData}

/-- What `tree_fold` needs. -/
def TfPre (m : MachineData) : Prop :=
  1 ≤ (reg m .r9).toNat ∧ StackOk m 1264 ∧ RcOk m 1264 ∧
    Mapped m.dmem (reg m .rdi) 20 ∧ NoWrap (reg m .rdi) 20 ∧
    Mapped m.dmem (reg m .rsi) 20 ∧ NoWrap (reg m .rsi) 20 ∧
    Mapped m.dmem (reg m .rdx) 24 ∧ NoWrap (reg m .rdx) 24 ∧
    Mapped m.dmem (reg m .rcx) 20 ∧ NoWrap (reg m .rcx) 20 ∧
    Mapped m.dmem (reg m .r8) (20 * (reg m .r9).toNat) ∧ NoWrap (reg m .r8) (20 * (reg m .r9).toNat) ∧
    Apart (reg m .rdi) 20 (lowOf m 1264) 1272 ∧ Apart (reg m .rsi) 20 (lowOf m 1264) 1272 ∧
    Apart (reg m .rdx) 24 (lowOf m 1264) 1272 ∧ Apart (reg m .rcx) 20 (lowOf m 1264) 1272 ∧
    Apart (reg m .r8) (20 * (reg m .r9).toNat) (lowOf m 1264) 1272 ∧
    GotAt m 1264 [] ["memcpy", "memset"]

def TfR (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m .rdi) 20 p ∨ InRange (lowOf m 1264) 1264 p

def tfGeo0 (m : MachineData) : Geo :=
  ⟨[(lowOf m 1264, 1272), (gotAddr "memset", 8), (reg m .rdx, 24), (gotAddr "memcpy", 8),
    (reg m .rcx, 20)], tv m 0 0, [1, 2, 3, 4]⟩
def tfGeo (m : MachineData) (i : Nat) (b : BitVec 64) : Geo :=
  ⟨[(lowOf m 1264, 1272), (gotAddr "memset", 8), (reg m .r8 + BitVec.ofNat 64 (20 * i), 20),
    (gotAddr "memcpy", 8)], tv m i b, [1, 2, 3]⟩
def tfGeo' (m : MachineData) : Geo := ⟨[(lowOf m 1264, 1272), (reg m .rdi, 20)], mv m 0, []⟩

/-- The slots of a state in another geometry with the same frame and GOT. -/
theorem tfSl {G G' : Geo} {L : List (Reg64 × Sym)} {m : MachineData} (h : Sat G ⟨L, tfSlots⟩ m)
    (h0 : G.base 0 = G'.base 0) (h1 : G.base 1 = G'.base 1) (h3 : G.base 3 = G'.base 3)
    (hv : ∀ j, j ≠ 14 → j ≠ 15 → G.vars j = G'.vars j) :
    AllOf (fun w : Write => ∀ i < w.n, m.dmem.get? (G'.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (G'.env m 0)) i)) tfSlots := by
  have key : ∀ w ∈ tfSlots, G.base w.r = G'.base w.r → w.v.eval (G.env m 0) = w.v.eval (G'.env m 0) →
      ∀ i < w.n, m.dmem.get? (G'.base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (G'.env m 0)) i) := fun w hw e1 e2 i hi => by
    rw [← e1, ← e2]; exact h.slots w hw i hi
  exact ⟨key _ (.head _) h1 rfl, key _ (.tail _ (.head _)) h3 rfl,
    key _ (.tail _ (.tail _ (.head _))) h0 (hv 0 nofun nofun),
    key _ (.tail _ (.tail _ (.tail _ (.head _)))) h0 (hv 1 nofun nofun),
    key _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) h0 (hv 13 nofun nofun),
    key _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) h0 (hv 5 nofun nofun),
    key _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) h0 (hv 7 nofun nofun),
    key _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) h0 (hv 8 nofun nofun),
    key _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) h0 (hv 9 nofun nofun),
    key _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) h0 (hv 10 nofun nofun),
    key _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) h0 (hv 6 nofun nofun),
    key _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) h0 (hv 11 nofun nofun),
    trivial⟩

theorem tfWin (h : TfPre m₀) {G : Geo} {l : List (BitVec 64 × Nat)}
    (hG : G.regions = (lowOf m₀ 1264, 1272) :: l) {W : List (Nat × Nat × Nat)}
    (hW : W.all (fun a => a.1 == 0 && Nat.ble a.2.2 1264) = true) (q : BitVec 64)
    (hq : Win G.regions W q) : TfR m₀ q := by
  have hB := low_noWrap h.2.1
  unfold NoWrap at hB
  rw [hG] at hq
  exact .inr (winLow (by omega) hW q hq)

theorem tfOk (h : TfPre m₀) {i : Nat} (hi : i < (reg m₀ .r9).toNat) (b : BitVec 64) :
    (tfGeo m₀ i b).Ok tfSh := by
  obtain ⟨-, hstk, -, -, -, -, -, -, -, -, -, -, hpn, -, -, -, -, hps, hgot⟩ := h
  obtain ⟨-, gc2, gc3, -⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨-, gs2, gs3, -⟩ := hgot.1 "memset" (.tail _ (.head _))
  unfold NoWrap at hpn
  unfold Apart at hps
  have t : (reg m₀ .r8 + BitVec.ofNat 64 (20 * i)).toNat = (reg m₀ .r8).toNat + 20 * i :=
    toNat_add_ofNat _ _ (by omega)
  exact
    { sizes := ⟨rfl, rfl, rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨low_noWrap hstk, gs2, by unfold NoWrap; dsimp only; rw [t]; omega, gc2, trivial⟩
      apart := Pw.all ⟨⟨gs3.symm, by
          show Apart (lowOf m₀ 1264) 1272 (reg m₀ .r8 + BitVec.ofNat 64 (20 * i)) 20
          unfold Apart; rw [t]; omega, gc3.symm, trivial⟩, ⟨trivial, trivial, trivial⟩,
        ⟨trivial, trivial⟩, trivial, trivial⟩
      labels := trivial
      bounds := trivial
      aliases := trivial
      gots := ⟨rfl, rfl, trivial⟩ }

section Level
variable {C : Int64 → Prop} {kc ks kk ku kf : Nat}

/-- One level: from the loop's head to its test. -/
theorem tfPass (hp : Placed tfCode k) (hc : Placed Common.Memcpy.code kc)
    (hs : Placed Common.Memset.code ks) (hk : Placed Common.KeccakF.code kk)
    (hu : Placed Common.Update.code ku) (hf : Placed Common.Finalize.code kf) (hpre : TfPre m₀)
    (hC : ∀ pc, At tfCode k pc → C pc) (hCs : ∀ pc, At Common.Memset.code ks pc → C pc)
    (hCu : ∀ pc, AtL [(Common.Update.code, ku), (Common.Memcpy.code, kc),
      (Common.KeccakF.code, kk)] pc → C pc)
    (hCf : ∀ pc, AtL [(Common.Finalize.code, kf), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc → C pc)
    {i : Nat} (hi : i < (reg m₀ .r9).toNat) (b : BitVec 64) {m : MachineData}
    (hm : Sat (tfGeo m₀ i b) tfHead m) (h0 : Fr m₀ (TfR m₀) m) :
    Run (In C m₀ (TfR m₀)) (fun st => (Sat (tfGeo m₀ i b)
        ⟨(.rbx, .var 14) :: tfRegs 680 tfNext (.ptr 2 20), tfSlots⟩ st.data ∧
        Fr m₀ (TfR m₀) st.data) ∧ PcOk ((tfGeo m₀ i b).env st.data 0)
          (.cond (.not (.cmp .eq .W64 (.var 13) tfNext)) ".LTreeFold_1") (Host.addrOf (k + 98)) st)
      (tfLevel (lowOf m₀ 1264).toNat (reg m₀ .rsi).toNat) ⟨m, Host.addrOf (k + 27)⟩ := by
  have hG := tfOk hpre hi b
  have w : ∀ {W : List (Nat × Nat × Nat)}, W.all (fun a => a.1 == 0 && Nat.ble a.2.2 1264) = true →
      ∀ q, Win (tfGeo m₀ i b).regions W q → TfR m₀ q := fun hW => tfWin hpre rfl hW
  obtain ⟨-, es, -⟩ := entries hc hs hk
  have eu := upExact hu hc hs hk
  have ef := (fiExact hf hc hs hk).entry (hf.label (j := 0) rfl).symm
  rw [show Host.addrOf ku = Labels.label Common.Update.entryLabel from
    (hu.label (j := 0) rfl).symm] at eu
  obtain ⟨hn, hstk, ⟨hrm, hrn, hra⟩, hom, hon, hsm, hsn, -, -, -, -, hpm, hpn, -, hss, -, -, -, hgot⟩ := hpre
  obtain ⟨gc1, gc2, gc3, -⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨gs1, gs2, gs3, -⟩ := hgot.1 "memset" (.tail _ (.head _))
  have hB := low_toNat hstk
  have hnw := low_noWrap hstk
  have hsn' := hsn
  unfold NoWrap at hnw hsn'
  unfold Apart at hss
  have at' : ∀ j, j ≤ 1264 → (lowOf m₀ 1264 + BitVec.ofNat 64 j).toNat = (lowOf m₀ 1264).toNat + j :=
    fun j hj => toNat_add_ofNat _ _ (by omega)
  -- the digests' order
  refine (segF (i := 27) (j := 43) (C := C) 0 hG hp (by decide +kernel) tfB hm h0 nofun hC
    (w (by decide))).seq _ (fun st h => ?_) rfl
  clear hm h0
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  have run : Run (In C m₀ (TfR m₀)) (fun st => (Sat (tfGeo m₀ i b)
      ⟨(.rdi, .ptr 0 872) :: (.rsi, .lit 0) :: (.rdx, .lit 344) :: tfC, tfSlots⟩ st.data ∧
      Fr m₀ (TfR m₀) st.data) ∧ PcOk ((tfGeo m₀ i b).env m (Host.addrOf (k + 74)).toBitVec)
        (.call "memset") (Host.addrOf (k + 74)) st) 31 ⟨m, Host.addrOf (k + 43)⟩ := by
    have rest : ∀ l r : Sym,
        (Sym.ite tfBit (.ptr 2 0) (.ptr 0 832)).eval ((tfGeo m₀ i b).env m 0) =
          l.eval ((tfGeo m₀ i b).env m 0) →
        (Sym.ite tfBit (.ptr 0 832) (.ptr 2 0)).eval ((tfGeo m₀ i b).env m 0) =
          r.eval ((tfGeo m₀ i b).env m 0) → Sat (tfGeo m₀ i b) (tfSel l r) m := fun l r hl hr =>
      satMk ⟨(h1.regs .rax _ rfl).trans hl, (h1.regs .rcx _ rfl).trans hr, h1.regs .rdx _ rfl,
          h1.regs .rbx _ rfl, h1.regs .rsp _ rfl, h1.regs .rbp _ rfl, h1.regs .r13 _ rfl,
          h1.regs .r14 _ rfl, h1.regs .r15 _ rfl, trivial⟩
        (tfSl h1 rfl rfl rfl (fun _ _ _ => rfl))
        ⟨h1.mapped 0 _ _ rfl, h1.mapped 1 _ _ rfl, h1.mapped 2 _ _ rfl, h1.mapped 3 _ _ rfl, trivial⟩
    cases hb : tfBit.eval ((tfGeo m₀ i b).env m 0) with
    | true =>
      exact segF (i := 43) (j := 74) (C := C) _ hG hp (by decide +kernel) tfC0
        (rest _ _ (by simp only [Sym.eval, hb, ite_true]) (by simp only [Sym.eval, hb, ite_true])) h2
        (fun _ _ => rfl) hC (w (by decide))
    | false =>
      exact segF (i := 43) (j := 74) (C := C) _ hG hp (by decide +kernel) tfC1
        (rest _ _ (by simp only [Sym.eval, hb, Bool.false_eq_true, ite_false])
          (by simp only [Sym.eval, hb, Bool.false_eq_true, ite_false])) h2
        (fun _ _ => rfl) hC (w (by decide))
  refine run.seq _ (fun st h => ?_) rfl
  clear run h1 h2
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  -- `memset`
  refine (callSt 672 (A' := ⟨tfM, tfSlots⟩) (B := lowOf m₀ 1264) (N := 1272) (wl := 872) (hi := 1216) (n := 344) (r := 0) (lo := 872)
    (d := (lowOf m₀ 1264).toNat + 872) es hG h3 h1 h2 rfl
    (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 872) rfl)).trans (at' 872 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 344) rfl)) rfl rfl (by omega) (by omega) (by omega)
    (by omega) (w (by decide)) hCs (by decide +kernel)).seq _ (fun st' h => ?_) rfl
  have hfill : Fill st.data 344 st'.data := by
    have := h.2
    rw [show (reg st.data .rdx).toNat = 344 from congrArg BitVec.toNat (h1.regs .rdx (.lit 344) rfl)] at this
    exact this
  have hfd : reg st.data .rdi = lowOf m₀ 1264 + BitVec.ofNat 64 872 := h1.regs .rdi (.ptr 0 872) rfl
  have hfs : reg st.data .rsi = 0 := h1.regs .rsi _ rfl
  clear h1 h2 h3
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  have h1 : Sat (tfGeo m₀ i b) ⟨tfM, tfPos 0 :: tfSlots⟩ st'.data := h1.add fun j hj => by
    have hj : j < 8 := hj
    have := hfill hfs (336 + j) (by omega)
    rw [hfd, addr_add, show 872 + (336 + j) = 1208 + j from by omega] at this
    exact this.trans (congrArg some (byteOf_zero j).symm)
  clear hfill hfd hfs
  obtain ⟨m, pc⟩ := st'
  cases h3
  -- the hasher's position, from a state's facts and back
  have getPos : ∀ {p : Nat} {L : List (Reg64 × Sym)} {m : MachineData}, p < 136 →
      Sat (tfGeo m₀ i b) ⟨L, tfPos p :: tfSlots⟩ m →
      posOf m (lowOf m₀ 1264 + BitVec.ofNat 64 872) = p := fun {p L m} hp h => by
    refine (posOfSlot (v := BitVec.ofNat 64 p) fun j hj => ?_).trans (ofNat_toNat' (by omega))
    rw [addr_add, show 872 + (336 + j) = 1208 + j from by omega]
    exact h.slots _ (.head _) j hj
  have putPos : ∀ {p : Nat} {L : List (Reg64 × Sym)} {m : MachineData},
      Sat (tfGeo m₀ i b) ⟨L, tfSlots⟩ m → posOf m (lowOf m₀ 1264 + BitVec.ofNat 64 872) = p →
      Sat (tfGeo m₀ i b) ⟨L, tfPos p :: tfSlots⟩ m := fun {p L m} h hp => h.add fun j hj => by
    have := posSlot (h := lowOf m₀ 1264 + BitVec.ofNat 64 872)
      (mappedSub (h.mapped 0 _ _ rfl) (by omega)) j hj
    rw [addr_add, hp, show 872 + (336 + j) = 1208 + j from by omega] at this
    exact this
  have gc : ∀ {p : Nat} {L : List (Reg64 × Sym)} {m : MachineData},
      Sat (tfGeo m₀ i b) ⟨L, tfPos p :: tfSlots⟩ m → BytesAt m.dmem (gotAddr "memcpy")
        (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt) := fun h =>
    bytesAtWord (h.slots _ (.tail _ (.tail _ (.head _))))
  have gs : ∀ {p : Nat} {L : List (Reg64 × Sym)} {m : MachineData},
      Sat (tfGeo m₀ i b) ⟨L, tfPos p :: tfSlots⟩ m → BytesAt m.dmem (gotAddr "memset")
        (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt) := fun h =>
    bytesAtWord (h.slots _ (.tail _ (.head _)))
  -- the seed
  refine (segF (i := 74) (j := 78) (C := C) (Host.addrOf (k + 78)).toBitVec hG hp (by decide +kernel)
    tfD h1 h2 (fun _ _ => rfl) hC (w (by decide))).seq _ (fun st h => ?_) rfl
  clear h1 h2
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callUp 672 (A' := ⟨tfM, tfSlots⟩) (lo := 872) (n := 20) (p := 0) (d := reg m₀ .rsi) eu hG h3
    h1 h2 rfl (by omega) (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 872) rfl)
    (h1.regs .rsi (.var 1) rfl) (congrArg BitVec.toNat (h1.regs .rdx (.lit 20) rfl)) (getPos (by omega) h1) (by omega)
    (fun j hj => h2.kept _ (hsm j hj)) hsn (by omega) hrm hrn hra (gc h1) gc2 gc3 (w (by decide)) hCu
    (by decide +kernel)).seq _ (fun st h => ?_) rfl
  clear h1 h2 h3
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := putPos h1 h4
  obtain ⟨m, pc⟩ := st
  cases h3
  -- the node's address
  refine (segF (i := 78) (j := 82) (C := C) (Host.addrOf (k + 82)).toBitVec hG hp (by decide +kernel)
    tfE h1 h2 (fun _ _ => rfl) hC (w (by decide))).seq _ (fun st h => ?_) rfl
  clear h1 h2 h4
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have t := at' 714 (by omega)
  refine (Run.cast (by rw [t]) (callUp 672 (A' := ⟨tfM, tfSlots⟩) (lo := 872) (n := 22) (p := 20)
    (d := lowOf m₀ 1264 + BitVec.ofNat 64 714) eu hG h3
    h1 h2 rfl (by omega) (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 872) rfl)
    (h1.regs .rsi (.ptr 0 714) rfl) (congrArg BitVec.toNat (h1.regs .rdx (.lit 22) rfl)) (getPos (by omega) h1) (by omega)
    (mappedSub (h1.mapped 0 _ _ rfl) (by omega)) (by unfold NoWrap; rw [t]; omega) (by rw [t]; omega)
    hrm hrn hra (gc h1) gc2 gc3 (w (by decide)) hCu (by decide +kernel))).seq _ (fun st h => ?_) rfl
  clear h1 h2 h3 t
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := putPos h1 h4
  obtain ⟨m, pc⟩ := st
  cases h3
  -- the two digests
  refine (segF (i := 82) (j := 86) (C := C) (Host.addrOf (k + 86)).toBitVec hG hp (by decide +kernel)
    tfF h1 h2 (fun _ _ => rfl) hC (w (by decide))).seq _ (fun st h => ?_) rfl
  clear h1 h2 h4
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have t := at' 760 (by omega)
  refine (Run.cast (by rw [t]) (callUp 672 (A' := ⟨tfM, tfSlots⟩) (lo := 872) (n := 40) (p := 42)
    (d := lowOf m₀ 1264 + BitVec.ofNat 64 760) eu hG h3
    h1 h2 rfl (by omega) (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 872) rfl)
    (h1.regs .rsi (.ptr 0 760) rfl) (congrArg BitVec.toNat (h1.regs .rdx (.lit 40) rfl)) (getPos (by omega) h1) (by omega)
    (mappedSub (h1.mapped 0 _ _ rfl) (by omega)) (by unfold NoWrap; rw [t]; omega) (by rw [t]; omega)
    hrm hrn hra (gc h1) gc2 gc3 (w (by decide)) hCu (by decide +kernel))).seq _ (fun st h => ?_) rfl
  clear h1 h2 h3 t
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := putPos h1 h4
  obtain ⟨m, pc⟩ := st
  cases h3
  -- the digest
  refine (segF (i := 86) (j := 89) (C := C) (Host.addrOf (k + 89)).toBitVec hG hp (by decide +kernel)
    tfG h1 h2 (fun _ _ => rfl) hC (w (by decide))).seq _ (fun st h => ?_) rfl
  clear h1 h2 h4
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callFi (A' := ⟨tfM, tfSlots⟩) (lo := 872) (o := 800) (p := 82) ef hG h3 h1 h2 rfl (by omega)
    (by omega) (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 800) rfl) (h1.regs .rsi (.ptr 0 872) rfl)
    (getPos (by omega) h1) (by omega) hrm hrn hra (fun l hl => ?_) hgot.2 (w (by decide)) hCf
    (by decide +kernel)).seq 9 (fun st h => ?_) rfl
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨gc h1, gc2, gc3⟩
    · cases List.mem_singleton.mp hl
      exact ⟨gs h1, gs2, gs3⟩
  clear h1 h2 h3
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  exact Run.mono (fun _ h => h) (fun st h => h) _ _
    (segF (i := 89) (j := 98) (C := C) 0 hG hp (by decide +kernel) tfH h1 h2 nofun hC (w (by decide)))

end Level
end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64 NativeRustcX64.Sym
section
variable [Host] {k : Nat} {m₀ : MachineData}

/-- The steps of `tree_fold` for a path of `h` digests; `B` is the lowest address of its stack. -/
def tfCost (B h : Nat) : Nat := 41 + (if 8 ∣ B then 7562 else 10114) * h

theorem tfOk0 (h : TfPre m₀) : (tfGeo0 m₀).Ok tfSh0 := by
  obtain ⟨-, hstk, -, -, -, -, -, -, hkn, -, hln, -, -, -, -, hks, hls, -, hgot⟩ := h
  obtain ⟨-, gc2, gc3, -⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨-, gs2, gs3, -⟩ := hgot.1 "memset" (.tail _ (.head _))
  exact
    { sizes := ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨low_noWrap hstk, gs2, hkn, gc2, hln, trivial⟩
      apart := Pw.all ⟨⟨gs3.symm, hks.symm, gc3.symm, hls.symm, trivial⟩,
        ⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩,
        trivial, trivial⟩
      labels := trivial
      bounds := trivial
      aliases := trivial
      gots := ⟨rfl, rfl, trivial⟩ }

theorem tfOk' (h : TfPre m₀) : (tfGeo' m₀).Ok tfSh' := by
  obtain ⟨-, hstk, -, -, hon, -, -, -, -, -, -, -, -, hos, -⟩ := h
  exact
    { sizes := ⟨rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨low_noWrap hstk, hon, trivial⟩
      apart := Pw.all ⟨⟨hos.symm, trivial⟩, trivial, trivial⟩
      labels := trivial
      bounds := trivial
      aliases := trivial }

section
variable {C : Int64 → Prop} {kc ks kk ku kf : Nat}

theorem tfLoop (hp : Placed tfCode k) (hc : Placed Common.Memcpy.code kc)
    (hs : Placed Common.Memset.code ks) (hk : Placed Common.KeccakF.code kk)
    (hu : Placed Common.Update.code ku) (hf : Placed Common.Finalize.code kf) (hpre : TfPre m₀)
    (hC : ∀ pc, At tfCode k pc → C pc) (hCs : ∀ pc, At Common.Memset.code ks pc → C pc)
    (hCu : ∀ pc, AtL [(Common.Update.code, ku), (Common.Memcpy.code, kc),
      (Common.KeccakF.code, kk)] pc → C pc)
    (hCf : ∀ pc, AtL [(Common.Finalize.code, kf), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc → C pc) (b : BitVec 64) :
    ∀ (r i : Nat) (m : MachineData), i + (r + 1) = (reg m₀ .r9).toNat →
      Sat (tfGeo m₀ i b) tfHead m → Fr m₀ (TfR m₀) m →
      Run (In C m₀ (TfR m₀)) (fun st => (Sat (tfGeo' m₀) tfEnd st.data ∧ Fr m₀ (TfR m₀) st.data) ∧
          st.pc = Host.addrOf (k + 98))
        (tfLevel (lowOf m₀ 1264).toNat (reg m₀ .rsi).toNat * (r + 1)) ⟨m, Host.addrOf (k + 27)⟩ := by
  have hpn := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpm := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hom := hpre.2.2.2.1
  unfold NoWrap at hpn
  have next : ∀ {i : Nat} {m : MachineData}, tfNext.eval ((tfGeo m₀ i b).env m 0) =
      BitVec.ofNat 64 (i + 1) := fun {i m} => by
    unfold tfNext
    rw [addEval]
    exact ofNat_step i 1
  have cond : ∀ {i : Nat} {m : MachineData}, i < (reg m₀ .r9).toNat →
      (SBool.not (.cmp .eq .W64 (.var 13) tfNext)).eval ((tfGeo m₀ i b).env m 0) =
        !decide ((reg m₀ .r9).toNat = i + 1) := fun {i m} hi => by
    show (!_) = _
    rw [eqEval, next, ofNat_toNat' (by omega)]
    rfl
  intro r
  induction r with
  | zero =>
    intro i m hi h1 h2
    refine Run.cast (by omega) (Run.mono (fun _ h => h) (fun st h => ?_) _ _
      (tfPass hp hc hs hk hu hf hpre hC hCs hCu hCf (by omega) b h1 h2))
    clear h1 h2
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨⟨?_, h2⟩, ?_⟩
    · have sl := h1.slots
      exact satMk ⟨h1.regs .rsp (.ptr 0 680) rfl, trivial⟩
        ⟨fun j hj => (sl ⟨0, 736, 8, .var 0⟩ (.tail _ (.tail _ (.head _))) j hj).trans (by
            show some (byteOf (reg m₀ .rdi) j) = some (byteOf (reg m₀ .rdi + 0#64) j)
            rw [BitVec.add_zero]),
          sl _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
          sl _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
          sl _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
          sl _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),
          sl _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))),
          sl _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))),
          sl _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))),
          trivial⟩
        ⟨h1.mapped 0 _ _ rfl, fun j hj => h2.kept _ (hom j hj), trivial⟩
    · simp only [PcOk] at h3
      rw [cond (by omega), decide_eq_true (by omega)] at h3
      exact h3
  | succ r ih =>
    intro i m hi h1 h2
    refine (tfPass hp hc hs hk hu hf hpre hC hCs hCu hCf (by omega) b h1 h2).seq
      (tfLevel (lowOf m₀ 1264).toNat (reg m₀ .rsi).toNat * (r + 1)) (fun st h => ?_) (by
        rw [Nat.mul_succ _ (r + 1), Nat.add_comm])
    clear h1 h2
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, pc⟩ := st
    simp only [PcOk] at h3
    rw [cond (by omega), decide_eq_false (by omega)] at h3
    have h3 := h3.trans (hp.label (j := 27) rfl)
    subst h3
    have e15 : reg m .r15 = reg m₀ .r8 + BitVec.ofNat 64 (20 * (i + 1)) + 0#64 := by
      have h := h1.regs .r15 (.ptr 2 20) rfl
      have h' : reg m .r15 = reg m₀ .r8 + BitVec.ofNat 64 (20 * i) + BitVec.ofNat 64 20 := h
      rw [h', BitVec.add_zero, addr_add, show 20 * i + 20 = 20 * (i + 1) from by omega]
    have e13 : reg m .r13 = BitVec.ofNat 64 (i + 1) := (h1.regs .r13 tfNext rfl).trans next
    have mp : Mapped m.dmem (reg m₀ .r8 + BitVec.ofNat 64 (20 * (i + 1))) 20 := fun j hj => by
      rw [addr_add]
      exact h2.kept _ (hpm _ (by omega))
    have b0 : ∀ i, (tfGeo m₀ i b).base 0 = lowOf m₀ 1264 := fun _ => rfl
    have b1 : ∀ i, (tfGeo m₀ i b).base 1 = gotAddr "memset" := fun _ => rfl
    have b3 : ∀ i, (tfGeo m₀ i b).base 3 = gotAddr "memcpy" := fun _ => rfl
    have sl := tfSl (G' := tfGeo m₀ (i + 1) b) h1 ((b0 _).trans (b0 _).symm)
      ((b1 _).trans (b1 _).symm) ((b3 _).trans (b3 _).symm) (fun j h14 h15 => by
      unfold tfGeo tv
      dsimp only
      split <;> first | rfl | exact absurd rfl h14 | exact absurd rfl h15)
    have ebx : reg m .rbx = b := h1.regs .rbx (.var 14) rfl
    have esp : reg m .rsp = lowOf m₀ 1264 + BitVec.ofInt 64 680 := h1.regs .rsp (.ptr 0 680) rfl
    have ebp : reg m .rbp = lowOf m₀ 1264 + BitVec.ofInt 64 872 := h1.regs .rbp (.ptr 0 872) rfl
    have e14 : reg m .r14 = lowOf m₀ 1264 + BitVec.ofInt 64 780 := h1.regs .r14 (.ptr 0 780) rfl
    exact ih (i + 1) m (by omega) (satMk ⟨ebx, esp, ebp, e13, e14, e15, trivial⟩ sl
      ⟨h1.mapped 0 _ _ rfl, h1.mapped 1 _ _ rfl, mp, h1.mapped 3 _ _ rfl, trivial⟩) h2

end

theorem tfExact {kc ks kk ku kf : Nat} (hp : Placed tfCode k) (hc : Placed Common.Memcpy.code kc)
    (hs : Placed Common.Memset.code ks) (hk : Placed Common.KeccakF.code kk)
    (hu : Placed Common.Update.code ku) (hf : Placed Common.Finalize.code kf) :
    Exact (Host.addrOf k) (AtL [(tfCode, k), (Common.Update.code, ku), (Common.Finalize.code, kf),
      (Common.Memcpy.code, kc), (Common.Memset.code, ks), (Common.KeccakF.code, kk)]) TfPre TfR
      (fun m => tfCost (lowOf m 1264).toNat (reg m .r9).toNat) := by
  intro m₀ hpre
  have c0 : ∀ pc, At tfCode k pc → AtL [(tfCode, k), (Common.Update.code, ku),
      (Common.Finalize.code, kf), (Common.Memcpy.code, kc), (Common.Memset.code, ks),
      (Common.KeccakF.code, kk)] pc := fun pc h => ⟨_, .head _, h⟩
  have hpre' := hpre
  obtain ⟨hn, hstk, -, hom, -, -, -, hkm, -, hlm, -, hpm, -, -, -, -, -, -, hgot⟩ := hpre'
  obtain ⟨gc1, -⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨gs1, -⟩ := hgot.1 "memset" (.tail _ (.head _))
  have hs0 : Sat (tfGeo0 m₀) tfIn m₀ :=
    satMk ⟨rfl, rfl, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, rfl, rfl, by
        have := low_add m₀ 1264 0
        rw [BitVec.add_zero] at this
        exact this.symm, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨fun i hi => lowRet hstk i hi, fun i hi => gotWord gs1 i hi, fun i hi => gotWord gc1 i hi,
        trivial⟩
      ⟨hstk.2.2, gotMapped gs1, hkm, gotMapped gc1, hlm, trivial⟩
  refine Run.cast (a := 26 + (tfLevel (lowOf m₀ 1264).toNat (reg m₀ .rsi).toNat *
    ((reg m₀ .r9).toNat - 1 + 1) + 15)) ?_ ((segF (i := 0) (j := 27) 0 (tfOk0 hpre) hp
      (by decide +kernel) tfA hs0 (Fr.refl m₀ _) nofun c0 (tfWin hpre rfl (by decide))).seq _
      (fun st h => ?_) rfl)
  · rw [tfLevel_eq, Nat.sub_add_cancel hn]
    show _ = tfCost _ _
    unfold tfCost
    omega
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  refine (tfLoop hp hc hs hk hu hf hpre c0
    (fun pc h => ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), h⟩)
    (fun pc ⟨f, hf, h⟩ => ⟨f, by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact .tail _ (.head _)
      rcases List.mem_cons.mp hf with rfl | hf
      · exact .tail _ (.tail _ (.tail _ (.head _)))
      cases List.mem_singleton.mp hf
      exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), h⟩)
    (fun pc ⟨f, hf, h⟩ => ⟨f, .tail _ (.tail _ hf), h⟩)
    (reg m .rbx) ((reg m₀ .r9).toNat - 1) 0 m (by omega)
    (satMk ⟨rfl, h1.regs .rsp (.ptr 0 680) rfl, h1.regs .rbp (.ptr 0 872) rfl,
      h1.regs .r13 (.lit 0) rfl, h1.regs .r14 (.ptr 0 780) rfl,
      (h1.regs .r15 (.var 12) rfl).trans ?_, trivial⟩ (tfSl h1 rfl rfl rfl (fun j h14 h15 => ?_))
      ⟨h1.mapped 0 _ _ rfl, h1.mapped 1 _ _ rfl, fun j hj => ?_, h1.mapped 3 _ _ rfl, trivial⟩)
    h2).seq _ (fun st h => ?_) rfl
  · show reg m₀ .r8 = reg m₀ .r8 + 0#64 + 0#64
    rw [BitVec.add_zero, BitVec.add_zero]
  · unfold tfGeo tfGeo0 tv
    dsimp only
    split <;> first | rfl | exact absurd rfl h14 | exact absurd rfl h15
  · have hj : j < 20 := hj
    show (m.dmem.get? (reg m₀ .r8 + 0#64 + BitVec.ofNat 64 j)).isSome
    rw [BitVec.add_zero]
    exact h2.kept _ (hpm _ (by omega))
  clear h1 h2
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  refine Run.mono (fun _ h => h) (fun st h => ?_) _ _
    (segF (i := 98) (j := 113) 0 (tfOk' hpre) hp (by decide +kernel) tfZ h1 h2 nofun c0 (fun q hq => ?_))
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact doneOf (G := tfGeo' m₀) (o := 1272) rfl (low_add m₀ 1264 8) rfl h1 h2 h3
  · obtain ⟨a, h, b, n, hb, h1, h2⟩ := hq
    cases List.mem_singleton.mp h
    cases hb
    exact .inl (by rw [inRange_iff hpre.2.2.2.2.1]; dsimp only at h1 h2; omega)

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64

/-! ## Exact runs and the contracts of the library -/

theorem allKeep {P : MachineState → Prop} {ι : Type} {A : ι → MachineState → Prop} :
    ∀ e : Effects, e.All P → (∀ i, e.All (A i)) → e.All (fun s => P s ∧ ∀ i, A i s) := by
  intro e
  induction e with
  | done a => exact fun hp h => ⟨hp, h⟩
  | unimplemented _ => exact fun hp _ => hp
  | gp_unaligned _ _ => exact fun hp _ => hp
  | nonmem_load _ _ _ _ _ => exact fun hp _ => hp
  | nonmem_store _ _ _ _ _ => exact fun hp _ => hp
  | undefined _ ih => exact fun hp h v => ih v (hp v) (fun i => h i v)
  | require_read_access _ _ ih => exact fun hp h => ih () hp h
  | require_write_access _ _ ih => exact fun hp h => ih () hp h
  | require_exec_access _ _ ih => exact fun hp h => ih () hp h

section
variable [Host]

/-- What holds eventually still holds eventually after an exact run that has not met it. -/
theorem Run.eventually {I P : MachineState → Prop} : ∀ (n : Nat) (s : MachineState), Run I P n s →
    Run I (fun st => P st ∧ ∀ Q : MachineState → Prop, (∀ s, Q s → ¬ I s) →
      Eventually (step1 Host.exe) Q s → Eventually (step1 Host.exe) Q st) n s
  | 0, _, h => ⟨h, fun _ _ h => h⟩
  | n + 1, s, h => by
    refine ⟨h.1, ?_⟩
    have key : ∀ Q : {Q : MachineState → Prop // (∀ s, Q s → ¬ I s) ∧ Eventually (step1 Host.exe) Q s},
        step1 Host.exe s (Eventually (step1 Host.exe) Q.1) := fun ⟨Q, hq, he⟩ => by
      cases he with
      | done _ hd => exact absurd h.1 (hq s hd)
      | step _ mid hs hm => exact allMono hm _ hs
    refine allMono (fun s' ⟨h1, h2⟩ => ?_) _ (allKeep _ h.2 key)
    exact Run.mono (fun _ h => h) (fun st h => ⟨h.1, fun Q hq he => h.2 Q hq (h2 ⟨Q, hq, he⟩)⟩) _ _
      (Run.eventually n s' h1)

/-- Where the program has no code, the machine stays as it is. -/
theorem stay {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) Q s) (hs : Host.exe.directivesAtAddress s.pc = []) : Q s := by
  induction h with
  | done _ h => exact h
  | step s mid ht _ ih =>
    unfold step1 Executable.step at ht
    rw [hs] at ht
    exact ih s ht hs

theorem atCode {F : List Directive} {k : Nat} (hp : Placed F k) {pc : Int64} (h : At F k pc) :
    Host.exe.directivesAtAddress pc ≠ [] := by
  obtain ⟨j, i, hj, rfl⟩ := h
  have hd : Host.prog[k + j]? = some (.instr i) := by
    obtain ⟨t, ht⟩ := hp.1
    rw [← List.getElem?_drop, ← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
    exact hj
  have hd' : Host.exe.program[k + j]? = some {directive := (Kraken.Directive.instr i : Directive), size := Host.layout.size (Kraken.Directive.instr i) (k + j)} := by
    rw [Host.exe_getElem?, hd]
    rfl
  obtain ⟨pre, hat, -⟩ := Host.directivesAtAddress_addrOf hd' (Host.layout.instrSize_pos (k + j))
  rw [hat]
  exact fun h => by cases (List.append_eq_nil_iff.mp h).2

end
end X64ExactTime

namespace X64ExactTime
open NativeRustcX64

section
variable [Host]

theorem repeat_run {I J P : MachineState → Prop} : ∀ (n : Nat) (s : MachineState),
    Run (fun s => I s ∧ J s) P n s →
    Nat.repeat (fun (ih : MachineState → Prop) st => I st ∧ J st ∧ step1 Host.exe st ih) n P s
  | 0, _, h => h
  | n + 1, _, h => ⟨h.1.1, h.1.2, allMono (repeat_run n) _ h.2⟩

/-- `Exact`, unfolded, with the contracts of the library at the last state. -/
theorem Exact.final {k : Nat} {fs : List (List Directive × Nat)} {P : MachineData → Prop}
    {R : MachineData → BitVec 64 → Prop} {N N' : MachineData → Nat} (w : MachineData → Nat) (s : Nat)
    (h : Exact (Host.addrOf k) (AtL fs) P R N) (hfs : ∀ f ∈ fs, Placed f.1 f.2)
    (hR : ∀ m p, R m p → InRange (reg m .rdi) (w m) p ∨ InRange (lowOf m s) s p)
    (hN : ∀ m, P m → N m = N' m) (m : MachineData) (hm : P m) :
    Nat.repeat (fun (ih : MachineState → Prop) st =>
        (∃ f ∈ fs, ∃ j i, f.1[j]? = some (.instr i) ∧ st.pc = Host.addrOf (f.2 + j)) ∧
          SameOutside m.dmem st.data.dmem (fun p =>
            InRange (reg m .rdi) (w m) p ∨ InRange (rspOf m - BitVec.ofNat 64 s) s p) ∧
          step1 Host.exe st ih) (N' m)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Saved m st.data ∧
          SameOutside m.dmem st.data.dmem (fun p =>
            InRange (reg m .rdi) (w m) p ∨ InRange (rspOf m - BitVec.ofNat 64 s) s p) ∧
        ∀ P' Q, Spec (Host.addrOf k) P' Q → P' m →
          Host.exe.directivesAtAddress (retOf m) = [] → Q m st.data) ⟨m, Host.addrOf k⟩ := by
  rw [← hN m hm]
  refine repeat_run _ _ (Run.mono (fun st h => ⟨h.1, fun p hp => h.2 p fun h' => hp (hR m p h')⟩)
    (fun st h => ?_) _ _ (Run.eventually _ _ (h m hm)))
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  refine ⟨h1, h2, ⟨h3, h5⟩, fun p hp => h4 p fun h' => hp (hR m p h'), fun P' Q hs hP hr => ?_⟩
  have hc : ∀ pc, AtL fs pc → pc ≠ retOf m := fun pc ⟨f, hf, h⟩ e => atCode (hfs f hf) h (e ▸ hr)
  exact (stay (h6 _ (fun s hq hI => hc _ hI.1 hq.1) (hs m hP)) (h1 ▸ hr)).2.2

theorem atOne {F : List Directive} {k : Nat} {P : MachineData → Prop} {e : Int64}
    {R : MachineData → BitVec 64 → Prop} {N : MachineData → Nat}
    (h : Exact e (At F k) P R N) : Exact e (AtL [(F, k)]) P R N := fun m hP =>
  Run.mono (fun _ h => ⟨⟨_, .head _, h.1⟩, h.2⟩) (fun _ h => h) _ _ (h m hP)

omit [Host] in
theorem copy_eq (d s n : Nat) : cpCost d s n = if n = 0 then 10 else
    if 8 ∣ (d.gcd s).gcd n then 12 + 5 * (n / 8) else 13 + 5 * n := by
  unfold cpCost
  simp only [Nat.dvd_gcd_iff, and_assoc]

omit [Host] in
theorem fill_eq (d n : Nat) : stCost d n = if n = 0 then 8 else
    if 8 ∣ d.gcd n then 13 + 4 * (n / 8) else 11 + 4 * n := by
  unfold stCost
  simp only [Nat.dvd_gcd_iff]

end

/-- **Exact running time and memory confinement of the x86-64 hashing code.**

`Takes k fs w s P N`: from every state `m` satisfying `P`, every execution from the entry at `k` is at
the return address after exactly `N m` steps, with RSP 8 higher and the callee-saved registers
restored. At each step before that the pc is at an instruction of a function of `fs`. At every step
memory differs from `m`'s only in the `w m` bytes at RDI and the `s` bytes below RSP. Whatever contract
(`Spec`) holds for the entry has its postcondition at that step, for a return address where the program
has no code. (`Nat.repeat` nests `N m` steps; `step1` ranges over the values left undefined.)

`copy d s n` and `fill d n` are the steps of `memcpy` and `memset`; `pos m h` is the number of bytes in
the buffer of the hasher at `h`. -/
theorem exact_time [Host] {kc ks kk kh ku kf kt : Nat}
    (hc : Placed Common.Memcpy.code kc) (hs : Placed Common.Memset.code ks)
    (hk : Placed Common.KeccakF.code kk) (hh : Placed Common.Hash.code kh)
    (hu : Placed Common.Update.code ku) (hf : Placed Common.Finalize.code kf)
    (ht : Placed Sphincs.TreeFold.code kt) :
    let Takes (k : Nat) (fs : List (List Directive × Nat)) (w : MachineData → Nat) (s : Nat)
        (P : MachineData → Prop) (N : MachineData → Nat) : Prop := ∀ m, P m →
      let Confined (st : MachineState) : Prop := SameOutside m.dmem st.data.dmem fun p =>
        InRange (reg m .rdi) (w m) p ∨ InRange (rspOf m - BitVec.ofNat 64 s) s p
      Nat.repeat (fun (ih : MachineState → Prop) st =>
          (∃ f ∈ fs, ∃ j i, f.1[j]? = some (.instr i) ∧ st.pc = Host.addrOf (f.2 + j)) ∧
            Confined st ∧ step1 Host.exe st ih) (N m)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Saved m st.data ∧
          Confined st ∧ ∀ P' Q, Spec (Host.addrOf k) P' Q → P' m →
            Host.exe.directivesAtAddress (retOf m) = [] → Q m st.data) ⟨m, Host.addrOf k⟩
    let Buf (m : MachineData) (a : BitVec 64) (n s : Nat) : Prop :=
      Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n (rspOf m - BitVec.ofNat 64 s) (s + 8)
    let rc : BitVec 64 := (Labels.label roundConstantsLabel).toBitVec
    let Frame (m : MachineData) (w s : Nat) : Prop :=
      StackOk m s ∧ Buf m rc 192 s ∧ Buf m (reg m .rdi) w s
    let pos (m : MachineData) (h : BitVec 64) : Nat :=
      (BitVec.ofInt 64 ((Mem.loadInt m.dmem (h + 336#64) 8).getD 0)).toNat
    let copy (d s n : Nat) : Nat :=
      if n = 0 then 10 else if 8 ∣ (d.gcd s).gcd n then 12 + 5 * (n / 8) else 13 + 5 * n
    let fill (d n : Nat) : Nat :=
      if n = 0 then 8 else if 8 ∣ d.gcd n then 13 + 4 * (n / 8) else 11 + 4 * n
    let keccak := [(Common.KeccakF.code, kk)]
    let shared := (Common.Memcpy.code, kc) :: (Common.Memset.code, ks) :: keccak
    let names := ["memcpy", "memset"]
    Takes kc [(Common.Memcpy.code, kc)] (fun m => (reg m .rdx).toNat) 0 MemcpyPre
      (fun m => copy (reg m .rdi).toNat (reg m .rsi).toNat (reg m .rdx).toNat) ∧
    Takes ks [(Common.Memset.code, ks)] (fun m => (reg m .rdx).toNat) 0 MemsetPre
      (fun m => fill (reg m .rdi).toNat (reg m .rdx).toNat) ∧
    Takes kk keccak (fun _ => 200) 288
      (fun m => Frame m 200 288 ∧ Apart (reg m .rdi) 200 rc 192) (fun _ => 6005) ∧
    Takes kh ((Common.Hash.code, kh) :: shared) (fun _ => 32) 656
      (fun m => let n := (reg m .rdx).toNat
        n < 136 ∧ Frame m 32 656 ∧ Buf m (reg m .rsi) n 656 ∧ GotAt m 656 [] names)
      (fun m => let n := (reg m .rdx).toNat; let a := (rspOf m).toNat - 360
        6080 + fill (a + n) (136 - n) + copy a (reg m .rsi).toNat n) ∧
    Takes ku ((Common.Update.code, ku) :: (Common.Memcpy.code, kc) :: keccak) (fun _ => 344) 400
      (fun m => let h := reg m .rdi; let d := reg m .rsi; let n := (reg m .rdx).toNat
        pos m h < 136 ∧ Frame m 344 400 ∧ Mapped m.dmem d n ∧ NoWrap d n ∧ Apart h 344 d n ∧
          Apart h 344 rc 192 ∧ GotAt m 400 [(h, 344)] ["memcpy"])
      (fun m => let p := pos m (reg m .rdi); let b := (reg m .rdi).toNat + 200
        let d := (reg m .rsi).toNat; let n := (reg m .rdx).toNat
        let e := d + (136 - p); let q := (p + n) / 136; let r := (p + n) % 136
        if q = 0 then 45 + copy (b + p) d n
        else 6105 + copy (b + p) d (136 - p) + (q - 1) * (6082 + copy b e 136) +
          if r = 0 then 0 else 22 + copy b e r) ∧
    Takes kf ((Common.Finalize.code, kf) :: shared) (fun _ => 32) 672
      (fun m => pos m (reg m .rsi) < 136 ∧ Frame m 32 672 ∧ Buf m (reg m .rsi) 344 672 ∧
        GotAt m 672 [] names)
      (fun m => let h := (reg m .rsi).toNat; let a := (rspOf m).toNat - 368
        6082 + copy (a + 136) h 200 + fill a 136 + copy a (h + 200) (pos m (reg m .rsi))) ∧
    Takes kt ((Sphincs.TreeFold.code, kt) :: (Common.Update.code, ku) ::
        (Common.Finalize.code, kf) :: shared) (fun _ => 20) 1264
      (fun m => let n := (reg m .r9).toNat
        1 ≤ n ∧ Frame m 20 1264 ∧ Buf m (reg m .rsi) 20 1264 ∧ Buf m (reg m .rdx) 24 1264 ∧
          Buf m (reg m .rcx) 20 1264 ∧ Buf m (reg m .r8) (20 * n) 1264 ∧ GotAt m 1264 [] names)
      (fun m => 41 + (if 8 ∣ (rspOf m).toNat then 7562 else 10114) * (reg m .r9).toNat) := by
  have cons : ∀ {F : List Directive} {k : Nat} {l : List (List Directive × Nat)}, Placed F k →
      (∀ f ∈ l, Placed f.1 f.2) → ∀ f ∈ (F, k) :: l, Placed f.1 f.2 := fun h hl f hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h
    · exact hl f hf
  have pk : ∀ f ∈ [(Common.KeccakF.code, kk)], Placed f.1 f.2 := cons hk nofun
  have psh := cons hc (cons hs pk)
  have up : ∀ h p n d : Nat, upCost h p n d = if (p + n) / 136 = 0 then 45 + cpCost (h + 200 + p) d n
      else 6105 + cpCost (h + 200 + p) d (136 - p) +
        ((p + n) / 136 - 1) * (6082 + cpCost (h + 200) (d + (136 - p)) 136) +
        if (p + n) % 136 = 0 then 0 else 22 + cpCost (h + 200) (d + (136 - p)) ((p + n) % 136) :=
    fun h p n d => by
      unfold upCost upL
      by_cases hlt : p + n < 136
      · rw [Sym.ite_pos hlt, Sym.ite_pos (show (p + n) / 136 = 0 from by omega)]
        omega
      · rw [Sym.ite_neg hlt, Sym.ite_neg (show ¬ (p + n) / 136 = 0 from by omega), show (p + n - 136) / 136 = (p + n) / 136 - 1 from by omega,
          ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  have c4 : ∀ a d n : Nat, hhCost a d n = 6080 + stCost (a + n) (136 - n) + cpCost a d n :=
    fun a d n => by unfold hhCost; omega
  have c6 : ∀ a h p : Nat, 376 ≤ a → fiCost (a - 376) h p = 6082 + cpCost (a - 368 + 136) h 200 +
      stCost (a - 368) 136 + cpCost (a - 368) (h + 200) p := fun a h p ha => by
    unfold fiCost
    rw [show a - 376 + 144 = a - 368 + 136 from by omega, show a - 376 + 8 = a - 368 from by omega]
    omega
  simp only [copy_eq, fill_eq] at up c4 c6
  refine ⟨fun m hm => (atOne (cpExact hc)).final (fun m => (reg m .rdx).toNat) 0 (cons hc nofun)
      (fun _ _ h => .inl h) (fun _ _ => copy_eq _ _ _) m hm,
    fun m hm => (atOne (stExact hs).exact).final (fun m => (reg m .rdx).toNat) 0 (cons hs nofun)
      (fun _ _ h => .inl h) (fun _ _ => fill_eq _ _) m hm,
    fun m hm => (atOne (kfExact hk)).final (fun _ => 200) 288 pk (fun _ _ h => h) (fun _ _ => rfl) m ?_,
    fun m hm => (hhExact hh hc hs hk).final (fun _ => 32) 656 (cons hh psh) (fun _ _ h => h)
      (fun _ _ => c4 _ _ _) m ?_,
    fun m hm => (upExact hu hc hs hk).exact.final (fun _ => 344) 400 (cons hu (cons hc pk))
      (fun _ _ h => h) (fun _ _ => up _ _ _ _) m ?_,
    fun m hm => (fiExact hf hc hs hk).final (fun _ => 32) 672 (cons hf psh) (fun _ _ h => h)
      (fun _ h => c6 _ _ _ (Nat.le_trans (by decide) h.2.1.1)) m ?_,
    fun m hm => (tfExact ht hc hs hk hu hf).final (fun _ => 20) 1264 (cons ht (cons hu (cons hf psh)))
      (fun _ _ h => h)
      (N' := fun m => 41 + (if 8 ∣ (rspOf m).toNat then 7562 else 10114) * (reg m .r9).toNat)
      (fun m hm => ?_) m ?_⟩
  · obtain ⟨⟨h1, ⟨r1, r2, r3⟩, a1, a2, a3⟩, h2⟩ := hm
    exact ⟨h1, a1, a2, a3, r1, r2, r3, h2⟩
  · obtain ⟨h0, ⟨h1, hr, b1, b2, b3⟩, ⟨a1, a2, a3⟩, hg⟩ := hm
    exact ⟨h0, h1, hr, a1, a2, b1, b2, a3, b3, hg⟩
  · obtain ⟨h0, ⟨h1, hr, a1, a2, a3⟩, b1, b2, b3, b4, hg⟩ := hm
    exact ⟨h0, h1, hr, a1, a2, b1, b2, b3, a3, b4, hg⟩
  · obtain ⟨h0, ⟨h1, hr, b1, b2, b3⟩, ⟨a1, a2, a3⟩, hg⟩ := hm
    exact ⟨h0, h1, hr, a1, a2, b1, b2, a3, b3, hg⟩
  · have h := low_toNat hm.2.1
    show 41 + (if 8 ∣ (lowOf m 1264).toNat then 7562 else 10114) * _ = 41 + _ * _
    have : 8 ∣ (lowOf m 1264).toNat ↔ 8 ∣ (rspOf m).toNat := by omega
    simp only [this]
  · obtain ⟨h0, ⟨h1, hr, a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩, hg⟩ := hm
    exact ⟨h0, h1, hr, a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, a3, b3, c3, d3, e3, hg⟩

end X64ExactTime

end B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf


/-!
# `wots_leaf`: exact steps and confinement (section over dependency #5310)

Status: build section, NOT a submission. It is written for the rendered
bundle in which the credited #5310 source sits verbatim in
`B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf`
before this file's wrapper, so every `X64ExactTime.*` name below is that
bundle's internal machinery (`go`/`check`/`segF`/`callP`/`Exact`/callee
costs), opened once. The selected theorem at the end mentions baseline
symbols only. Nothing here has been compiled: there is no local Lean, and
the `check` segment lemmas are stated as the exact `decide +kernel`
targets. Ronde 3 (2026-12-26): lane D step/leaf merged below
(`wStepRunD`/`wLeafRunD`, corrected `AtL` callee interface, pos slot
1544, leaf `memcpy` 800 source frame 2240 not the signature region);
the old `wStepRun`/`wLeafRun` sorry theorems and the lane C2
`WStepRunProp`/`WLeafRunProp` interfaces are replaced by the D
versions. The only
remaining `sorry` in this section is SORRY-12 (`wExact`, whole-function
composition: encoding/head/tail/digit bridge).

## Step counts, derived from the pinned assembly

`signatures-x86_64.s` at leanVM `ce9d18fe`, `wots_leaf` lines 4615-5322
(660 instructions, `.p2align` not a step, as in the A derivation).
`F` below is `(lowOf m 3088).toNat`, the bottom of the 3088-byte stack;
the wots frame RSP is `F + 680`, frame offset `o` is `F + 680 + o`, and
`8 ∣ F ↔ 8 ∣ (rspOf m).toNat` since 3088 is a multiple of 8. `S` is
`(reg m .r9).toNat`, the signature address. Callee costs are #5310's
proved `cpCost`/`stCost`/`hhCost`/`upCost`/`fiCost` and `keccak_f = 6005`;
a call instruction itself is one glue step of the caller, as in #5310.

Encoding (both paths), entry to just after `jne .LBB12_24`:
43 (entry, incl. the `hash` call) + `hhCost _ _ 66 = 6714`
  (20 + stCost _ 70 = 291 + 4 + cpCost _ _ 66 = 343 + 38 + 6005 + 13;
  70 and 66 are not multiples of 8, so no alignment term)
  + 202 (mov + nopalign + 20 × 10 nibble loop) + 108 (sum unroll + cmp + jne)
  = 7067. None path `.LBB12_24/.LBB12_25`: 10. **A = 7077**, no alignment term.

Some path. Setup `.LBB12_24` fallthrough to `jmp .LBB12_4`: 81.
Outer chain loop, per chain `i` with digit `x`: `.LBB12_4` head 13,
`.LBB12_22` tail 13 (executed once per chain, the last one exits to the
leaf), plus 5 iff `x < 15` (3 for the chain-index big-endian store, 1 for the
nopalign after that store, and 1 for the final `jmp .LBB12_22` after
the last step, where intermediate steps take the `jne .LBB12_6`
back-edge instead; lane A2 index/nopalign audit, ronde 2), plus
`15 - x` chain steps. With `Σx = 375` over 40 digits the step total is
`40·15 - 375 = 225`, but the 3-step store is skipped for every digit
equal to 15, so B also depends on `z = #{i | x i = 15}`: the term is
`5 * (40 - z)`. A piecewise statement conditioned only on the digit sum
cannot name B without this count term; the selected theorem below
carries `(digits …).count 15` for exactly this reason.

One chain step (`.LBB12_6` to `jne .LBB12_6`), glue 156
  = 35 (setup + `memset` call + seed copy + pos test, `jne .LBB12_8`)
  + 5 (`.LBB12_8`) + 23 (update-address loop: 19 + 4, one `memcpy` 22)
  + 26 (update-current loop: 3 + 19 + 4, one `memcpy` 20)
  + 67 (`.LBB12_20` finalize inline, incl. 4 calls and the back-edge).
  The three absorb blocks (pos reaching 136) and both
  `slice_index_fail` paths are dead: pos goes 20 → 42 → 62 < 136.
Callees: `memset` 344 at `F+1208`, `memcpy` 22 (= 123), `memcpy` 20
  (= 113), `memcpy` 200 frame-to-frame, `memset` 136 at `F+1040`,
  `memcpy` 62 (= 323), `keccak_f` (= 6005). The 344/200/136 calls are
  word-path iff `8 ∣ F`. Per step: **7123 if `8 ∣ F`, else 9675**.

Leaf (`.LBB12_23` + epilogue): glue 60 + 8 = 68. Callees:
  `memcpy` 800 frame staging `F+2240` → `F+1208` (512 iff `8 ∣ F`,
  else 4013; lane D correction: the source is the tail's staging
  buffer, NOT the signature region `S`, so signature alignment is
  irrelevant and the old `8 ∣ rsp ∧ ¬ 8 ∣ sig` branch disappears),
  `memset` 344 at `F+2240`, `update` 20 (= 158), `update` 22 (= 168),
  `update` 800 at pos 42 (= 40628; its internal `memcpy` 136 has a
  source at frame offset 622, never 8-aligned together with its
  destination, so no alignment term), `finalize` at pos 26
  (6443 if `8 ∣ F`, else 7793).

**B = 7067 + 81 + 40·26 + 5·(40 - z) + 225·step + leaf**, i.e.
  `8 ∣ rsp`: 1659025 + 5·(40 - z)
  `¬ 8 ∣ rsp`: 2239278 + 5·(40 - z).
  (Leaf alone: 48162 if `8 ∣ F`, else 54215.)
Confinement throughout: output 61 bytes at RDI and the 3088 stack bytes,
exactly the `WR` below; every segment window is inside region 0 (the
stack, callee stacks included) plus, for E4 and the leaf, the output.

One design point the placeholder statement missed: #5310's selected
`exact_time` takes `Placed Sphincs.TreeFold.code kt` as a hypothesis,
and the audit requires `exact_time` to occur genuinely in the final
proof term. There is no way to manufacture that placement from the
wots hypotheses, so the selected theorem below adds `(ht : Placed
Sphincs.TreeFold.code kt)` (baseline-only, and the configured consumer
`sphincs_verify` has every function placed). The proof plan uses the
`hash`/`update`/`finalize`/`memcpy`/`memset` components of
`exact_time` for E1 and the leaf calls, converted from `Nat.repeat`
form by `run_of_repeat`, and the internal `segF`/`callP`/`callF` plus
`entries`/`callCp`/`callSt`/`callKf`/`callUp`/`callFi` for the rest.
-/

namespace WotsLeaf
open NativeRustcX64 NativeRustcX64.Sym
open _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime

variable [Host]

abbrev wCode : List Directive := Sphincs.WotsLeaf.code

/-- Entry registers as variables, extending #5310's `mv`:
0 out, 1 seed, 2 key, 3 msg, 4 rsp, 5-10 callee-saved, 11 return,
12 signature, 13 counter. -/
def wv (m : MachineData) : Nat → BitVec 64
  | 12 => reg m .r9
  | 13 => reg m .r8
  | j => mv m 0 j

/-- The precondition, exactly the selected theorem's `Pre` (round-constant
contents included: without them the machine digits need not equal the
specification digits). -/
def WPre (m : MachineData) : Prop :=
  let Buf (a : BitVec 64) (n : Nat) : Prop :=
    Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n (rspOf m - BitVec.ofNat 64 3088) 3096
  (StackOk m 3088 ∧ Buf rcAt 192 ∧ Buf (reg m .rdi) 61) ∧ Buf (reg m .rsi) 20 ∧
    Buf (reg m .rdx) 24 ∧ Buf (reg m .rcx) 20 ∧ Buf (reg m .r9) 800 ∧
    Apart (reg m .rdi) 61 (reg m .rsi) 20 ∧ Apart (reg m .rdi) 61 (reg m .rdx) 24 ∧
    Apart (reg m .rdi) 61 (reg m .rcx) 20 ∧ Apart (reg m .rdi) 61 (reg m .r9) 800 ∧
    Apart (reg m .rsi) 20 (reg m .rdx) 24 ∧ Apart (reg m .rsi) 20 (reg m .rcx) 20 ∧
    Apart (reg m .rdx) 24 (reg m .rcx) 20 ∧
    BytesAt m.dmem rcAt
      (LeanVM.Parameters.keccakRC.flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∧
    Apart rcAt 192 (reg m .rdi) 61 ∧
    GotAt m 3088 [(reg m .rdi, 61), (reg m .rsi, 20), (reg m .rdx, 24),
      (reg m .rcx, 20), (reg m .r9, 800)] ["memcpy", "memset"]

/-- Confinement region: the 61 output bytes and the 3088 stack bytes. -/
def WR (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m .rdi) 61 p ∨ InRange (lowOf m 3088) 3088 p

/-- The specification digits of the entry state, extracted inline from
seed/key/message/counter exactly as in the selected theorem. -/
def digitsOf (m : MachineData) : List Nat :=
  _root_.Sphincs.digits (bytesOf m.dmem (reg m .rsi) 20)
    ((bytesOf m.dmem (reg m .rdx) 1).getD 0 0).toNat
    (HashSig.ofBigEndian (bytesOf m.dmem (reg m .rdx + 8#64) 8).reverse)
    (HashSig.ofBigEndian (bytesOf m.dmem (reg m .rdx + 16#64) 4).reverse)
    (bytesOf m.dmem (reg m .rcx) 20)
    (HashSig.bigEndian 4 (reg m .r8).toNat)

/-! ## Costs -/

/-- One chain step at stack bottom `F`: glue 156 plus callees. -/
def stepCost (F : Nat) : Nat :=
  156 + (stCost (F + 1208) 344 + 123 + 113 +
    (cpCost (F + 2008) (F + 1208) 200 + stCost (F + 1040) 136 +
      cpCost (F + 1040) (F + 1408) 62 + 6005))

/-- The leaf at stack bottom `F`: glue 68 plus callees. The `memcpy`
800 source is the frame staging buffer at `F + 2240` (lane D), so
there is no signature-address parameter. -/
def leafCost (F : Nat) : Nat :=
  68 + (cpCost (F + 1208) (F + 2240) 800 + stCost (F + 2240) 344 +
    upCost (F + 2240) 0 20 0 + upCost (F + 2240) 20 22 (F + 2008) +
    upCost (F + 2240) 42 800 (F + 1208) + fiCost (F + 296) (F + 2240) 26)

/-- The some-path total, `z` digits equal to 15. -/
def someCost (F z : Nat) : Nat :=
  7067 + 81 + 40 * 26 + 5 * (40 - z) + 225 * stepCost F + leafCost F

/-- The exact step count of the entry state. -/
def wCost (m : MachineData) : Nat :=
  if (digitsOf m).sum = _root_.Sphincs.targetSum then
    someCost (lowOf m 3088).toNat ((digitsOf m).count 15)
  else 7077

theorem cpSmall {n : Nat} (hn : n ≠ 0) (h8 : ¬ 8 ∣ n) (a d : Nat) :
    cpCost a d n = 13 + 5 * n := by
  unfold cpCost
  rw [ite_neg hn, ite_neg (by omega)]

theorem stEval {F a n : Nat} (hn : n ≠ 0) (h8 : 8 ∣ n) (ha : 8 ∣ a ↔ 8 ∣ F) :
    stCost a n = if 8 ∣ F then 13 + 4 * (n / 8) else 11 + 4 * n := by
  unfold stCost
  rw [ite_neg hn]
  simp only [h8, ha, and_true]

theorem cp200 (F : Nat) :
    cpCost (F + 2008) (F + 1208) 200 = if 8 ∣ F then 137 else 1013 := by
  unfold cpCost
  rw [ite_neg (by decide)]
  have h : (8 ∣ F + 2008 ∧ 8 ∣ F + 1208 ∧ 8 ∣ 200) ↔ 8 ∣ F := by omega
  simp only [h]

theorem cp800 (F : Nat) :
    cpCost (F + 1208) (F + 2240) 800 = if 8 ∣ F then 512 else 4013 := by
  unfold cpCost
  rw [ite_neg (by decide)]
  have h : (8 ∣ F + 1208 ∧ 8 ∣ F + 2240 ∧ 8 ∣ 800) ↔ 8 ∣ F := by omega
  simp only [h]

theorem hh66 (F : Nat) : hhCost (F + 1208) (F + 2240) 66 = 6714 := by
  have hs : stCost (F + 1208 + 66) (136 - 66) = 291 := by
    unfold stCost
    rw [ite_neg (by decide), ite_neg (by omega)]
  unfold hhCost
  rw [hs, cpSmall (by decide) (by decide)]

theorem up20 (a d : Nat) : upCost a 0 20 d = 158 := by
  unfold upCost upL
  rw [ite_pos (by decide), cpSmall (by decide) (by decide)]

theorem up22 (a d : Nat) : upCost a 20 22 d = 168 := by
  unfold upCost upL
  rw [ite_pos (by decide), cpSmall (by decide) (by decide)]

theorem up800 (F : Nat) : upCost (F + 2240) 42 800 (F + 1208) = 40628 := by
  have c136 : cpCost (F + 2240 + 200) (F + 1208 + (136 - 42)) 136 = 693 := by
    unfold cpCost
    rw [ite_neg (by decide), ite_neg (by omega)]
  unfold upCost upL
  rw [ite_neg (by decide), cpSmall (by decide) (by decide), c136,
    cpSmall (by decide) (by decide)]
  decide

theorem fi26 (F : Nat) :
    fiCost (F + 296) (F + 2240) 26 = if 8 ∣ F then 6443 else 7793 := by
  have c200 : cpCost (F + 296 + 144) (F + 2240) 200 =
      if 8 ∣ F then 137 else 1013 := by
    unfold cpCost
    rw [ite_neg (by decide)]
    have h : (8 ∣ F + 296 + 144 ∧ 8 ∣ F + 2240 ∧ 8 ∣ 200) ↔ 8 ∣ F := by omega
    simp only [h]
  unfold fiCost
  rw [c200, stEval (by decide) (by decide) (by omega : 8 ∣ F + 296 + 8 ↔ 8 ∣ F),
    cpSmall (by decide) (by decide)]
  by_cases hF : 8 ∣ F <;> simp [hF]

theorem stepCost_eq (F : Nat) :
    stepCost F = if 8 ∣ F then 7123 else 9675 := by
  unfold stepCost
  rw [stEval (by decide) (by decide) (by omega : 8 ∣ F + 1208 ↔ 8 ∣ F), cp200 F,
    stEval (by decide) (by decide) (by omega : 8 ∣ F + 1040 ↔ 8 ∣ F),
    cpSmall (by decide) (by decide)]
  by_cases hF : 8 ∣ F <;> simp [hF]

theorem leafCost_eq (F : Nat) :
    leafCost F = if 8 ∣ F then 48162 else 54215 := by
  unfold leafCost
  rw [cp800 F, stEval (by decide) (by decide) (by omega : 8 ∣ F + 2240 ↔ 8 ∣ F),
    up20, up22, up800 F, fi26 F]
  by_cases hF : 8 ∣ F <;> simp [hF]

theorem someCost_eq (F z : Nat) :
    someCost F z =
      (if 8 ∣ F then 1659025 else 2239278) + 5 * (40 - z) := by
  unfold someCost
  rw [stepCost_eq F, leafCost_eq F]
  by_cases hF : 8 ∣ F <;> simp [hF] <;> omega

/-! ## Digit coupling

The only data dependence: 225 chain steps from `Σx = 375`, and the
5 extra steps skipped at each digit 15. -/

theorem chain_sum (ds : List Nat) (s : Nat) (h : ∀ x ∈ ds, x ≤ 15) :
    (ds.map fun x => (if x = 15 then 0 else 5) + (15 - x) * s).sum +
        ds.sum * s + 5 * ds.count 15 =
      ds.length * (5 + 15 * s) := by
  induction ds with
  | nil => simp
  | cons x ds ih =>
    have hx : x ≤ 15 := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    have hmul : (15 - x) * s + x * s = 15 * s := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have e1 : (ds.length + 1) * (5 + 15 * s) =
        ds.length * (5 + 15 * s) + (5 + 15 * s) := by
      rw [Nat.add_mul, Nat.one_mul]
    have e2 : (x + ds.sum) * s = x * s + ds.sum * s := Nat.add_mul _ _ _
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.count_cons]
    by_cases hx15 : x = 15
    · subst hx15
      simp at hmul ⊢
      omega
    · simp [hx15]
      omega

theorem chain_steps (ds : List Nat) (s : Nat) (h15 : ∀ x ∈ ds, x ≤ 15)
    (hlen : ds.length = 40) (hsum : ds.sum = 375) :
    (ds.map fun x => (if x = 15 then 0 else 5) + (15 - x) * s).sum =
      5 * (40 - ds.count 15) + 225 * s := by
  have h := chain_sum ds s h15
  rw [hlen, hsum] at h
  have hc : ds.count 15 ≤ 40 := by
    rw [← hlen]
    exact List.count_le_length
  omega

/-! ## Geometries

Region 0 is the whole 3088-byte stack plus the return slot (3096);
the wots frame RSP is `ptr 0 680`, frame offset `o` is `ptr 0 (680 + o)`,
callee stacks live below 680. Two geometries, because the precondition
does not separate the signature from seed/key/message, nor the round
constants from the inputs: encoding carries seed/key/message, the
chain/leaf phase carries signature/output; round constants are a side
fact (`BytesAt` + apart from output and stack, so `Fr` preserves them),
never a region. GOT slots are regions in both. -/

def wGeoE (m : MachineData) : Geo :=
  ⟨[(lowOf m 3088, 3096), (gotAddr "memset", 8), (reg m .rsi, 20),
    (reg m .rdx, 24), (reg m .rcx, 20), (gotAddr "memcpy", 8)], wv m,
   [1, 2, 3, 4, 5]⟩

def wShE : Shape :=
  { sizes := [3096, 8, 20, 24, 20, 8], ro := [1, 2, 3, 4, 5],
    gots := [("memset", 1), ("memcpy", 5)] }

def wGeoF (m : MachineData) : Geo :=
  ⟨[(lowOf m 3088, 3096), (gotAddr "memset", 8), (reg m .r9, 800),
    (gotAddr "memcpy", 8), (reg m .rdi, 61), (reg m .rdx, 24),
    (reg m .rsi, 20)], wv m, [1, 2, 3, 5, 6]⟩

def wShF : Shape :=
  { sizes := [3096, 8, 800, 8, 61, 24, 20], ro := [1, 2, 3, 5, 6],
    gots := [("memset", 1), ("memcpy", 3)] }

/-- Callee-saved pushes and the return slot, at their frame offsets
(`680 + 2360 = 3040` upwards). -/
def wSaved : List Write :=
  [⟨0, 3040, 8, .var 5⟩, ⟨0, 3048, 8, .var 7⟩, ⟨0, 3056, 8, .var 8⟩,
   ⟨0, 3064, 8, .var 9⟩, ⟨0, 3072, 8, .var 10⟩, ⟨0, 3080, 8, .var 6⟩,
   ⟨0, 3088, 8, .var 11⟩]

def wGotE : List Write := [⟨1, 0, 8, .label "memset"⟩, ⟨5, 0, 8, .label "memcpy"⟩]
def wGotF : List Write := [⟨1, 0, 8, .label "memset"⟩, ⟨3, 0, 8, .label "memcpy"⟩]

/-- Entry facts. -/
def wIn : Abs :=
  ⟨(.rdi, .var 0) :: (.rsi, .ptr 2 0) :: (.rdx, .ptr 3 0) :: (.rcx, .ptr 4 0) ::
    (.r8, .var 13) :: (.r9, .var 12) :: (.rsp, .ptr 0 3088) :: keep.tail,
   ⟨0, 3088, 8, .var 11⟩ :: wGotE⟩

/-- After E0, at the `hash` call: RDI = encoding out (`680+528`),
RSI = input (`680+1560`), RDX = 66; spills out/seed/key/layer/tree/leaf
at frame 184/192/80/7/224/180. Slot values that are loads of the input
regions are written as the corresponding region loads; the exact `Sym`
forms are fixed at the first decide probe. -/
def wE0 : Abs :=
  ⟨[(.rdi, .ptr 0 1208), (.rsi, .ptr 0 2240), (.rdx, .lit 66),
    (.r15, .ptr 0 1208), (.rsp, .ptr 0 672)],
   ⟨0, 864, 8, .var 0⟩ :: ⟨0, 872, 8, .ptr 2 0⟩ :: ⟨0, 760, 8, .ptr 3 0⟩ ::
     ⟨0, 1032, 8, .var 12⟩ :: wSaved ++ wGotE⟩

/-- After E1+E2 prefix `j` (0 ≤ j ≤ 20): digits `2j` written at frame
1560.., RAX = 2j+1, R15 = encoding + j. Digit byte writes are the
nibble loads of the encoding; their `Sym` forms are probe-fixed. -/
def wE2 (j : Nat) : Abs :=
  ⟨[(.rax, .lit (2 * j + 1)), (.r15, .ptr 0 (1208 + j)), (.rsp, .ptr 0 680)],
   wSaved ++ wGotE⟩

/-- After E3, at `jne .LBB12_24`: R13 is the nested-add sum expression
over the 40 digit loads (form probe-fixed), digit words spilled at
frame 48..352. -/
def wE3 : Abs :=
  ⟨[(.rsp, .ptr 0 680)], wSaved ++ wGotE⟩

/-- Some-path head after F0 setup, at `.LBB12_4` for chain `i`:
RBX = memset GOT, R12 = memcpy GOT, R14 = hasher buffer (`680+728`),
digits at frame 8..48, address material at 144/152/160. -/
def wHead (i : Nat) : Abs :=
  ⟨[(.rax, .lit i), (.rbx, .label "memset"), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   wSaved ++ wGotF⟩

/-- Chain-step head at `.LBB12_6`, step counter `t` in R13 and frame 88,
current digest at frame 112/120/128, seed pointer at frame 192. -/
def wStep (t : Nat) : Abs :=
  ⟨[(.r13, .lit t), (.rbx, .label "memset"), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 872, 8, .var 1⟩ :: wSaved ++ wGotF⟩

/-- Leaf head at `.LBB12_23`. -/
def wLeaf : Abs :=
  ⟨[(.rsp, .ptr 0 680)], wSaved ++ wGotF⟩

/-- At the final `ret`, either path. -/
def wEnd : Abs :=
  ⟨[(.rsp, .ptr 0 3088)], ⟨0, 3088, 8, .var 11⟩ :: wSaved⟩

def wOut : Abs := ⟨(.rsp, .ptr 0 3096) :: keep.tail, []⟩

/-- None-epilogue entry in `wGeoF`: output pointer spilled at frame 184. -/
def wNone : Abs :=
  ⟨[(.rsp, .ptr 0 680)], ⟨0, 864, 8, .ptr 4 0⟩ :: wSaved ++ wGotF⟩

/-- Some-path setup entry in `wGeoF`, just after the E3 branch. -/
def wSome : Abs :=
  ⟨[(.rsp, .ptr 0 680)], ⟨0, 760, 8, .ptr 5 0⟩ :: wSaved ++ wGotF⟩

/-! ## Segment targets E0-E4 (encoding + none epilogue)

Windows: E0-E3 write only the frame `[(0, 680, 3088)]` (E1's hash also
its stack below 680, so its call window is `[(0, 0, 3088)]`); E4 adds
the output byte `[(4, 0, 1)]` in `wGeoF`. -/

theorem wE0check : check wShE [(0, 672, 3088)] wIn ((wCode.drop 0).take (44 - 0)) wE0 =
    some (.call Common.Hash.entryLabel, 43) := by decide +kernel

theorem wE2check : ∀ t, t < 20 → ∃ c : SBool, check wShE [(0, 680, 3088)] (wE2 t)
    ((wCode.drop 46).take (57 - 46)) (wE2 (t + 1)) = some (.cond c ".LWotsLeaf_1", 10)
  | 0, _ => ⟨.lit true, by decide +kernel⟩
  | 1, _ => ⟨.lit true, by decide +kernel⟩
  | 2, _ => ⟨.lit true, by decide +kernel⟩
  | 3, _ => ⟨.lit true, by decide +kernel⟩
  | 4, _ => ⟨.lit true, by decide +kernel⟩
  | 5, _ => ⟨.lit true, by decide +kernel⟩
  | 6, _ => ⟨.lit true, by decide +kernel⟩
  | 7, _ => ⟨.lit true, by decide +kernel⟩
  | 8, _ => ⟨.lit true, by decide +kernel⟩
  | 9, _ => ⟨.lit true, by decide +kernel⟩
  | 10, _ => ⟨.lit true, by decide +kernel⟩
  | 11, _ => ⟨.lit true, by decide +kernel⟩
  | 12, _ => ⟨.lit true, by decide +kernel⟩
  | 13, _ => ⟨.lit true, by decide +kernel⟩
  | 14, _ => ⟨.lit true, by decide +kernel⟩
  | 15, _ => ⟨.lit true, by decide +kernel⟩
  | 16, _ => ⟨.lit true, by decide +kernel⟩
  | 17, _ => ⟨.lit true, by decide +kernel⟩
  | 18, _ => ⟨.lit true, by decide +kernel⟩
  | 19, _ => ⟨.lit false, by decide +kernel⟩
  | _ + 20, h => absurd h (by omega)

def wSumC : SBool := (.not (.cmp .eq .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2241 1)) (.un (.zext .W8) .W32 (.load 0 2240 1))) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2242 1)) (.un (.zext .W8) .W32 (.load 0 2243 1)))) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2246 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2244 1)) (.un (.zext .W8) .W32 (.load 0 2245 1))))) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2250 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2249 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2247 1)) (.un (.zext .W8) .W32 (.load 0 2248 1)))))) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2255 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2254 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2253 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2251 1)) (.un (.zext .W8) .W32 (.load 0 2252 1))))))) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2261 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2260 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2259 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2258 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2257 1)) (.un (.zext .W8) .W32 (.load 0 2256 1)))))))) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2268 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2267 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2266 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2265 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2264 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2262 1)) (.un (.zext .W8) .W32 (.load 0 2263 1))))))))) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2276 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2275 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2274 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2273 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2272 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2271 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2269 1)) (.un (.zext .W8) .W32 (.load 0 2270 1)))))))))) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2279 1)) (.bin .add .W64 (.un (.zext .W8) .W32 (.load 0 2277 1)) (.un (.zext .W8) .W32 (.load 0 2278 1))))) (.lit 375)))
theorem wE3check : check wShE [(0, 680, 3088)] (wE2 20)
    ((wCode.drop 57).take (165 - 57)) wE3 = some (.cond wSumC ".LWotsLeaf_24", 108) := by
  decide +kernel

theorem wE4check : check wShF [(0, 680, 3088), (4, 0, 1)] wNone
    ((wCode.drop 603).take (615 - 603)) wOut = some (.ret (.var 11), 10) := by
  decide +kernel

/-- Digit shape: length 40, entries ≤ 15, definitional from
`Sphincs.digits = base2b _ 4 chainCount` (each entry is `_ % 2 ^ 4`);
`WPre` is not needed. This closes SORRY-5 as stated, but it is NOT the
functional bridge the composition still needs (66 input bytes =
`seed ‖ address ‖ message ‖ counter`, E2 nibbles = `digitsOf m`, E3
sum expression evaluates to `(digitsOf m).sum`, `jne` iff sum ≠ 375):
that remains open inside SORRY-12. -/
theorem digits_bridge (m : MachineData) (_hm : WPre m) :
    (digitsOf m).length = 40 ∧ (∀ x ∈ digitsOf m, x ≤ 15) := by
  simp only [digitsOf, _root_.Sphincs.digits, _root_.Sphincs.chainCount,
    HashSig.base2b, List.length_map, List.length_range]
  refine ⟨trivial, fun x hx => ?_⟩
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (show 0 < 2 ^ 4 by decide))

/-! ## Segment targets F (some path)

F0 setup 81 + outer head/tail 13 + 13 per chain; one chain step
`stepCost F`; leaf `leafCost F`. Windows `[(0, 0, 3088)]`, leaf adds
`[(4, 0, 61)]`. Indirect calls `*%rbx`/`*%r12` are `callP`/`callF`
against `entries` once the segment exit is `.call "memset"` /
`.call "memcpy"` and the Abs register facts pin RBX/R12 to the GOT
slots (callee-saved across the other calls, reloaded in the dead
absorb blocks and at `.LBB12_20`). -/

theorem wF0check : check wShF [(0, 680, 3088)] wSome
    ((wCode.drop 165).take (246 - 165)) (wHead 0) = some (.jump ".LWotsLeaf_4", 81) := by
  decide +kernel

/- SORRY-7/8 (one chain step / the leaf as runs) are proved at the
end of this file as lane D's `wStepRunD`/`wLeafRunD` (rich geometry
`wGeoD`, `AtL` callee interface, pos slot 1544, leaf cost
`leafCostD = leafCost F`), replacing the old thin-Abs sorry
statements that stood here. -/


/-! ## Composition -/

/-- `Nat.repeat` form (the shape of `exact_time`'s components) back to
`Run`, so a component of the dependency's selected theorem can be used
genuinely for a callee call. -/
theorem run_of_repeat {I P : MachineState → Prop} :
    ∀ (n : Nat) (s : MachineState),
      Nat.repeat (fun ih st => I st ∧ step1 Host.exe st ih) n P s → Run I P n s
  | 0, _, h => h
  | n + 1, _, h => ⟨h.1, allMono (run_of_repeat n) _ h.2⟩

/-- Geometry validity from the precondition. SORRY-9. -/
theorem wGeoE_ok {m : MachineData} (hm : WPre m) : (wGeoE m).Ok wShE := by
  obtain ⟨⟨hstk, -, -⟩, hseed, hkey, hmsg, -, -, -, -, -, -, -, -, -, -, hgot⟩ := hm
  obtain ⟨-, gc2, gc3, -⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨-, gs2, gs3, -⟩ := hgot.1 "memset" (.tail _ (.head _))
  exact
    { sizes := ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨low_noWrap hstk, gs2, hseed.2.1, hkey.2.1, hmsg.2.1, gc2, trivial⟩
      apart := Pw.all ⟨⟨gs3.symm, hseed.2.2.symm, hkey.2.2.symm, hmsg.2.2.symm, gc3.symm,
          trivial⟩, ⟨trivial, trivial, trivial, trivial, trivial⟩,
        ⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩,
        ⟨trivial, trivial⟩, trivial, trivial⟩
      labels := trivial
      bounds := trivial
      aliases := trivial
      gots := ⟨rfl, rfl, trivial⟩ }

/-- Geometry validity from the precondition. SORRY-10. -/
theorem wGeoF_ok {m : MachineData} (hm : WPre m) : (wGeoF m).Ok wShF := by
  obtain ⟨⟨hstk, -, hout⟩, hseed, hkey, -, hsig, haoseed, haokey, -, haosig,
    -, -, -, -, -, hgot⟩ := hm
  obtain ⟨-, gc2, gc3, gc4⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨-, gs2, gs3, gs4⟩ := hgot.1 "memset" (.tail _ (.head _))
  exact
    { sizes := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ro := rfl
      noWrap := nwAll ⟨low_noWrap hstk, gs2, hsig.2.1, gc2, hout.2.1, hkey.2.1,
        hseed.2.1, trivial⟩
      apart := Pw.all ⟨⟨gs3.symm, hsig.2.2.symm, gc3.symm, hout.2.2.symm,
          hkey.2.2.symm, hseed.2.2.symm, trivial⟩,
        ⟨trivial, trivial, gs4 _ (.head _), trivial, trivial, trivial⟩,
        ⟨trivial, haosig.symm, trivial, trivial, trivial⟩,
        ⟨gc4 _ (.head _), trivial, trivial, trivial⟩,
        ⟨haokey, haoseed, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩
      labels := trivial
      bounds := trivial
      aliases := trivial
      gots := ⟨rfl, rfl, trivial⟩ }

/-- Entry satisfaction. SORRY-11. -/
theorem wSat_entry {m : MachineData} (hm : WPre m) : Sat (wGeoE m) wIn m := by
  obtain ⟨⟨hstk, -, -⟩, hseed, hkey, hmsg, -, -, -, -, -, -, -, -, -, -, hgot⟩ := hm
  obtain ⟨gc1, -, -, -⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨gs1, -, -, -⟩ := hgot.1 "memset" (.tail _ (.head _))
  exact satMk ⟨rfl, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm,
      (BitVec.add_zero _).symm, rfl, rfl, by
        have h := low_add m 3088 0
        rw [BitVec.add_zero] at h
        exact h.symm, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨fun i hi => lowRet hstk i hi, fun i hi => gotWord gs1 i hi,
      fun i hi => gotWord gc1 i hi, trivial⟩
    ⟨hstk.2.2, gotMapped gs1, hseed.1, hkey.1, hmsg.1, gotMapped gc1, trivial⟩

theorem wCost_eq (m : MachineData) (hm : WPre m) :
    wCost m = if (digitsOf m).sum = _root_.Sphincs.targetSum then
      (if 8 ∣ (rspOf m).toNat then 1659025 else 2239278) +
        5 * (40 - (digitsOf m).count 15) else 7077 := by
  have h := low_toNat hm.1.1
  have h8 : 8 ∣ (lowOf m 3088).toNat ↔ 8 ∣ (rspOf m).toNat := by omega
  unfold wCost
  rw [someCost_eq]
  simp only [h8]

/-- The whole function. Proof plan: E0 segF; E1 the `hash` component of
`exact_time` via `run_of_repeat` (this is the genuine use of the
dependency's selected theorem; `HhPre` at the call from `wE0` facts,
round constants carried by `Fr`); E2 induction on the prefix; E3 four
segF groups, branch by `digits_bridge`; none: E4 segF + `doneOf`;
some: F0, induction over the 40 digits with `wStepRunD` and
`chain_steps` for the total, `wLeafRunD` (epilogue included).
SORRY-12: the composition. -/
theorem wExact {kc ks kk kh ku kf kw kt : Nat}
    (hc : Placed Common.Memcpy.code kc) (hs : Placed Common.Memset.code ks)
    (hk : Placed Common.KeccakF.code kk) (hh : Placed Common.Hash.code kh)
    (hu : Placed Common.Update.code ku) (hf : Placed Common.Finalize.code kf)
    (hw : Placed wCode kw) (ht : Placed Sphincs.TreeFold.code kt) :
    Exact (Host.addrOf kw)
      (AtL [(wCode, kw), (Common.Hash.code, kh), (Common.Update.code, ku),
        (Common.Finalize.code, kf), (Common.Memcpy.code, kc),
        (Common.Memset.code, ks), (Common.KeccakF.code, kk)])
      WPre WR wCost := by
  have hT := _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime.exact_time
    hc hs hk hh hu hf ht
  sorry


/- Lane B2 fix (ronde 2): without this, `whnf` evaluating
`Sphincs.digits` (the `if sum = targetSum` condition / `Nat.repeat`
count in `wCost`) times out in `wFinalAux`/`wots_exact`. Local to
this namespace; `wCost_eq`/`digits_bridge` above are unaffected. -/
attribute [local irreducible] _root_.Sphincs.digits

/-- Plumbing aux without let-Takes: `Exact.final` applied once here. -/
theorem wFinalAux {kw : Nat} {fs : List (List Directive × Nat)}
    {N' : MachineData → Nat}
    (h : Exact (Host.addrOf kw) (AtL fs) WPre WR wCost)
    (hfs : ∀ f ∈ fs, Placed f.1 f.2)
    (hN : ∀ m, WPre m → wCost m = N' m) (m : MachineData) (hm : WPre m) :
    Nat.repeat (fun (ih : MachineState → Prop) st =>
        (∃ f ∈ fs, ∃ j i, f.1[j]? = some (.instr i) ∧
          st.pc = Host.addrOf (f.2 + j)) ∧
          SameOutside m.dmem st.data.dmem (fun p =>
            InRange (reg m .rdi) 61 p ∨
              InRange (rspOf m - BitVec.ofNat 64 3088) 3088 p) ∧
          step1 Host.exe st ih) (N' m)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
          Saved m st.data ∧
          SameOutside m.dmem st.data.dmem (fun p =>
            InRange (reg m .rdi) 61 p ∨
              InRange (rspOf m - BitVec.ofNat 64 3088) 3088 p) ∧
          ∀ P' Q, Spec (Host.addrOf kw) P' Q → P' m →
            Host.exe.directivesAtAddress (retOf m) = [] → Q m st.data)
      ⟨m, Host.addrOf kw⟩ :=
  Exact.final (fun _ => 61) 3088 h hfs (fun _ _ hp => hp) hN m hm

/-- Selected theorem: baseline symbols only, corrected constants.
`A = 7077`; `B` on `8 ∣ rsp` only (leaf `memcpy` 800 source is frame
staging, lane D), plus `5 * (40 - count 15)`. The `ht` hypothesis is
the price of the
dependency audit (see header). -/
theorem wots_exact {kc ks kk kh ku kf kw kt : Nat}
    (hc : Placed Common.Memcpy.code kc) (hs : Placed Common.Memset.code ks)
    (hk : Placed Common.KeccakF.code kk) (hh : Placed Common.Hash.code kh)
    (hu : Placed Common.Update.code ku) (hf : Placed Common.Finalize.code kf)
    (hw : Placed Sphincs.WotsLeaf.code kw) (ht : Placed Sphincs.TreeFold.code kt) :
    let Takes (k : Nat) (fs : List (List Directive × Nat)) (w : MachineData → Nat) (s : Nat)
        (P : MachineData → Prop) (N : MachineData → Nat) : Prop := ∀ m, P m →
      let Confined (st : MachineState) : Prop := SameOutside m.dmem st.data.dmem fun p =>
        InRange (reg m .rdi) (w m) p ∨ InRange (rspOf m - BitVec.ofNat 64 s) s p
      Nat.repeat (fun (ih : MachineState → Prop) st =>
          (∃ f ∈ fs, ∃ j i, f.1[j]? = some (.instr i) ∧ st.pc = Host.addrOf (f.2 + j)) ∧
            Confined st ∧ step1 Host.exe st ih) (N m)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Saved m st.data ∧
          Confined st ∧ ∀ P' Q, Spec (Host.addrOf k) P' Q → P' m →
            Host.exe.directivesAtAddress (retOf m) = [] → Q m st.data) ⟨m, Host.addrOf k⟩
    let Buf (m : MachineData) (a : BitVec 64) (n s : Nat) : Prop :=
      Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n (rspOf m - BitVec.ofNat 64 s) (s + 8)
    let rc : BitVec 64 := (Labels.label roundConstantsLabel).toBitVec
    let Frame (m : MachineData) (w s : Nat) : Prop :=
      StackOk m s ∧ Buf m rc 192 s ∧ Buf m (reg m .rdi) w s
    let Pre (m : MachineData) : Prop :=
      Frame m 61 3088 ∧ Buf m (reg m .rsi) 20 3088 ∧ Buf m (reg m .rdx) 24 3088 ∧
        Buf m (reg m .rcx) 20 3088 ∧ Buf m (reg m .r9) 800 3088 ∧
        Apart (reg m .rdi) 61 (reg m .rsi) 20 ∧ Apart (reg m .rdi) 61 (reg m .rdx) 24 ∧
        Apart (reg m .rdi) 61 (reg m .rcx) 20 ∧ Apart (reg m .rdi) 61 (reg m .r9) 800 ∧
        Apart (reg m .rsi) 20 (reg m .rdx) 24 ∧ Apart (reg m .rsi) 20 (reg m .rcx) 20 ∧
        Apart (reg m .rdx) 24 (reg m .rcx) 20 ∧
        BytesAt m.dmem rc (LeanVM.Parameters.keccakRC.flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∧
        Apart rc 192 (reg m .rdi) 61 ∧
        GotAt m 3088 [(reg m .rdi, 61), (reg m .rsi, 20), (reg m .rdx, 24), (reg m .rcx, 20), (reg m .r9, 800)] ["memcpy", "memset"]
    let fs : List (List Directive × Nat) :=
      (Sphincs.WotsLeaf.code, kw) :: (Common.Hash.code, kh) :: (Common.Update.code, ku) ::
        (Common.Finalize.code, kf) :: (Common.Memcpy.code, kc) :: (Common.Memset.code, ks) ::
        [(Common.KeccakF.code, kk)]
    Takes kw fs (fun _ => 61) 3088 Pre
      (fun m => if (_root_.Sphincs.digits (bytesOf m.dmem (reg m .rsi) 20)
            ((bytesOf m.dmem (reg m .rdx) 1).getD 0 0).toNat
            (HashSig.ofBigEndian (bytesOf m.dmem (reg m .rdx + 8#64) 8).reverse)
            (HashSig.ofBigEndian (bytesOf m.dmem (reg m .rdx + 16#64) 4).reverse)
            (bytesOf m.dmem (reg m .rcx) 20)
            (HashSig.bigEndian 4 (reg m .r8).toNat)).sum = _root_.Sphincs.targetSum
        then (if 8 ∣ (rspOf m).toNat then 1659025 else 2239278) +
            5 * (40 - (_root_.Sphincs.digits (bytesOf m.dmem (reg m .rsi) 20)
              ((bytesOf m.dmem (reg m .rdx) 1).getD 0 0).toNat
              (HashSig.ofBigEndian (bytesOf m.dmem (reg m .rdx + 8#64) 8).reverse)
              (HashSig.ofBigEndian (bytesOf m.dmem (reg m .rdx + 16#64) 4).reverse)
              (bytesOf m.dmem (reg m .rcx) 20)
              (HashSig.bigEndian 4 (reg m .r8).toNat)).count 15)
        else 7077) := by
  intro Takes Buf rc Frame Pre fs m hm
  have hm' : WPre m := hm
  exact wFinalAux (wExact hc hs hk hh hu hf hw ht)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (fun m hm => wCost_eq m hm) m hm'

end WotsLeaf

/-! Lane C2 composition patch (SORRY-7/8/12): rich Abs, digit-bridge
interfaces, and the conditional composition skeleton. Append after
`end WotsLeaf` of the final section (reopens the namespace, like the
lane C helpers). Everything here is sorry-free; the remaining work is
exactly the hypotheses of `wExactComp` / `wChainComp` / `wEncComp`
(segment `check`s for head/tail, the hash call, and the
functional digit bridge; step/leaf segment work is lane D below),
stated as `Prop` interfaces below so no
`sorry` is introduced. Directive indices are lane A's proved label
map: tail `.LWotsLeaf_22` 247, head `.LWotsLeaf_4` 261, step
`.LWotsLeaf_6` 279, none `.LWotsLeaf_24` 603, leaf `.LWotsLeaf_23` 618. -/
namespace WotsLeaf
open NativeRustcX64 NativeRustcX64.Sym
open _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime

variable [Host]

/- Ronde 2 integrasi: the `local irreducible` above ended with the
first `end WotsLeaf`; repeat it here so `wExactComp` (which mentions
`wCost`) does not whnf-evaluate `Sphincs.digits`. -/
attribute [local irreducible] _root_.Sphincs.digits

/-! ## Rich geometry: digit `x` as var 14, chain index `i` as var 15
(tfGeo pattern; avoids 1-byte slot `check` unknowns for the digit). -/

def wv' (m : MachineData) (i x : Nat) : Nat → BitVec 64 :=
  fun j => if j = 14 then BitVec.ofNat 64 x
    else if j = 15 then BitVec.ofNat 64 i
    else if j = 16 then wordAt m (reg m .r9 + BitVec.ofNat 64 (20 * i))
    else if j = 17 then wordAt m (reg m .r9 + BitVec.ofNat 64 (20 * i + 8))
    else if j = 18 then wordAt m (reg m .r9 + BitVec.ofNat 64 (20 * i + 16))
    else wv m j

def wGeoF' (m : MachineData) (i x : Nat) : Geo :=
  ⟨(wGeoF m).regions, wv' m i x, (wGeoF m).ro⟩

def wShF' : Shape := { wShF with bounds := [(14, 16), (15, 40)] }

theorem wGeoF'_ok {m : MachineData} (hm : WPre m) {i x : Nat}
    (hi : i < 40) (hx : x < 16) : (wGeoF' m i x).Ok wShF' := by
  have h := wGeoF_ok hm
  refine ⟨h.sizes, h.ro, h.noWrap, h.apart, h.labels, ⟨?_, ?_, trivial⟩,
    h.aliases, h.gots⟩
  · have e : ((wv' m i x) 14).toNat = x := by
      simp [wv', Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
    show ((wv' m i x) 14).toNat < 16
    omega
  · have e : ((wv' m i x) 15).toNat = i := by
      simp [wv', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    show ((wv' m i x) 15).toNat < 40
    omega

/-! ## Rich Abs. Slots: digit byte frame 8+i (`ptr 0 (688+i)`, 1 byte,
value var 14), key ptr 760, out ptr 864, seed ptr 872, sig ptr 1032,
step counter 768, hasher pos 1744 (step, hasher 1408+336) / 2576
(leaf, hasher 2240+336). Pos slots are post-call facts (from `Fill`),
never part of a call's surviving `A'`. -/

def wDigitSlot (i : Nat) : Write := ⟨0, 688 + i, 1, .var 14⟩

def wRichSlots (i : Nat) : List Write :=
  wDigitSlot i :: ⟨0, 784, 8, .lit i⟩ :: ⟨0, 792, 8, .var 16⟩ ::
    ⟨0, 800, 8, .var 17⟩ :: ⟨0, 808, 4, .var 18⟩ ::
    ⟨0, 816, 8, .lit (5 * i)⟩ :: ⟨0, 760, 8, .ptr 5 0⟩ :: ⟨0, 864, 8, .ptr 4 0⟩ ::
    ⟨0, 872, 8, .ptr 6 0⟩ :: ⟨0, 1032, 8, .ptr 2 0⟩ :: wSaved ++ wGotF

def wHeadRich (i x : Nat) : Abs :=
  ⟨[(.rax, .lit i), (.rbx, .label "memset"), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)], wRichSlots i⟩

def wTailRich (i x : Nat) : Abs :=
  ⟨[(.rbx, .label "memset"), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)], wRichSlots i⟩

def wStepRich (t i x : Nat) : Abs :=
  ⟨[(.r13, .lit t), (.rbx, .label "memset"), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 768, 8, .lit t⟩ :: wRichSlots i⟩

/-- Step Abs at a call site: RSP 672 (call instruction executed),
caller argument registers supplied by the segment. -/
def wStepCall (t i x : Nat) (args : List (Reg64 × Sym)) : Abs :=
  ⟨args ++ [( .r13, .lit t), (.rbx, .label "memset"),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 768, 8, .lit t⟩ :: wRichSlots i⟩

def wLeafRich : Abs :=
  ⟨[(.rbx, .label "memset"), (.r12, .label "memcpy"), (.rsp, .ptr 0 680)],
   ⟨0, 864, 8, .ptr 4 0⟩ :: ⟨0, 1032, 8, .ptr 2 0⟩ :: wSaved ++ wGotF⟩

def wLeafCall (args : List (Reg64 × Sym)) : Abs :=
  ⟨args ++ [( .rbx, .label "memset"), (.r12, .label "memcpy"),
    (.rsp, .ptr 0 672)],
   ⟨0, 864, 8, .ptr 4 0⟩ :: ⟨0, 1032, 8, .ptr 2 0⟩ :: wSaved ++ wGotF⟩

/-- Survive/winOk/slotsIn for every call window of step and leaf,
checked on the rich Abs (representative indices; the pattern is
index-independent as long as `688 + i < 1040`). -/
theorem wSurviveStepMemset344 :
    (survive [(0, 1208, 1552)]
      (wStepCall 0 0 0 [( .rdi, .ptr 0 1208), (.rsi, .lit 0), (.rdx, .lit 344)])
      (wStepRich 0 0 0) && winOk wShF' [(0, 1208, 1552)] &&
      slotsIn wShF' (wStepCall 0 0 0
        [( .rdi, .ptr 0 1208), (.rsi, .lit 0), (.rdx, .lit 344)])) = true := by
  decide +kernel

theorem wSurviveStepMemcpy200 :
    (survive [(0, 2008, 2208)]
      (wStepCall 0 0 0 [( .rdi, .ptr 0 2008), (.rsi, .ptr 0 1208), (.rdx, .lit 200)])
      (wStepRich 0 0 0) && winOk wShF' [(0, 2008, 2208)]) = true := by
  decide +kernel

theorem wSurviveStepMemset136 :
    (survive [(0, 1040, 1176)]
      (wStepCall 0 0 0 [( .rdi, .ptr 0 1040), (.rsi, .lit 0), (.rdx, .lit 136)])
      (wStepRich 0 0 0) && winOk wShF' [(0, 1040, 1176)]) = true := by
  decide +kernel

theorem wSurviveStepMemcpy62 :
    (survive [(0, 1040, 1102)]
      (wStepCall 0 0 0 [( .rdi, .ptr 0 1040), (.rsi, .ptr 0 1408), (.rdx, .lit 62)])
      (wStepRich 0 0 0) && winOk wShF' [(0, 1040, 1102)]) = true := by
  decide +kernel

theorem wSurviveStepKeccak :
    (survive [(0, 384, 672), (0, 1040, 1240)]
      (wStepCall 0 0 0 [( .rdi, .ptr 0 1040)])
      (wStepRich 0 0 0) && winOk wShF' [(0, 384, 672), (0, 1040, 1240)]) = true := by
  decide +kernel

theorem wSurviveLeafMemcpy800 :
    (survive [(0, 1208, 2008)]
      (wLeafCall [( .rdi, .ptr 0 1208), (.rsi, .ptr 2 0), (.rdx, .lit 800)])
      wLeafRich && winOk wShF' [(0, 1208, 2008)] &&
      slotsIn wShF' (wLeafCall
        [( .rdi, .ptr 0 1208), (.rsi, .ptr 2 0), (.rdx, .lit 800)])) = true := by
  decide +kernel

theorem wSurviveLeafMemset344 :
    (survive [(0, 2240, 2584)]
      (wLeafCall [( .rdi, .ptr 0 2240), (.rsi, .lit 0), (.rdx, .lit 344)])
      wLeafRich && winOk wShF' [(0, 2240, 2584)]) = true := by
  decide +kernel

theorem wSurviveLeafUpdate :
    (survive [(0, 272, 672), (0, 2240, 2584)]
      (wLeafCall [( .rdi, .ptr 0 2240)])
      wLeafRich && winOk wShF' [(0, 272, 672), (0, 2240, 2584)]) = true := by
  decide +kernel

/-- Finalize writes the 32-byte digest at frame 2208 (`callFi` o=2208,
`2208 + 32 ≤ 3096`); the epilogue then copies 61 bytes to the output. -/
theorem wSurviveLeafFinalize :
    (survive [(0, 0, 672), (0, 2208, 2240)]
      (wLeafCall [( .rdi, .ptr 0 2208), (.rsi, .ptr 0 2240)])
      wLeafRich && winOk wShF' [(0, 0, 672), (0, 2208, 2240)]) = true := by
  decide +kernel

/-! ## Digit bridge: proved core + exact interfaces

Proved: `targetSum = 375`, so the E3 `jne` condition is
`sum ≠ 375` iff the some-branch condition fails. Interfaces: the
66-byte hash input at frame 1560 (`ptr 0 2240`), the E2 nibbles at
frame 1560..1599 after E3 (`ptr 0 (2240+i)`, matching `wSumC` loads),
and the E3 branch resolution. Their proofs need the functional
`Spec` of `hash` plus E0/E2 segment semantics — not composition. -/

theorem wTargetSum : _root_.Sphincs.targetSum = 375 := by decide +kernel

theorem wJneIff (ds : List Nat) :
    (ds.sum ≠ 375) ↔ ¬ ds.sum = _root_.Sphincs.targetSum := by
  rw [wTargetSum]

/-- `digitsOf` is exactly `base2b` of the keccak of the 66-byte input
(seed 20 ‖ address 22 ‖ message 20 ‖ counter 4): the functional half
of the digit bridge. The machine half is `WInput66` + the hash
`Spec` + `WDigitsAt`. -/
theorem wDigitsOf_eq (m : MachineData) :
    digitsOf m = HashSig.base2b
      (HashSig.keccak (bytesOf m.dmem (reg m .rsi) 20 ++
        HashSig.address ((bytesOf m.dmem (reg m .rdx) 1).getD 0 0).toNat
          (HashSig.ofBigEndian (bytesOf m.dmem (reg m .rdx + 8#64) 8).reverse)
          7
          (HashSig.ofBigEndian (bytesOf m.dmem (reg m .rdx + 16#64) 4).reverse) ++
        bytesOf m.dmem (reg m .rcx) 20 ++
        HashSig.bigEndian 4 (reg m .r8).toNat)) 4 40 := by
  simp only [digitsOf, _root_.Sphincs.digits, _root_.Sphincs.chainCount]

/-- E0 builds the 66-byte input `seed ‖ address ‖ message ‖ counter`
at `F + 2240`: seed 20 (region 2), address 22, message 20 (region 4
of `wGeoE`), counter `bigEndian 4`. The address bytes are the one
part whose construction (layer/tree/leaf/chain/hash fields) must be
read off the E0 segment; everything else is pinned here. -/
def WInput66 (m₀ : MachineData) : Prop :=
  ∀ m : MachineData, Sat (wGeoE m₀) wE0 m → Fr m₀ (WR m₀) m →
    ∃ addr : List UInt8, addr.length = 22 ∧
      bytesOf m.dmem (lowOf m₀ 3088 + BitVec.ofNat 64 2240) 66 =
        bytesOf m₀.dmem (reg m₀ .rsi) 20 ++ addr ++
          bytesOf m₀.dmem (reg m₀ .rcx) 20 ++
          HashSig.bigEndian 4 (reg m₀ .r8).toNat

/-- After E3 the digit bytes at `F + 2240 + i` are `digitsOf m₀`
(E2 nibbles of the hash output, in order). -/
def WDigitsAt (m₀ : MachineData) : Prop :=
  ∀ m : MachineData, Sat (wGeoE m₀) wE3 m → Fr m₀ (WR m₀) m →
    ∀ i < 40, ∃ b : UInt8,
      m.dmem.get? (lowOf m₀ 3088 + BitVec.ofNat 64 (2240 + i)) = some b ∧
        b.toNat = (digitsOf m₀).getD i 0

/-- The E3 `jne .LWotsLeaf_24` resolves on the digit sum: taken
(pc 603) iff `sum ≠ 375`, fallthrough (pc 165) iff `sum = 375`.
Consumed via the post-pc of the encoding run in `wExactComp`. -/
def WSumBranch (m₀ : MachineData) : Prop :=
  ∀ (e : Env) (next : Int64) (st : MachineState),
    PcOk e (.cond wSumC ".LWotsLeaf_24") next st →
    (st.pc = Host.addrOf 603 ↔ (digitsOf m₀).sum ≠ 375) ∧
      (st.pc = next ↔ (digitsOf m₀).sum = 375)

/-! ## Totals (with the +1 pre-E2 nopalign: base 7067 / none 7077) -/

theorem wEncTotal : 43 + 6714 + 2 + 20 * 10 + 108 = 7067 := by decide

theorem wNoneTotal : 43 + 6714 + 2 + 20 * 10 + 108 + 10 = 7077 := by decide

theorem wSomeTotal {F : Nat} {ds : List Nat}
    (h15 : ∀ x ∈ ds, x ≤ 15) (hlen : ds.length = 40) (hsum : ds.sum = 375) :
    7067 + 81 + (ds.map fun x =>
        26 + ((if x = 15 then 0 else 5) + (15 - x) * stepCost F)).sum +
      leafCost F = someCost F (ds.count 15) := by
  have hmap : ∀ (g : Nat → Nat) (l : List Nat),
      (l.map fun x => 26 + g x).sum = l.length * 26 + (l.map g).sum := by
    intro g l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  rw [hmap _ ds, hlen, chain_steps ds (stepCost F) h15 hlen hsum]
  unfold someCost
  omega

/-! ## Cost-indexed iteration (pc may change at the last step) -/

def wCostSum (cost : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, r + 1 => cost i + wCostSum cost (i + 1) r

theorem wCostSum_congr {c₁ c₂ : Nat → Nat} (h : ∀ i, c₁ i = c₂ i) :
    ∀ (i r : Nat), wCostSum c₁ i r = wCostSum c₂ i r
  | _, 0 => rfl
  | i, r + 1 => by
      show c₁ i + wCostSum c₁ (i + 1) r = c₂ i + wCostSum c₂ (i + 1) r
      rw [h i, wCostSum_congr h (i + 1) r]

theorem wCostSum_shift {c : Nat → Nat} :
    ∀ (r i : Nat), wCostSum c i r = wCostSum (fun k => c (i + k)) 0 r
  | 0, _ => rfl
  | r + 1, i => by
      have ih : wCostSum c (i + 1) r = wCostSum (fun k => c (i + 1 + k)) 0 r :=
        wCostSum_shift r (i + 1)
      unfold wCostSum
      rw [ih, wCostSum_shift r 1]
      exact congrArg (c i + ·) (wCostSum_congr (fun k => by
        rw [show i + 1 + k = i + (1 + k) from by omega]) 0 r)

theorem wCostSum_map {f : Nat → Nat} :
    ∀ (r : Nat) (ds : List Nat), ds.length = r →
      wCostSum (fun i => f (ds.getD i 0)) 0 r = (ds.map f).sum
  | 0, [], _ => rfl
  | 0, _ :: _, h => by cases h
  | _ + 1, [], h => by cases h
  | r + 1, x :: ds, h => by
      have hlen : ds.length = r := by
        simpa using h
      show f ((x :: ds).getD 0 0) +
          wCostSum (fun i => f ((x :: ds).getD i 0)) 1 r =
        ((x :: ds).map f).sum
      have hshift : wCostSum (fun i => f ((x :: ds).getD i 0)) 1 r =
          wCostSum (fun i => f (ds.getD i 0)) 0 r := by
        rw [wCostSum_shift r 1]
        exact wCostSum_congr (fun i => by rw [show 1 + i = i + 1 from Nat.add_comm 1 i]; simp only [List.getD_cons_succ]) 0 r
      rw [hshift, wCostSum_map r ds hlen]
      rfl

theorem wRunCosts {I : MachineState → Prop} {P : Nat → MachineData → Prop}
    {pc : Nat → Int64} {cost : Nat → Nat}
    (step : ∀ i m, P i m →
      Run I (fun st => P (i + 1) st.data ∧ st.pc = pc (i + 1)) (cost i)
        ⟨m, pc i⟩) :
    ∀ (r i : Nat) (m : MachineData), P i m →
      Run I (fun st => P (i + r) st.data ∧ st.pc = pc (i + r))
        (wCostSum cost i r) ⟨m, pc i⟩
  | 0, i, m, hm => ⟨hm, rfl⟩
  | r + 1, i, m, hm => by
      refine (step i m hm).seq (wCostSum cost (i + 1) r) (fun st h => ?_) rfl
      obtain ⟨m', pc'⟩ := st
      obtain ⟨h1, rfl⟩ := h
      have := wRunCosts step r (i + 1) m' h1
      refine Run.mono (fun _ h => h) (fun st h => ⟨?_, ?_⟩) _ _ this
      · have e : i + 1 + r = i + (r + 1) := by omega
        rw [e] at h
        exact h.1
      · have e : i + 1 + r = i + (r + 1) := by omega
        rw [e] at h
        exact h.2

/-! ## SORRY-7/8 interfaces: lane D versions below

The lane C2 `WStepRunProp`/`WLeafRunProp` interfaces that stood here
are superseded by lane D's `WStepRunPropD`/`WLeafRunPropD` (proved
below as `wStepRunD`/`wLeafRunD`): `C` must cover the callees
(`AtL`, not just `At wCode`), the step pos slot is 1544 (not 1744),
the geometry carries the step counter as var 19 (`wGeoD`), and the
leaf cost is `leafCostD m₀ = leafCost (lowOf m₀ 3088).toNat` with the
`memcpy` 800 source at frame 2240. The rich Abs above
(`wStepRich`/`wLeafRich`, sig-word vars 16/17/18) remain only as the
head/tail interface of `WChainStepProp`/`wChainComp`; transferring
head → `wStepD` and `wTailD` → tail (lane D `wHeadD`/`wTailD`, no
segment checks yet) is the remaining chain work. -/

/-! ## Chain composition: 40 digits, head 261 → leaf 618 -/

/-- Per-chain run (head 13 + extra + `(15-x)` steps + tail 13
= `26 + extra`), the hypothesis `wChainComp` consumes. Proving it
from `WStepRunPropD` + head/tail segment `check`s + `runIter` for the
inner steps is the remaining chain work. -/
def WChainStepProp {kw : Nat} (C : Int64 → Prop) (m₀ : MachineData)
    (ds : List Nat) : Prop :=
  ∀ (i : Nat) (m : MachineData), i < 40 →
    Sat (wGeoF' m₀ i (ds.getD i 0))
      (wHeadRich i (ds.getD i 0)) m → Fr m₀ (WR m₀) m →
    Run (In C m₀ (WR m₀))
      (fun st => (Sat (wGeoF' m₀ (i + 1) (ds.getD (i + 1) 0))
            (wHeadRich (i + 1) (ds.getD (i + 1) 0)) st.data ∧
          Fr m₀ (WR m₀) st.data) ∧
        st.pc = Host.addrOf (kw + (if i + 1 = 40 then 618 else 261)))
      (26 + ((if ds.getD i 0 = 15 then 0 else 5) +
        (15 - ds.getD i 0) * stepCost (lowOf m₀ 3088).toNat))
      ⟨m, Host.addrOf (kw + 261)⟩

/-- Bounded variant: the step hypothesis is only needed below `r`
(the last chain step lands on the leaf, not on another head). -/
theorem wRunCostsB {I : MachineState → Prop} {P : Nat → MachineData → Prop}
    {pc : Nat → Int64} {cost : Nat → Nat} :
    ∀ (r i : Nat) (m : MachineData), P i m →
      (∀ k, k < r → ∀ m, P (i + k) m →
        Run I (fun st => P (i + k + 1) st.data ∧ st.pc = pc (i + k + 1))
          (cost (i + k)) ⟨m, pc (i + k)⟩) →
      Run I (fun st => P (i + r) st.data ∧ st.pc = pc (i + r))
        (wCostSum cost i r) ⟨m, pc i⟩
  | 0, i, m, hm, _ => ⟨hm, rfl⟩
  | r + 1, i, m, hm, hstep => by
      have hm0 : P (i + 0) m := hm
      have h0 := hstep 0 (by omega) m hm0
      refine h0.seq (wCostSum cost (i + 1) r) (fun st h => ?_) rfl
      obtain ⟨m', pc'⟩ := st
      obtain ⟨h1, rfl⟩ := h
      have h1' : P (i + 1) m' := h1
      have hrest : Run I
          (fun st => P (i + (r + 1)) st.data ∧ st.pc = pc (i + (r + 1)))
          (wCostSum cost (i + 1) r) ⟨m', pc (i + 1)⟩ :=
        Run.mono (fun _ h => h)
          (fun st h => by
            have e : i + 1 + r = i + (r + 1) := by omega
            rw [e] at h
            exact h)
          _ _ (wRunCostsB r (i + 1) m' h1'
            (fun k hk m'' hm'' => by
              have hrun := hstep (k + 1) (by omega) m''
                (by rw [show i + (k + 1) = i + 1 + k from by omega]; exact hm'')
              rw [show i + (k + 1) = i + 1 + k from by omega] at hrun
              exact hrun))
      exact hrest

/-! ## Replacement statements SORRY-7/8 as interfaces

`wStepRunD`/`wLeafRunD` below are the proved step/leaf runs; this
is the chain composition over the head interface. -/

attribute [local irreducible]
  _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime.Run

theorem wChainComp {kw : Nat} {C : Int64 → Prop} {m₀ : MachineData}
    {ds : List Nat} {cost : Nat → Nat}
    (hstep : ∀ (i : Nat) (m : MachineData), i < 40 →
      Sat (wGeoF' m₀ i (ds.getD i 0)) (wHeadRich i (ds.getD i 0)) m →
      Fr m₀ (WR m₀) m →
      Run (In C m₀ (WR m₀))
        (fun st => (Sat (wGeoF' m₀ (i + 1) (ds.getD (i + 1) 0))
              (wHeadRich (i + 1) (ds.getD (i + 1) 0)) st.data ∧
            Fr m₀ (WR m₀) st.data) ∧
          st.pc = Host.addrOf (kw + (if i + 1 = 40 then 618 else 261)))
        (cost i) ⟨m, Host.addrOf (kw + 261)⟩)
    {m : MachineData}
    (hm : Sat (wGeoF' m₀ 0 (ds.getD 0 0))
      (wHeadRich 0 (ds.getD 0 0)) m)
    (h0 : Fr m₀ (WR m₀) m) :
    Run (In C m₀ (WR m₀))
      (fun st => (Sat (wGeoF' m₀ 40 (ds.getD 40 0))
            (wHeadRich 40 (ds.getD 40 0)) st.data ∧
          Fr m₀ (WR m₀) st.data) ∧ st.pc = Host.addrOf (kw + 618))
      (wCostSum cost 0 40)
      ⟨m, Host.addrOf (kw + 261)⟩ := by
  have h : Run (In C m₀ (WR m₀))
      (fun st => (Sat (wGeoF' m₀ (0 + 40) (ds.getD (0 + 40) 0))
            (wHeadRich (0 + 40) (ds.getD (0 + 40) 0)) st.data ∧
          Fr m₀ (WR m₀) st.data) ∧
        st.pc = Host.addrOf (kw + (if 0 + 40 = 40 then 618 else 261)))
      (wCostSum cost 0 40)
      ⟨m, Host.addrOf (kw + (if 0 = 40 then 618 else 261))⟩ :=
    @wRunCostsB _ (In C m₀ (WR m₀))
      (fun i m => Sat (wGeoF' m₀ i (ds.getD i 0))
        (wHeadRich i (ds.getD i 0)) m ∧ Fr m₀ (WR m₀) m)
      (fun i => Host.addrOf (kw + (if i = 40 then 618 else 261)))
      cost 40 0 m ⟨hm, h0⟩
      (fun k hk m' hm' => by
        simp only [Nat.zero_add] at hm' ⊢
        have hrun := hstep k m' hk hm'.1 hm'.2
        rw [if_neg (show ¬ k = 40 by omega)]
        refine Run.mono (fun _ h => h) (fun st h => ⟨⟨h.1.1, h.1.2⟩, ?_⟩) _ _ hrun
        by_cases h1 : k + 1 = 40
        · rw [if_pos h1] at h ⊢; exact h.2
        · rw [if_neg h1] at h ⊢; exact h.2)
  refine Run.mono (fun _ h => h) (fun st h => ⟨h.1, ?_⟩) _ _ h
  rw [if_pos (show 0 + 40 = 40 from rfl)] at h
  exact h.2

/-! ## Whole-function skeleton (SORRY-12)

`hEnc` is E0 (43) + hash call (6714, `hhExact` conjoined with the
`exact_time` hash component via `runAnd`/`run_of_repeat`, lane C §6)
+ pre-E2 (2) + E2 induction (200) + E3 (108) = 7067, ending at the
branch-resolved pc. `hNone` is E4 (10) + `wDoneOf`; `hSome` is F0
(81) + `wChainComp` + leaf. The branch on the digit sum and the
total arithmetic are proved here. -/

attribute [local semireducible]
  _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime.Run

theorem wExactComp {kw : Nat} {C : Int64 → Prop} {m₀ : MachineData}
    {ds : List Nat} {N : Nat}
    (htotSome : ds.sum = 375 → 7067 + N = wCost m₀)
    (htotNone : ds.sum ≠ 375 → 7067 + 10 = wCost m₀)
    (hEnc : Run (In C m₀ (WR m₀))
      (fun st => (Sat (wGeoE m₀) wE3 st.data ∧ Fr m₀ (WR m₀) st.data) ∧
        st.pc = Host.addrOf (kw + (if ds.sum = 375 then 165 else 603)))
      7067 ⟨m₀, Host.addrOf kw⟩)
    (hNone : ∀ m : MachineData, Sat (wGeoE m₀) wE3 m → Fr m₀ (WR m₀) m →
      ds.sum ≠ 375 →
      Run (In C m₀ (WR m₀)) (Done (WR m₀) m₀) 10
        ⟨m, Host.addrOf (kw + 603)⟩)
    (hSome : ∀ m : MachineData, Sat (wGeoE m₀) wE3 m → Fr m₀ (WR m₀) m →
      ds.sum = 375 →
      Run (In C m₀ (WR m₀)) (Done (WR m₀) m₀) N
        ⟨m, Host.addrOf (kw + 165)⟩) :
    Run (In C m₀ (WR m₀)) (Done (WR m₀) m₀) (wCost m₀)
      ⟨m₀, Host.addrOf kw⟩ := by
  by_cases hsum : ds.sum = 375
  · have hP : ∀ st : MachineState,
        ((Sat (wGeoE m₀) wE3 st.data ∧ Fr m₀ (WR m₀) st.data) ∧
          st.pc = Host.addrOf (kw + (if ds.sum = 375 then 165 else 603))) →
        Run (In C m₀ (WR m₀)) (Done (WR m₀) m₀) N st := by
      intro st h
      obtain ⟨m', pc'⟩ := st
      obtain ⟨⟨h1, h2⟩, hpc⟩ := h
      rw [if_pos hsum] at hpc
      subst hpc
      exact hSome m' h1 h2 hsum
    exact Run.cast (htotSome hsum) (@Run.bind _ _ _ _ _ hP 7067 _ hEnc)
  · have hP : ∀ st : MachineState,
        ((Sat (wGeoE m₀) wE3 st.data ∧ Fr m₀ (WR m₀) st.data) ∧
          st.pc = Host.addrOf (kw + (if ds.sum = 375 then 165 else 603))) →
        Run (In C m₀ (WR m₀)) (Done (WR m₀) m₀) 10 st := by
      intro st h
      obtain ⟨m', pc'⟩ := st
      obtain ⟨⟨h1, h2⟩, hpc⟩ := h
      rw [if_neg hsum] at hpc
      subst hpc
      exact hNone m' h1 h2 hsum
    exact Run.cast (htotNone hsum) (@Run.bind _ _ _ _ _ hP 7067 _ hEnc)

end WotsLeaf

/-! Lane C composition helpers (index-free; appended after `end WotsLeaf`
now part of the section: lane D uses `callCp'`/`callKf'`/`wDoneOf`). -/
namespace WotsLeaf
open NativeRustcX64 NativeRustcX64.Sym
open _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime

variable [Host]

/-- Hash cost at the actual call site: call-state RSP `F + 672`, so
`hhExact`'s `a = rsp - 360 = F + 312` (not `F + 1208` as in `hh66`;
the number is the same because 66/70 are not multiples of 8). -/
theorem hh66' (F : Nat) : hhCost (F + 312) (F + 2240) 66 = 6714 := by
  have hs : stCost (F + 312 + 66) (136 - 66) = 291 := by
    unfold stCost
    rw [ite_neg (by decide), ite_neg (by omega)]
  unfold hhCost
  rw [hs, cpSmall (by decide) (by decide)]

/-- Finalize cost at the actual call site: call-state RSP `F + 672`, so
`fiExact`'s `a = rsp - 376 = F + 296` (not `F + 2208` as in `fi26`;
same number, alignment iff `8 ∣ F` either way). -/
theorem fi26' (F : Nat) :
    fiCost (F + 296) (F + 2240) 26 = if 8 ∣ F then 6443 else 7793 := by
  have c200 : cpCost (F + 296 + 144) (F + 2240) 200 =
      if 8 ∣ F then 137 else 1013 := by
    unfold cpCost
    rw [ite_neg (by decide)]
    have h : (8 ∣ F + 296 + 144 ∧ 8 ∣ F + 2240 ∧ 8 ∣ 200) ↔ 8 ∣ F := by omega
    simp only [h]
  unfold fiCost
  rw [c200, stEval (by decide) (by decide) (by omega : 8 ∣ F + 296 + 8 ↔ 8 ∣ F),
    cpSmall (by decide) (by decide)]
  by_cases hF : 8 ∣ F <;> simp [hF]

/-- A stack window is inside the confinement region. -/
theorem wWinStack {m₀ : MachineData} {G : Geo} {lo hi : Nat}
    (hG : G.regions = (lowOf m₀ 3088, 3096) :: G.regions.tail)
    (hhi : hi ≤ 3088) (hnw : (lowOf m₀ 3088).toNat + 3096 ≤ 2 ^ 64)
    (p : BitVec 64) (hp : Win G.regions [(0, lo, hi)] p) : WR m₀ p := by
  refine .inr ?_
  rw [hG] at hp
  have h := winLow (n := 3088) (by omega) (by simp [Nat.ble_eq, hhi]) p hp
  rw [inRange_iff (by omega)] at h ⊢
  omega

/-- `doneOf` for `wv` vars: `doneOf` needs `G.vars = mv m₀ i`, but
`wv m₀` differs from `mv m₀ 0` at 12/13. Only vars 5-11 are used. -/
theorem wDoneOf {G : Geo} {e : Env} {next : Int64} {R : BitVec 64 → Prop}
    {m₀ : MachineData} {st : MachineState}
    (hv : ∀ j, 5 ≤ j → j ≤ 11 → G.vars j = mv m₀ 0 j)
    (ho : G.base 0 + BitVec.ofInt 64 3096 = rspOf m₀ + 8#64)
    (he : e.vars 11 = (retOf m₀).toBitVec)
    (h : Sat G wOut st.data) (hf : Fr m₀ R st.data)
    (hpc : PcOk e (.ret (.var 11)) next st) : Done R m₀ st := by
  refine ⟨hpc.trans ?_, ?_, fun r hr => ?_, hf.same, hf.kept⟩
  · show Int64.ofBitVec (e.vars 11) = _
    rw [he]
    exact Int64.ofBitVec_toBitVec _
  · exact (h.regs .rsp _ rfl).trans ho
  · have key : ∀ (r : Reg64) (j : Nat), 5 ≤ j → j ≤ 10 →
        mv m₀ 0 j = m₀.regs.get64 r →
        st.data.regs.get64 r = (Sym.var j).eval (G.env st.data 0) →
        st.data.regs.get64 r = m₀.regs.get64 r := by
      intro r j hj1 hj2 hmv hr
      rw [hr]
      show G.vars j = _
      rw [hv j hj1 (by omega), hmv]
    cases r <;> first
      | (cases hr; done)
      | exact key .rbx 5 (by decide) (by decide) rfl (h.regs .rbx _ rfl)
      | exact key .rbp 6 (by decide) (by decide) rfl (h.regs .rbp _ rfl)
      | exact key .r12 7 (by decide) (by decide) rfl (h.regs .r12 _ rfl)
      | exact key .r13 8 (by decide) (by decide) rfl (h.regs .r13 _ rfl)
      | exact key .r14 9 (by decide) (by decide) rfl (h.regs .r14 _ rfl)
      | exact key .r15 10 (by decide) (by decide) rfl (h.regs .r15 _ rfl)

/-- Two runs of the same length from the same state conjoin. This is
how an `exact_time` component (converted by `run_of_repeat` and
`Run.mono` to `In C`) is used genuinely alongside the internal
`Exact` for the same callee. -/
theorem runAnd {I P Q : MachineState → Prop} :
    ∀ (n : Nat) (s : MachineState), Run I P n s → Run I Q n s →
      Run I (fun st => P st ∧ Q st) n s
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | n + 1, _, h1, h2 =>
    ⟨h1.1, allMono (fun st h => runAnd n st h.1 h.2) _
      (allAnd _ h1.2 h2.2)⟩

/-- Iterate a step run `r` times (chain steps / outer chains). -/
theorem runIter {I : MachineState → Prop} {P : Nat → MachineData → Prop}
    {pc : Int64} {s : Nat}
    (step : ∀ t m, P t m → Run I (fun st => P (t + 1) st.data ∧ st.pc = pc)
      s ⟨m, pc⟩) :
    ∀ (r t : Nat) (m : MachineData), P t m →
      Run I (fun st => P (t + r) st.data ∧ st.pc = pc) (r * s) ⟨m, pc⟩
  | 0, t, m, hm => by
    simp only [Nat.zero_mul, Nat.add_zero]
    exact ⟨hm, rfl⟩
  | r + 1, t, m, hm => by
    refine Run.cast (by rw [Nat.succ_mul]; omega)
      ((step t m hm).seq (r * s) (fun st h => ?_) rfl)
    obtain ⟨m', pc'⟩ := st
    obtain ⟨h1, rfl⟩ := h
    have := runIter step r (t + 1) m' h1
    refine Run.mono (fun _ h => h) (fun st h => ⟨?_, h.2⟩) _ _ this
    have : t + 1 + r = t + (r + 1) := by omega
    rw [this] at h
    exact h.1

/-- `callCp` with the call-state RSP `z` bytes into the frame
(`callCp` hardcodes 288; wots calls sit at `z = 672`). -/
theorem callCp' {G : Geo} {Sh : Shape} {A A' : Abs} {m₀ : MachineData}
    (z : Nat) {C C' : Int64 → Prop}
    (ec : Exact (Labels.label "memcpy") C' MemcpyPre
      (fun m => InRange (reg m .rdi) (reg m .rdx).toNat)
      (fun m => cpCost (reg m .rdi).toNat (reg m .rsi).toNat (reg m .rdx).toNat))
    (hG : G.Ok Sh) {next : Int64} {e : Env} {st : MachineState} {R : BitVec 64 → Prop}
    (hpc : PcOk e (.call "memcpy") next st) (hm : Sat G A st.data) (h0 : Fr m₀ R st.data)
    {B : BitVec 64} {N d s n r lo : Nat} (h0B : G.regions[0]? = some (B, N))
    (hz : 288 ≤ z) (hN : z + 8 ≤ N)
    (hsp : rspOf st.data = B + BitVec.ofNat 64 z) (rd : (reg st.data .rdi).toNat = d)
    (rs : (reg st.data .rsi).toNat = s) (rn : (reg st.data .rdx).toNat = n)
    {B' : BitVec 64} {N' wl hi : Nat} (hB' : G.regions[r]? = some (B', N')) (hd : d = B'.toNat + lo)
    (hwl : wl ≤ lo) (hhi : lo + n ≤ hi) (hlo : hi ≤ N') (hsm : Mapped st.data.dmem (reg st.data .rsi) n) (hsn : s + n ≤ 2 ^ 64)
    (hds : d + n ≤ s ∨ s + n ≤ d) (hdr : d + n ≤ B.toNat + z ∨ B.toNat + (z + 8) ≤ d)
    (hR : ∀ p, Win G.regions [(r, wl, hi)] p → R p) (hC : ∀ pc, C' pc → C pc)
    (hc : (survive [(r, wl, hi)] A A' && winOk Sh [(r, wl, hi)] && slotsIn Sh A) = true) :
    Run (In C m₀ R) (fun st' => (Sat G A' st'.data ∧ Fr m₀ R st'.data) ∧ st'.pc = next)
      (cpCost d s n) st := by
  have hnw := hG.noWrap 0 B N h0B
  have hnw' := hG.noWrap r B' N' hB'
  obtain ⟨-, sk⟩ := spAt (n := 0) (r := z) hnw (hm.mapped 0 B N h0B)
    (by rw [hsp]; simp) (by omega)
  have ts : (rspOf st.data).toNat = B.toNat + z := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have ha : reg st.data .rdi = B' + BitVec.ofNat 64 lo := by
    apply BitVec.eq_of_toNat_eq
    by_cases hlt : B'.toNat + lo < 2 ^ 64
    · rw [rd, hd, toNat_add_ofNat _ _ hlt]
    · have := (reg st.data .rdi).isLt
      omega
  refine Run.cast (by rw [rd, rs, rn]) (callF ec hG hpc hm h0 ?_ ?_ hR hC hc)
  · refine ⟨sk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rn, ha]
      exact fun i hi => by rw [addr_add]; exact hm.mapped r B' N' hB' _ (by omega)
    · rw [rn]; exact hsm
    · unfold NoWrap; rw [rd, rn]; omega
    · unfold NoWrap; rw [rs, rn]; omega
    · unfold Apart; rw [rd, rn, rs]; exact hds
    · unfold Apart; rw [rd, rn, ts]; omega
  · intro p hp
    rw [rn] at hp
    exact inWin hB' (.head _) (by rw [rd]; omega) (by rw [rd]; omega) (by rw [rd]; omega) hp

/-- `callKf` with the call-state RSP `z` bytes into the frame
(`callKf` hardcodes 288; wots calls sit at `z = 672`). -/
theorem callKf' {G : Geo} {Sh : Shape} {A A' : Abs} {m₀ : MachineData}
    (z : Nat) {C C' : Int64 → Prop}
    (ek : Exact (Labels.label Common.KeccakF.entryLabel) C' KfPre KfR
      (fun _ => 6005))
    (hG : G.Ok Sh) {next : Int64} {e : Env} {st : MachineState} {R : BitVec 64 → Prop}
    (hpc : PcOk e (.call Common.KeccakF.entryLabel) next st) (hm : Sat G A st.data)
    (h0 : Fr m₀ R st.data)
    {B : BitVec 64} {N r lo : Nat} (h0B : G.regions[0]? = some (B, N))
    (hz : 288 ≤ z) (hN : z + 8 ≤ N)
    (hsp : rspOf st.data = B + BitVec.ofNat 64 z)
    {B' : BitVec 64} {N' : Nat} (hB' : G.regions[r]? = some (B', N'))
    (rd : reg st.data .rdi = B' + BitVec.ofNat 64 lo) (hlo : lo + 200 ≤ N')
    (hdr : B'.toNat + lo + 200 ≤ B.toNat + (z - 288) ∨ B.toNat + (z + 8) ≤ B'.toNat + lo)
    (hrm : Mapped m₀.dmem rcAt 192) (hrn : NoWrap rcAt 192) (hrB : Apart rcAt 192 B N)
    (hrd : B'.toNat + lo + 200 ≤ rcAt.toNat ∨ rcAt.toNat + 192 ≤ B'.toNat + lo)
    (hR : ∀ p, Win G.regions [(0, z - 288, z), (r, lo, lo + 200)] p → R p)
    (hC : ∀ pc, C' pc → C pc)
    (hc : (survive [(0, z - 288, z), (r, lo, lo + 200)] A A' &&
      winOk Sh [(0, z - 288, z), (r, lo, lo + 200)] && slotsIn Sh A) = true) :
    Run (In C m₀ R) (fun st' => (Sat G A' st'.data ∧ Fr m₀ R st'.data) ∧ st'.pc = next)
      6005 st := by
  have hnw := hG.noWrap 0 B N h0B
  have hnw' := hG.noWrap r B' N' hB'
  obtain ⟨sl, sk⟩ := spAt (n := 288) (r := z - 288) hnw (hm.mapped 0 B N h0B)
    (by rw [hsp, show z - 288 + 288 = z from by omega]) (by omega)
  have tsl : (lowOf st.data 288).toNat = B.toNat + (z - 288) := by
    rw [sl, toNat_add_ofNat _ _ (by omega)]
  have ta : (reg st.data .rdi).toNat = B'.toNat + lo := by
    rw [rd, toNat_add_ofNat _ _ (by omega)]
  unfold Apart at hrB
  refine callF ek hG hpc hm h0 ?_ ?_ hR hC hc
  · refine ⟨sk, ?_, ?_, ?_, fun i hi => h0.kept _ (hrm i hi), hrn, ?_, ?_⟩
    · rw [rd]
      exact fun i hi => by rw [addr_add]; exact hm.mapped r B' N' hB' _ (by omega)
    · unfold NoWrap; rw [ta]; omega
    · unfold Apart; rw [ta, tsl]; omega
    · unfold Apart; rw [tsl]; omega
    · unfold Apart; rw [ta]; omega
  · rintro p (hp | hp)
    · rw [rd] at hp
      exact inWin hB' (.tail _ (.head _))
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hp
    · exact inWin h0B (.head _) (by omega) (by omega) (by omega) hp

end WotsLeaf

/-! Lane D (SORRY-7/8 rich): corrected interfaces + segment checks.
Append after laneC2 patch (reopens namespace). -/
namespace WotsLeaf
open NativeRustcX64 NativeRustcX64.Sym
open _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime
variable [Host]

/-! ## Geometry with counter var 19 (t), digit var 14, chain var 15 -/
def wvD (m : MachineData) (i x t : Nat) : Nat → BitVec 64 :=
  fun j => if j = 19 then BitVec.ofNat 64 t else wv' m i x j
def wGeoD (m : MachineData) (i x t : Nat) : Geo :=
  ⟨(wGeoF m).regions, wvD m i x t, (wGeoF m).ro⟩
def wShD : Shape := { wShF with bounds := [(14, 16), (15, 40), (19, 15)] }
theorem wGeoD_ok {m : MachineData} (hm : WPre m) {i x t : Nat}
    (hi : i < 40) (hx : x < 16) (ht : t < 15) : (wGeoD m i x t).Ok wShD := by
  have h := wGeoF'_ok hm hi hx
  refine ⟨h.sizes, h.ro, h.noWrap, h.apart, h.labels, ⟨?_, ?_, ?_, trivial⟩,
    h.aliases, h.gots⟩
  · have e : ((wvD m i x t) 14).toNat = x := by
      simp [wvD, wv', Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
    show ((wvD m i x t) 14).toNat < 16; omega
  · have e : ((wvD m i x t) 15).toNat = i := by
      simp [wvD, wv', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    show ((wvD m i x t) 15).toNat < 40; omega
  · have e : ((wvD m i x t) 19).toNat = t := by
      simp [wvD, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega)]
    show ((wvD m i x t) 19).toNat < 15; omega

/-! ## Abs chain step. Base slots: key/out/seed/sig/saved/got.
Counter slot 768, pos slot 1544. -/
def wBaseSlots : List Write :=
  ⟨0, 784, 8, .var 15⟩ :: ⟨0, 816, 8, .bin .mul .W64 (.lit 5) (.var 15)⟩ ::
    ⟨0, 760, 8, .ptr 5 0⟩ :: ⟨0, 864, 8, .ptr 4 0⟩ :: ⟨0, 872, 8, .ptr 6 0⟩ ::
    ⟨0, 1032, 8, .ptr 2 0⟩ :: wSaved ++ wGotF
def wStepRegs (rsp : Int) : List (Reg64 × Sym) :=
  [(.rbx, .label "memset"), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
   (.rsp, .ptr 0 rsp)]
/-- Step entry 279: r13 = t (var 19), counter slot = t. -/
def wStepD : Abs :=
  ⟨(.r13, .var 19) :: wStepRegs 680, ⟨0, 768, 8, .var 19⟩ :: wBaseSlots⟩
/-- a1 call site 302: memset344 dst 1208. -/
def wStepA1Call : Abs :=
  ⟨[(.rdi, .ptr 0 1208), (.rsi, .lit 0), (.rdx, .lit 344), (.r13, .var 19)] ++
    wStepRegs 672, ⟨0, 768, 8, .var 19⟩ :: wBaseSlots⟩
/-- After memset: pos 1544 = 0 (Fill), r13 = t. -/
def wStepA2 : Abs :=
  ⟨(.r13, .var 19) :: wStepRegs 680,
   ⟨0, 1544, 8, .lit 0⟩ :: ⟨0, 768, 8, .var 19⟩ :: wBaseSlots⟩
/-- After a2 (pos 20, r15 = 20), at _8 365. -/
def wStepB : Abs :=
  ⟨(.r15, .lit 20) :: (.r13, .var 19) :: wStepRegs 680,
   ⟨0, 1544, 8, .lit 20⟩ :: ⟨0, 768, 8, .var 19⟩ :: wBaseSlots⟩
/-- After b: counter t+1, r13 = 22, rbp = addr src 882, at _9 377. -/
def wStepC1 : Abs :=
  ⟨[(.r15, .lit 20), (.r13, .lit 22), (.rbp, .ptr 0 882)] ++ wStepRegs 680,
   ⟨0, 1544, 8, .lit 20⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- c1 call site 391: memcpy22 dst 1428 src 882. -/
def wStepC1Call : Abs :=
  ⟨[(.rdi, .ptr 0 1428), (.rsi, .ptr 0 882), (.rdx, .lit 22), (.rbx, .lit 22),
    (.r15, .ptr 0 1428), (.r13, .lit 22), (.rbp, .ptr 0 882), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 20⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After memcpy22, at 392: rbx = 22 survives. -/
def wStepC1b : Abs :=
  ⟨[(.rbx, .lit 22), (.r15, .ptr 0 1428), (.r13, .lit 22), (.rbp, .ptr 0 882),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 20⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After c1b (pos 42, r15 = 42), at _13 372. -/
def wStepC2 : Abs :=
  ⟨[(.rbx, .lit 22), (.r15, .lit 42), (.r13, .lit 22), (.rbp, .ptr 0 882),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After c2 (r13 = 0, rbp = 904), at _14 451. rbx still 22. -/
def wStepD1 : Abs :=
  ⟨[(.rbx, .lit 22), (.r15, .lit 42), (.r13, .lit 0), (.rbp, .ptr 0 904),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After d1: r13 = 20, rbp = current src 1176, at _15 460. -/
def wStepD2 : Abs :=
  ⟨[(.rbx, .lit 22), (.r15, .lit 42), (.r13, .lit 20), (.rbp, .ptr 0 1176),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- d2 call site 474: memcpy20 dst 1450 src 1176. -/
def wStepD2Call : Abs :=
  ⟨[(.rdi, .ptr 0 1450), (.rsi, .ptr 0 1176), (.rdx, .lit 20), (.rbx, .lit 20),
    (.r15, .ptr 0 1450), (.r13, .lit 20), (.rbp, .ptr 0 1176), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After memcpy20, at 475. -/
def wStepD2b : Abs :=
  ⟨[(.rbx, .lit 20), (.r15, .ptr 0 1450), (.r13, .lit 20), (.rbp, .ptr 0 1176),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After d2b (pos 62), at _19 455. -/
def wStepD3 : Abs :=
  ⟨[(.rbx, .lit 20), (.r15, .lit 62), (.r13, .lit 20), (.rbp, .ptr 0 1176),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After d3 (r13 = 0, rbp = 1196), at _20 534. -/
def wStepE1 : Abs :=
  ⟨[(.rbx, .lit 20), (.r15, .lit 62), (.r13, .lit 0), (.rbp, .ptr 0 1196),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- e1 call site 539: memcpy200 dst 812 src 1208, r13 = 812. -/
def wStepE1Call : Abs :=
  ⟨[(.rdi, .ptr 0 2008), (.rsi, .ptr 0 1208), (.rdx, .lit 200), (.rbx, .lit 20),
    (.r15, .lit 62), (.r13, .ptr 0 2008), (.rbp, .ptr 0 1196),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After memcpy200, at 540. -/
def wStepE2 : Abs :=
  ⟨[(.rbx, .lit 20), (.r15, .lit 62), (.r13, .ptr 0 2008), (.rbp, .ptr 0 1196),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- e2b call site 547: memset136 dst 1040, rbx reloaded. -/
def wStepE2Call : Abs :=
  ⟨[(.rdi, .ptr 0 1040), (.rsi, .lit 0), (.rdx, .lit 136), (.rbx, .label "memset"),
    (.r15, .lit 62), (.r13, .ptr 0 2008), (.rbp, .ptr 0 1040),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After memset136, at 548. -/
def wStepE3 : Abs :=
  ⟨[(.rbx, .label "memset"), (.r15, .lit 62), (.r13, .ptr 0 2008),
    (.rbp, .ptr 0 1040), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
    (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- e3 call site 551: memcpy62 dst 1040 src 1408 len 62. -/
def wStepE3Call : Abs :=
  ⟨[(.rdi, .ptr 0 1040), (.rsi, .ptr 0 1408), (.rdx, .lit 62),
    (.rbx, .label "memset"), (.r15, .lit 62), (.r13, .ptr 0 2008),
    (.rbp, .ptr 0 1040), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
    (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After memcpy62, at 552 (same regs as wStepE3). -/
def wStepE4 : Abs := wStepE3
/-- e4 call site 589: keccak_f state 1040, rdi = 812. -/
def wStepE4Call : Abs :=
  ⟨[(.rdi, .ptr 0 2008), (.rbx, .label "memset"), (.r15, .lit 62),
    (.r13, .ptr 0 2008), (.rbp, .ptr 0 1040), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- After keccak_f, at 590. -/
def wStepE5 : Abs :=
  ⟨[(.rbx, .label "memset"), (.r15, .lit 62), (.r13, .ptr 0 2008),
    (.rbp, .ptr 0 1040), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
    (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- Step exit (590..602 cond _6): counter/r13 = t+1 expr, pos slot kept. -/
def wStepNext : Abs :=
  ⟨(.r13, .bin .add .W64 (.var 19) (.lit 1)) :: wStepRegs 680,
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
/-- Tail entry form (same Abs; geo var 19 = 15 after transfer). -/
def wTailD : Abs := wStepNext
/-- Head entry: rax = i, digit slot at 688+i. -/
def wHeadD (i : Nat) : Abs :=
  ⟨[(.rax, .lit i)] ++ wStepRegs 680,
   ⟨0, 688 + i, 1, .var 14⟩ :: wBaseSlots⟩
/-- Head exit x<15 (275..279 fall): r13 = digit expr, chain store at 848. -/
def wHeadOut : Abs :=
  ⟨[(.r13, .var 14)] ++ wStepRegs 680, wBaseSlots⟩

/-! ## Leaf Abs chain. rbx = sig staging 1208, r15 = hasher 2240. -/
def wLeafSlots : List Write :=
  ⟨0, 864, 8, .ptr 4 0⟩ :: ⟨0, 872, 8, .ptr 6 0⟩ :: ⟨0, 1032, 8, .ptr 2 0⟩ ::
    wSaved ++ wGotF
def wLeafD : Abs :=
  ⟨[(.rbx, .label "memset"), (.r12, .label "memcpy"), (.rsp, .ptr 0 680)],
   wLeafSlots⟩
def wLeafL1Call : Abs :=
  ⟨[(.rdi, .ptr 0 1208), (.rsi, .ptr 0 2240), (.rdx, .lit 800), (.rbx, .ptr 0 1208),
    (.r12, .label "memcpy"), (.rsp, .ptr 0 672)], wLeafSlots⟩
def wLeafMid : Abs :=
  ⟨[(.rbx, .ptr 0 1208), (.r12, .label "memcpy"), (.rsp, .ptr 0 680)],
   wLeafSlots⟩
def wLeafL2Call : Abs :=
  ⟨[(.rdi, .ptr 0 2240), (.rsi, .lit 0), (.rdx, .lit 344), (.rbx, .ptr 0 1208),
    (.r15, .ptr 0 2240), (.r12, .label "memcpy"), (.rsp, .ptr 0 672)],
   wLeafSlots⟩
def wLeafPos (p : Nat) : Abs :=
  ⟨[(.rbx, .ptr 0 1208), (.r15, .ptr 0 2240), (.r12, .label "memcpy"),
    (.rsp, .ptr 0 680)], ⟨0, 2576, 8, .lit p⟩ :: wLeafSlots⟩
def wLeafUpCall (p n : Nat) (src : Sym) : Abs :=
  ⟨[(.rdi, .ptr 0 2240), (.rsi, src), (.rdx, .lit n), (.rbx, .ptr 0 1208),
    (.r15, .ptr 0 2240), (.r12, .label "memcpy"), (.rsp, .ptr 0 672)],
   ⟨0, 2576, 8, .lit p⟩ :: wLeafSlots⟩
def wLeafFiCall : Abs :=
  ⟨[(.rdi, .ptr 0 2208), (.rsi, .ptr 0 2240), (.rbx, .ptr 0 1208),
    (.r15, .ptr 0 2240), (.r12, .label "memcpy"), (.rsp, .ptr 0 672)],
   ⟨0, 2576, 8, .lit 26⟩ :: wLeafSlots⟩
/-- After finalize, at 652 (pos slot dropped: finalize may write hasher). -/
def wLeafEpi : Abs :=
  ⟨[(.rbx, .ptr 0 1208), (.r15, .ptr 0 2240), (.r12, .label "memcpy"),
    (.rsp, .ptr 0 680)], wLeafSlots⟩

/-! Lane D composition (append inside namespace WotsLeaf, after Abs defs). -/

def wWinD : List (Nat × Nat × Nat) := [(0, 0, 3088), (4, 0, 61)]

theorem wWinD_R {m₀ : MachineData} {i x t : Nat}
    (hnw : (lowOf m₀ 3088).toNat + 3096 ≤ 2 ^ 64)
    (hout : (reg m₀ .rdi).toNat + 61 ≤ 2 ^ 64)
    (p : BitVec 64) (hp : Win (wGeoD m₀ i x t).regions wWinD p) : WR m₀ p := by
  obtain ⟨a, ha, b, n, hb, h1, h2⟩ := hp
  simp only [wWinD, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine .inr ?_
    have hb' : b = lowOf m₀ 3088 ∧ n = 3096 := by
      have hreg : (wGeoD m₀ i x t).regions[0]? = some (lowOf m₀ 3088, 3096) := rfl
      rw [hreg] at hb; cases hb; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hb'
    rw [inRange_iff (by omega)]
    dsimp only at h1 h2
    omega
  · refine .inl ?_
    have hb' : b = reg m₀ .rdi ∧ n = 61 := by
      have hreg : (wGeoD m₀ i x t).regions[4]? = some (reg m₀ .rdi, 61) := rfl
      rw [hreg] at hb; cases hb; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hb'
    rw [inRange_iff hout]
    dsimp only at h1 h2
    omega

/-- Corrected SORRY-7 interface: last step pays jmp602 (+1), C covers
callees, post Abs is wStepD in geo t+1 (tail entry when t+1 = 15). -/
abbrev WStepRunPropD {kw kc ks kk : Nat} (C : Int64 → Prop)
    (m₀ : MachineData) : Prop :=
  Placed wCode kw → Placed Common.Memcpy.code kc →
  Placed Common.Memset.code ks → Placed Common.KeccakF.code kk →
  WPre m₀ →
  (∀ pc, AtL [(wCode, kw), (Common.Memcpy.code, kc), (Common.Memset.code, ks),
    (Common.KeccakF.code, kk)] pc → C pc) →
  ∀ (t i x : Nat) (m : MachineData), t < 15 → i < 40 → x < 16 →
    Sat (wGeoD m₀ i x t) wStepD m → Fr m₀ (WR m₀) m →
    Run (In C m₀ (WR m₀))
      (fun st => (Sat (wGeoD m₀ i x (t + 1)) wStepD st.data ∧
          Fr m₀ (WR m₀) st.data) ∧
        st.pc = Host.addrOf (kw + (if t + 1 = 15 then 247 else 279)))
      (stepCost (lowOf m₀ 3088).toNat + (if t + 1 = 15 then 1 else 0))
      ⟨m, Host.addrOf (kw + 279)⟩

/-- Leaf cost with the ACTUAL memcpy800 source (frame 2240, not sig
region); equals `leafCost (lowOf m₀ 3088).toNat` (`leafCostD_eq`). -/
def leafCostD (m₀ : MachineData) : Nat :=
  68 + (cpCost ((lowOf m₀ 3088).toNat + 1208) ((lowOf m₀ 3088).toNat + 2240) 800 +
    stCost ((lowOf m₀ 3088).toNat + 2240) 344 +
    upCost ((lowOf m₀ 3088).toNat + 2240) 0 20 0 +
    upCost ((lowOf m₀ 3088).toNat + 2240) 20 22 ((lowOf m₀ 3088).toNat + 2008) +
    upCost ((lowOf m₀ 3088).toNat + 2240) 42 800 ((lowOf m₀ 3088).toNat + 1208) +
    fiCost ((lowOf m₀ 3088).toNat + 296) ((lowOf m₀ 3088).toNat + 2240) 26)

abbrev WLeafRunPropD {kw kc ks kk ku kf : Nat} (C : Int64 → Prop)
    (m₀ : MachineData) : Prop :=
  Placed wCode kw → Placed Common.Memcpy.code kc →
  Placed Common.Memset.code ks → Placed Common.KeccakF.code kk →
  Placed Common.Update.code ku → Placed Common.Finalize.code kf →
  WPre m₀ →
  (∀ pc, AtL [(wCode, kw), (Common.Memcpy.code, kc), (Common.Memset.code, ks),
    (Common.KeccakF.code, kk), (Common.Update.code, ku),
    (Common.Finalize.code, kf)] pc → C pc) →
  ∀ (i x t : Nat) (m : MachineData), i < 40 → x < 16 → t < 15 →
    Sat (wGeoD m₀ i x t) wLeafD m → Fr m₀ (WR m₀) m →
    Run (In C m₀ (WR m₀)) (Done (WR m₀) m₀) (leafCostD m₀)
      ⟨m, Host.addrOf (kw + 618)⟩

/-! ## Segment checks (decide+kernel) -/
theorem wCkA1 : check wShD wWinD wStepD ((wCode.drop 279).take (303 - 279))
    wStepA1Call = some (.call "memset", 23) := by decide +kernel
theorem wCkA2 : check wShD wWinD wStepA2 ((wCode.drop 303).take (315 - 303))
    wStepB = some (.cond (.lit true) ".LWotsLeaf_8", 12) := by decide +kernel
theorem wCkB : check wShD wWinD wStepB ((wCode.drop 365).take (371 - 365))
    wStepC1 = some (.jump ".LWotsLeaf_9", 5) := by decide +kernel
theorem wCkC1b : check wShD wWinD wStepC1b ((wCode.drop 392).take (397 - 392))
    wStepC2 = some (.cond (.lit true) ".LWotsLeaf_13", 5) := by decide +kernel
theorem wCkC2 : check wShD wWinD wStepC2 ((wCode.drop 372).take (377 - 372))
    wStepD1 = some (.cond (.lit true) ".LWotsLeaf_14", 4) := by decide +kernel
theorem wCkD1 : check wShD wWinD wStepD1 ((wCode.drop 451).take (455 - 451))
    wStepD2 = some (.jump ".LWotsLeaf_15", 3) := by decide +kernel
theorem wCkD2b : check wShD wWinD wStepD2b ((wCode.drop 475).take (480 - 475))
    wStepD3 = some (.cond (.lit true) ".LWotsLeaf_19", 5) := by decide +kernel
theorem wCkD3 : check wShD wWinD wStepD3 ((wCode.drop 455).take (460 - 455))
    wStepE1 = some (.cond (.lit true) ".LWotsLeaf_20", 4) := by decide +kernel
theorem wCkE1 : check wShD wWinD wStepE1 ((wCode.drop 534).take (540 - 534))
    wStepE1Call = some (.call "memcpy", 5) := by decide +kernel
theorem wCkE2a : check wShD wWinD wStepE2 ((wCode.drop 540).take (542 - 540))
    wStepE2 = some (.cond (.lit false) ".LWotsLeaf_27", 2) := by decide +kernel
theorem wCkE2b : check wShD wWinD wStepE2 ((wCode.drop 542).take (548 - 542))
    wStepE2Call = some (.call "memset", 6) := by decide +kernel
theorem wCkE3 : check wShD wWinD wStepE3 ((wCode.drop 548).take (552 - 548))
    wStepE3Call = some (.call "memcpy", 4) := by decide +kernel
theorem wCkE4 : check wShD wWinD wStepE4 ((wCode.drop 552).take (590 - 552))
    wStepE4Call = some (.call Common.KeccakF.entryLabel, 38) := by decide +kernel
theorem wCkE5 : check wShD wWinD wStepE5 ((wCode.drop 590).take (602 - 590))
    wStepNext = some (.cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.var 19) (.lit 1)) (.lit 15))) ".LWotsLeaf_6", 12) := by
  decide +kernel
theorem wCkJmp : check wShD wWinD wStepNext ((wCode.drop 602).take (603 - 602))
    wTailD = some (.jump ".LWotsLeaf_22", 1) := by decide +kernel
theorem wCkL1 : check wShD wWinD wLeafD ((wCode.drop 618).take (624 - 618))
    wLeafL1Call = some (.call "memcpy", 5) := by decide +kernel
theorem wCkL2 : check wShD wWinD wLeafMid ((wCode.drop 624).take (637 - 624))
    wLeafL2Call = some (.call "memset", 13) := by decide +kernel
theorem wCkL3 : check wShD wWinD (wLeafPos 0) ((wCode.drop 637).take (641 - 637))
    (wLeafUpCall 0 20 (.ptr 6 0)) =
    some (.call Common.Update.entryLabel, 4) := by decide +kernel
theorem wCkL4 : check wShD wWinD (wLeafPos 20) ((wCode.drop 641).take (645 - 641))
    (wLeafUpCall 20 22 (.ptr 0 2008)) =
    some (.call Common.Update.entryLabel, 4) := by decide +kernel
theorem wCkL5 : check wShD wWinD (wLeafPos 42) ((wCode.drop 645).take (649 - 645))
    (wLeafUpCall 42 800 (.ptr 0 1208)) =
    some (.call Common.Update.entryLabel, 4) := by decide +kernel
theorem wCkL6 : check wShD wWinD (wLeafPos 26) ((wCode.drop 649).take (652 - 649))
    wLeafFiCall = some (.call Common.Finalize.entryLabel, 3) := by decide +kernel
theorem wCkL7 : check wShD wWinD wLeafEpi ((wCode.drop 652).take (679 - 652))
    wLeafEpi = some (.jump ".LWotsLeaf_25", 27) := by decide +kernel
theorem wCkEpi : check wShD wWinD wLeafEpi ((wCode.drop 606).take (615 - 606))
    wOut = some (.ret (.var 11), 8) := by decide +kernel

set_option maxRecDepth 8192 in
/-- Eval of base-slot syms is unchanged when only var 19 changes. -/
theorem wBaseEval {m₀ : MachineData} {i x t t' : Nat} {m : MachineData}
    {v : Sym} (hv : v ∈ [Sym.var 15, .bin .mul .W64 (.lit 5) (.var 15),
      .ptr 5 0, .ptr 4 0, .ptr 6 0, .ptr 2 0, .var 5, .var 7, .var 8,
      .var 9, .var 10, .var 6, .var 11, .label "memset", .label "memcpy"]) :
    v.eval ((wGeoD m₀ i x t).env m 0) = v.eval ((wGeoD m₀ i x t').env m 0) := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp [wGeoD, wvD, wv', Geo.env, Env.base, Sym.eval]

set_option maxRecDepth 8192 in
/-- Step exit Abs in geo t transfers to wStepD in geo t+1. -/
theorem wSatSucc {m₀ : MachineData} {i x t : Nat} {m : MachineData}
    (h : Sat (wGeoD m₀ i x t) wStepNext m) :
    Sat (wGeoD m₀ i x (t + 1)) wStepD m := by
  refine ⟨fun r v hr => ?_, fun w hw j hj => ?_, h.mapped⟩
  · have hmem := mem_of_lookupReg hr
    simp only [wStepD, wStepRegs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := h.regs .r13 _ rfl
      rw [this]
      simp [addEval, wGeoD, wvD, Geo.env, Sym.eval, BitVec.ofNat_add]
      rfl
    · exact h.regs .rbx _ rfl
    · exact h.regs .r12 _ rfl
    · exact h.regs .r14 _ rfl
    · exact h.regs .rsp _ rfl
  · rcases (by simpa [wStepD] using hw :
        w = ⟨0, 768, 8, .var 19⟩ ∨ w ∈ wBaseSlots) with rfl | hw
    · have := h.slots ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩
        (by simp [wStepNext]) j hj
      rw [show (wGeoD m₀ i x (t + 1)).base = (wGeoD m₀ i x t).base from rfl,
        this]
      congr 2
      simp [addEval, wGeoD, wvD, Geo.env, Sym.eval, BitVec.ofNat_add]
      rfl
    · have hw' : w ∈ wStepNext.slots := by
        simp only [wStepNext, List.mem_cons]
        exact .inr (.inr hw)
      have := h.slots w hw' j hj
      rw [show (wGeoD m₀ i x (t + 1)).base = (wGeoD m₀ i x t).base from rfl,
        this]
      congr 2
      apply wBaseEval
      have hw0 : w ∈ wBaseSlots := hw
      simp only [wBaseSlots, wSaved, wGotF, List.mem_cons, List.mem_append,
        List.mem_singleton, List.not_mem_nil, or_false] at hw0
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      rcases hw0 with hw0 | hh | hh
      · rcases hw0 with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh |
          hh | hh | hh <;> simp_all
      · simp_all
      · simp_all
def wStepA2' : Abs := ⟨wStepA2.regs, ⟨0, 768, 8, .var 19⟩ :: wBaseSlots⟩
def wLeafMid' : Abs := ⟨(wLeafPos 0).regs, wLeafSlots⟩

theorem wSvA1 : (survive [(0, 1208, 1552)] wStepA1Call wStepA2' &&
    winOk wShD [(0, 1208, 1552)] && slotsIn wShD wStepA1Call) = true := by
  decide +kernel
theorem wSvC1 : (survive [(0, 1428, 1450)] wStepC1Call wStepC1b &&
    winOk wShD [(0, 1428, 1450)] && slotsIn wShD wStepC1Call) = true := by
  decide +kernel
theorem wSvD2 : (survive [(0, 1450, 1470)] wStepD2Call wStepD2b &&
    winOk wShD [(0, 1450, 1470)] && slotsIn wShD wStepD2Call) = true := by
  decide +kernel
theorem wSvE1 : (survive [(0, 2008, 2208)] wStepE1Call wStepE2 &&
    winOk wShD [(0, 2008, 2208)] && slotsIn wShD wStepE1Call) = true := by
  decide +kernel
theorem wSvE2 : (survive [(0, 1040, 1176)] wStepE2Call wStepE3 &&
    winOk wShD [(0, 1040, 1176)] && slotsIn wShD wStepE2Call) = true := by
  decide +kernel
theorem wSvE3 : (survive [(0, 1040, 1102)] wStepE3Call wStepE4 &&
    winOk wShD [(0, 1040, 1102)] && slotsIn wShD wStepE3Call) = true := by
  decide +kernel
theorem wSvE4 : (survive [(0, 384, 672), (0, 2008, 2208)] wStepE4Call wStepE5 &&
    winOk wShD [(0, 384, 672), (0, 2008, 2208)] &&
    slotsIn wShD wStepE4Call) = true := by decide +kernel
theorem wSvL1 : (survive [(0, 1208, 2008)] wLeafL1Call wLeafMid &&
    winOk wShD [(0, 1208, 2008)] && slotsIn wShD wLeafL1Call) = true := by
  decide +kernel
theorem wSvL2 : (survive [(0, 2240, 2584)] wLeafL2Call wLeafMid' &&
    winOk wShD [(0, 2240, 2584)] && slotsIn wShD wLeafL2Call) = true := by
  decide +kernel
theorem wSvL3 : (survive [(0, 272, 672), (0, 2240, 2584)]
    (wLeafUpCall 0 20 (.ptr 6 0)) wLeafMid' &&
    winOk wShD [(0, 272, 672), (0, 2240, 2584)] &&
    slotsIn wShD (wLeafUpCall 0 20 (.ptr 6 0))) = true := by decide +kernel
theorem wSvL4 : (survive [(0, 272, 672), (0, 2240, 2584)]
    (wLeafUpCall 20 22 (.ptr 0 2008)) wLeafMid' &&
    winOk wShD [(0, 272, 672), (0, 2240, 2584)] &&
    slotsIn wShD (wLeafUpCall 20 22 (.ptr 0 2008))) = true := by decide +kernel
theorem wSvL5 : (survive [(0, 272, 672), (0, 2240, 2584)]
    (wLeafUpCall 42 800 (.ptr 0 1208)) wLeafMid' &&
    winOk wShD [(0, 272, 672), (0, 2240, 2584)] &&
    slotsIn wShD (wLeafUpCall 42 800 (.ptr 0 1208))) = true := by decide +kernel
theorem wSvL6 : (survive [(0, 0, 672), (0, 2208, 2240)] wLeafFiCall wLeafEpi &&
    winOk wShD [(0, 0, 672), (0, 2208, 2240)] &&
    slotsIn wShD wLeafFiCall) = true := by decide +kernel


def wStepC1Mid : Abs :=
  ⟨[(.rbx, .lit 22), (.rsi, .lit 42), (.rbp, .ptr 0 882), (.r13, .lit 22),
    (.r15, .lit 20), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
    (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 20⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
def wStepD2Mid : Abs :=
  ⟨[(.rbx, .lit 20), (.rsi, .lit 62), (.rbp, .ptr 0 1176), (.r13, .lit 20),
    (.r15, .lit 42), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
    (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlots⟩
theorem wCkC1a : check wShD wWinD wStepC1 ((wCode.drop 377).take (385 - 377))
    wStepC1Mid = some (.cond (.lit false) ".LWotsLeaf_26", 7) := by decide +kernel
theorem wCkC1b2 : check wShD wWinD wStepC1Mid
    ((wCode.drop 385).take (387 - 385)) wStepC1Mid =
    some (.cond (.lit false) ".LWotsLeaf_26", 2) := by decide +kernel
theorem wCkC1c : check wShD wWinD wStepC1Mid ((wCode.drop 387).take (392 - 387))
    wStepC1Call = some (.call "memcpy", 5) := by decide +kernel
theorem wCkD2a : check wShD wWinD wStepD2 ((wCode.drop 460).take (468 - 460))
    wStepD2Mid = some (.cond (.lit false) ".LWotsLeaf_26", 7) := by decide +kernel
theorem wCkD2b2 : check wShD wWinD wStepD2Mid
    ((wCode.drop 468).take (470 - 468)) wStepD2Mid =
    some (.cond (.lit false) ".LWotsLeaf_26", 2) := by decide +kernel
theorem wCkD2c : check wShD wWinD wStepD2Mid ((wCode.drop 470).take (475 - 470))
    wStepD2Call = some (.call "memcpy", 5) := by decide +kernel


theorem wStepCostId (a b c : Nat) :
    (23 + (a + (12 + (5 + (7 + (2 + (5 + (123 + (5 + (4 + (3 + (7 + (2 + (5 + (113 + (5 + (4 + (5 + (b + (2 + (6 + (c + (4 + (323 + (38 + (6005 + (12 + 1)))))))))))))))))))))))))) = 156 + (a + 123 + 113 + (b + c + 323 + 6005)) + 1) ∧
    (23 + (a + (12 + (5 + (7 + (2 + (5 + (123 + (5 + (4 + (3 + (7 + (2 + (5 + (113 + (5 + (4 + (5 + (b + (2 + (6 + (c + (4 + (323 + (38 + (6005 + (12 + 0)))))))))))))))))))))))))) = 156 + (a + 123 + 113 + (b + c + 323 + 6005)) + 0) := by
  omega

attribute [local irreducible]
  _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime.Run

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem wStepRunD {kw kc ks kk : Nat} {C : Int64 → Prop} {m₀ : MachineData} :
    WStepRunPropD (kw := kw) (kc := kc) (ks := ks) (kk := kk) C m₀ := by
  intro hw hc hs hk hm₀ hC t i x m ht hi hx hm h0
  obtain ⟨ec, es, ek⟩ := entries hc hs hk
  have hG := wGeoD_ok hm₀ hi hx ht
  have hCw : ∀ pc, At wCode kw pc → C pc := fun pc h => hC pc ⟨_, .head _, h⟩
  have hCc : ∀ pc, At Common.Memcpy.code kc pc → C pc :=
    fun pc h => hC pc ⟨_, .tail _ (.head _), h⟩
  have hCs : ∀ pc, At Common.Memset.code ks pc → C pc :=
    fun pc h => hC pc ⟨_, .tail _ (.tail _ (.head _)), h⟩
  have hCk : ∀ pc, At Common.KeccakF.code kk pc → C pc :=
    fun pc h => hC pc ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h⟩
  obtain ⟨⟨hstk, hrc, hout⟩, hseed, hkey, hmsg, hsig, -, -, -, -, -, -, -,
    hrcb, -, hgot⟩ := hm₀
  have hB := low_toNat hstk
  have hnw := low_noWrap hstk
  unfold NoWrap at hnw
  have at' : ∀ j, j ≤ 3088 → (lowOf m₀ 3088 + BitVec.ofNat 64 j).toNat =
      (lowOf m₀ 3088).toNat + j := fun j hj => toNat_add_ofNat _ _ (by omega)
  have hW : ∀ p, Win (wGeoD m₀ i x t).regions wWinD p → WR m₀ p :=
    wWinD_R hnw hout.2.1
  have wStack : ∀ {lo hi : Nat}, hi ≤ 3088 → ∀ p,
      Win (wGeoD m₀ i x t).regions [(0, lo, hi)] p → WR m₀ p := by
    intro lo hi hhi p hp
    refine .inr ?_
    have h := winLow (n := 3088) (by omega)
      (by simp [Nat.ble_eq, hhi]) p hp
    exact h
  -- segment wrapper
  have seg : ∀ {a b c : Nat} {A A' : Abs} {e : Exit} {m : MachineData},
      (a.ble b && b.ble wCode.length) = true →
      check wShD wWinD A ((wCode.drop a).take (b - a)) A' = some (e, c) →
      Sat (wGeoD m₀ i x t) A m → Fr m₀ (WR m₀) m →
      Run (In C m₀ (WR m₀)) (fun st => (Sat (wGeoD m₀ i x t) A' st.data ∧
        Fr m₀ (WR m₀) st.data) ∧
        PcOk ((wGeoD m₀ i x t).env m (Host.addrOf (kw + b)).toBitVec) e
          (Host.addrOf (kw + b)) st) c ⟨m, Host.addrOf (kw + a)⟩ :=
    fun {a b c A A' e m} hj hck hm h0 =>
      segF (i := a) (j := b) _ hG hw hj hck hm h0
        (fun _ _ => rfl) hCw hW
  -- PcOk resolvers
  have pcT : ∀ {st : MachineState} {l : String} {j : Nat} {e : Env}
      {next : Int64}, PcOk e (.cond (.lit true) l) next st →
      Labels.label l = Host.addrOf (kw + j) → st.pc = Host.addrOf (kw + j) := by
    intro st l j e next h hl
    simp only [PcOk] at h
    rw [hl] at h
    exact h
  have pcF : ∀ {st : MachineState} {l : String} {e : Env} {next : Int64},
      PcOk e (.cond (.lit false) l) next st → st.pc = next := by
    intro st l e next h
    simp only [PcOk] at h
    exact h
  have pcJ : ∀ {st : MachineState} {l : String} {j : Nat} {e : Env}
      {next : Int64}, PcOk e (.jump l) next st →
      Labels.label l = Host.addrOf (kw + j) → st.pc = Host.addrOf (kw + j) := by
    intro st l j e next h hl
    simp only [PcOk] at h
    rw [hl] at h
    exact h
  refine Run.cast (a := 23 + (stCost ((lowOf m₀ 3088).toNat + 1208) 344 + (12 + (5 + (7 + (2 + (5 +
    (cpCost ((lowOf m₀ 3088).toNat + 1428) ((lowOf m₀ 3088).toNat + 882) 22 + (5 + (4 + (3 + (7 + (2 + (5 +
    (cpCost ((lowOf m₀ 3088).toNat + 1450) ((lowOf m₀ 3088).toNat + 1176) 20 + (5 + (4 + (5 +
    (cpCost ((lowOf m₀ 3088).toNat + 2008) ((lowOf m₀ 3088).toNat + 1208) 200 + (2 + (6 +
    (stCost ((lowOf m₀ 3088).toNat + 1040) 136 + (4 +
    (cpCost ((lowOf m₀ 3088).toNat + 1040) ((lowOf m₀ 3088).toNat + 1408) 62 + (38 + (6005 + (12 +
    (if t + 1 = 15 then 1 else 0)))))))))))))))))))))))))))) ?_ ?_
  · have c22 : cpCost ((lowOf m₀ 3088).toNat + 1428) ((lowOf m₀ 3088).toNat + 882) 22 = 123 := by
      rw [cpSmall (by decide) (by decide)]
    have c20 : cpCost ((lowOf m₀ 3088).toNat + 1450) ((lowOf m₀ 3088).toNat + 1176) 20 = 113 := by
      rw [cpSmall (by decide) (by decide)]
    have c62 : cpCost ((lowOf m₀ 3088).toNat + 1040) ((lowOf m₀ 3088).toNat + 1408) 62 = 323 := by
      rw [cpSmall (by decide) (by decide)]
    unfold stepCost
    rw [c22, c20, c62]
    generalize stCost ((lowOf m₀ 3088).toNat + 1208) 344 = a
    generalize cpCost ((lowOf m₀ 3088).toNat + 2008) ((lowOf m₀ 3088).toNat + 1208) 200 = b
    generalize stCost ((lowOf m₀ 3088).toNat + 1040) 136 = c
    generalize cpCost ((lowOf m₀ 3088).toNat + 1040) ((lowOf m₀ 3088).toNat + 1408) 62 = d
    by_cases ht15 : t + 1 = 15
    · rw [if_pos ht15]; exact (wStepCostId a b c).1
    · rw [if_neg ht15]; exact (wStepCostId a b c).2
  -- a1 + memset344
  refine (seg (by decide +kernel) wCkA1 hm h0).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callSt 672 (A' := wStepA2') (B := lowOf m₀ 3088) (N := 3096)
    (wl := 1208) (hi := 1552) (n := 344) (r := 0) (lo := 1208)
    (d := (lowOf m₀ 3088).toNat + 1208) es hG h3 h1 h2 rfl (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1208) rfl)).trans
      (at' 1208 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 344) rfl)) rfl rfl (by omega)
    (by omega) (by omega) (by omega) (wStack (by omega)) hCs
    wSvA1).seq _ (fun st' h => ?_) rfl
  have hfill : Fill st.data 344 st'.data := by
    have := h.2
    rw [show (reg st.data .rdx).toNat = 344 from
      congrArg BitVec.toNat (h1.regs .rdx (.lit 344) rfl)] at this
    exact this
  have hfd : reg st.data .rdi = lowOf m₀ 3088 + BitVec.ofNat 64 1208 :=
    h1.regs .rdi (.ptr 0 1208) rfl
  have hfs : reg st.data .rsi = 0 := h1.regs .rsi _ rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  have h1 : Sat (wGeoD m₀ i x t) wStepA2 st'.data := h1.add fun j hj => by
    have hj : j < 8 := hj
    have := hfill hfs (336 + j) (by omega)
    rw [hfd, addr_add, show 1208 + (336 + j) = 1544 + j from by omega] at this
    exact this.trans (congrArg some (byteOf_zero j).symm)
  obtain ⟨m, pc⟩ := st'
  cases h3
  -- a2 + b
  refine (seg (by decide +kernel) wCkA2 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcT h3 (hw.label (j := 365) rfl)
  subst h3
  refine (seg (by decide +kernel) wCkB h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcJ h3 (hw.label (j := 377) rfl)
  subst h3
  -- c1 split + memcpy22
  refine (seg (by decide +kernel) wCkC1a h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcF h3
  subst h3
  refine (seg (by decide +kernel) wCkC1b2 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcF h3
  subst h3
  refine (seg (by decide +kernel) wCkC1c h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callCp' 672 (A' := wStepC1b) (B := lowOf m₀ 3088) (N := 3096)
    (d := (lowOf m₀ 3088).toNat + 1428) (s := (lowOf m₀ 3088).toNat + 882)
    (n := 22) (r := 0) (lo := 1428) (wl := 1428) (hi := 1450) ec hG h3 h1 h2
    rfl (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1428) rfl)).trans
      (at' 1428 (by omega)))
    ((congrArg BitVec.toNat (h1.regs .rsi (.ptr 0 882) rfl)).trans
      (at' 882 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 22) rfl)) rfl rfl (by omega)
    (by omega) (by omega)
    (by have hrsi : reg st.data .rsi =
            lowOf m₀ 3088 + BitVec.ofNat 64 882 :=
          h1.regs .rsi (.ptr 0 882) rfl
        rw [hrsi]
        exact mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by omega) (by omega) (by omega) (wStack (by omega)) hCc
    wSvC1).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- c1b + c2 + d1
  refine (seg (by decide +kernel) wCkC1b h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcT h3 (hw.label (j := 372) rfl)
  subst h3
  refine (seg (by decide +kernel) wCkC2 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcT h3 (hw.label (j := 451) rfl)
  subst h3
  refine (seg (by decide +kernel) wCkD1 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcJ h3 (hw.label (j := 460) rfl)
  subst h3
  -- d2 split + memcpy20
  refine (seg (by decide +kernel) wCkD2a h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcF h3
  subst h3
  refine (seg (by decide +kernel) wCkD2b2 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcF h3
  subst h3
  refine (seg (by decide +kernel) wCkD2c h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callCp' 672 (A' := wStepD2b) (B := lowOf m₀ 3088) (N := 3096)
    (d := (lowOf m₀ 3088).toNat + 1450) (s := (lowOf m₀ 3088).toNat + 1176)
    (n := 20) (r := 0) (lo := 1450) (wl := 1450) (hi := 1470) ec hG h3 h1 h2
    rfl (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1450) rfl)).trans
      (at' 1450 (by omega)))
    ((congrArg BitVec.toNat (h1.regs .rsi (.ptr 0 1176) rfl)).trans
      (at' 1176 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 20) rfl)) rfl rfl (by omega)
    (by omega) (by omega)
    (by have hrsi : reg st.data .rsi =
            lowOf m₀ 3088 + BitVec.ofNat 64 1176 :=
          h1.regs .rsi (.ptr 0 1176) rfl
        rw [hrsi]
        exact mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by omega) (by omega) (by omega) (wStack (by omega)) hCc
    wSvD2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- d2b + d3
  refine (seg (by decide +kernel) wCkD2b h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcT h3 (hw.label (j := 455) rfl)
  subst h3
  refine (seg (by decide +kernel) wCkD3 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcT h3 (hw.label (j := 534) rfl)
  subst h3
  -- e1 + memcpy200
  refine (seg (by decide +kernel) wCkE1 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callCp' 672 (A' := wStepE2) (B := lowOf m₀ 3088) (N := 3096)
    (d := (lowOf m₀ 3088).toNat + 2008) (s := (lowOf m₀ 3088).toNat + 1208)
    (n := 200) (r := 0) (lo := 2008) (wl := 2008) (hi := 2208) ec hG h3 h1 h2
    rfl (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 2008) rfl)).trans
      (at' 2008 (by omega)))
    ((congrArg BitVec.toNat (h1.regs .rsi (.ptr 0 1208) rfl)).trans
      (at' 1208 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 200) rfl)) rfl rfl (by omega)
    (by omega) (by omega)
    (by have hrsi : reg st.data .rsi =
            lowOf m₀ 3088 + BitVec.ofNat 64 1208 :=
          h1.regs .rsi (.ptr 0 1208) rfl
        rw [hrsi]
        exact mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by omega) (by omega) (by omega) (wStack (by omega)) hCc
    wSvE1).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- e2a + e2b + memset136
  refine (seg (by decide +kernel) wCkE2a h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcF h3
  subst h3
  refine (seg (by decide +kernel) wCkE2b h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callSt 672 (A' := wStepE3) (B := lowOf m₀ 3088) (N := 3096)
    (wl := 1040) (hi := 1176) (n := 136) (r := 0) (lo := 1040)
    (d := (lowOf m₀ 3088).toNat + 1040) es hG h3 h1 h2 rfl (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1040) rfl)).trans
      (at' 1040 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 136) rfl)) rfl rfl (by omega)
    (by omega) (by omega) (by omega) (wStack (by omega)) hCs
    wSvE2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- e3 + memcpy62
  refine (seg (by decide +kernel) wCkE3 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callCp' 672 (A' := wStepE4) (B := lowOf m₀ 3088) (N := 3096)
    (d := (lowOf m₀ 3088).toNat + 1040) (s := (lowOf m₀ 3088).toNat + 1408)
    (n := 62) (r := 0) (lo := 1040) (wl := 1040) (hi := 1102) ec hG h3 h1 h2
    rfl (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1040) rfl)).trans
      (at' 1040 (by omega)))
    ((congrArg BitVec.toNat (h1.regs .rsi (.ptr 0 1408) rfl)).trans
      (at' 1408 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 62) rfl)) rfl rfl (by omega)
    (by omega) (by omega)
    (by have hrsi : reg st.data .rsi =
            lowOf m₀ 3088 + BitVec.ofNat 64 1408 :=
          h1.regs .rsi (.ptr 0 1408) rfl
        rw [hrsi]
        exact mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by omega) (by omega) (by omega) (wStack (by omega)) hCc
    wSvE3).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- e4 + keccak_f
  refine (seg (by decide +kernel) wCkE4 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callKf' 672 (A' := wStepE5) (B := lowOf m₀ 3088) (N := 3096)
    (B' := lowOf m₀ 3088) (N' := 3096) (r := 0) (lo := 2008) ek hG h3 h1 h2 rfl (by omega) (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl) rfl (h1.regs .rdi (.ptr 0 2008) rfl)
    (by omega) (by omega) hrc.1 hrc.2.1 hrc.2.2
    (by have ha := hrc.2.2
        unfold Apart at ha
        have hf : (rspOf m₀ - 3088#64).toNat = (lowOf m₀ 3088).toNat := rfl
        show (lowOf m₀ 3088).toNat + 2008 + 200 ≤ rcAt.toNat ∨
          rcAt.toNat + 192 ≤ (lowOf m₀ 3088).toNat + 2008
        rcases ha with ha | ha <;> omega)
    (by intro p hp
        obtain ⟨a, ha, b, n, hb, h1, h2⟩ := hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl
        · exact wStack (lo := 384) (hi := 672) (by omega) p ⟨(0, 384, 672), by simp, b, n, hb, h1, h2⟩
        · exact wStack (lo := 2008) (hi := 2208) (by omega) p ⟨(0, 2008, 2208), by simp, b, n, hb, h1, h2⟩)
    hCk wSvE4).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- e5 cond + transfer (+ jmp602 last)
  refine (seg (by decide +kernel) wCkE5 h1 h2).seq (if t + 1 = 15 then 1 else 0) (fun st h => ?_) ?_
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, pc⟩ := st
    have hcond : ∀ m' : MachineData, ((SBool.not (.cmp .eq .W64
        (.bin .add .W64 (.var 19) (.lit 1)) (.lit 15))).eval
        ((wGeoD m₀ i x t).env m' (Host.addrOf (kw + 602)).toBitVec) = true) ↔
        t + 1 ≠ 15 := by
      intro m'
      show (!_) = true ↔ t + 1 ≠ 15
      rw [eqEval, addEval]
      simp only [wGeoD, wvD, Geo.env, Sym.eval, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      simp
      omega
    simp only [PcOk] at h3
    by_cases ht15 : t + 1 = 15
    · rw [if_neg (fun hc => ((hcond _).mp hc) ht15)] at h3
      subst h3
      refine (seg (by decide +kernel) wCkJmp h1 h2).seq 0 (fun st h => ?_)
        (by rw [if_pos ht15])
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      have h3 := pcJ h3 (hw.label (j := 247) rfl)
      subst h3
      rw [if_pos ht15]
      unfold Run
      show (Sat (wGeoD m₀ i x (t + 1)) wStepD m ∧ Fr m₀ (WR m₀) m) ∧
        Host.addrOf (kw + 247) = Host.addrOf (kw + 247)
      exact ⟨⟨wSatSucc h1, h2⟩, rfl⟩
    · rw [if_pos ((hcond _).mpr ht15),
        hw.label (j := 279) rfl] at h3
      subst h3
      rw [if_neg ht15, if_neg ht15]
      unfold Run
      show (Sat (wGeoD m₀ i x (t + 1)) wStepD m ∧ Fr m₀ (WR m₀) m) ∧
        Host.addrOf (kw + 279) = Host.addrOf (kw + 279)
      exact ⟨⟨wSatSucc h1, h2⟩, rfl⟩
  · omega

-- Ronde 3: raised from lane D's 800000 while diagnosing the
-- unsolved-goal error in this proof (see ronde3 report).
attribute [local semireducible]
  _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime.Run

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem wLeafRunD {kw kc ks kk ku kf : Nat} {C : Int64 → Prop} {m₀ : MachineData} :
    WLeafRunPropD (kw := kw) (kc := kc) (ks := ks) (kk := kk) (ku := ku) (kf := kf) C m₀ := by
  intro hw hc hs hk hu hf hm₀ hC i x t m hi hx ht hm h0
  obtain ⟨ec, es, -⟩ := entries hc hs hk
  have eu := upExact hu hc hs hk
  have ef := (fiExact hf hc hs hk).entry (hf.label (j := 0) rfl).symm
  rw [show Host.addrOf ku = Labels.label Common.Update.entryLabel from
    (hu.label (j := 0) rfl).symm] at eu
  have hG := wGeoD_ok hm₀ hi hx ht
  have hCw : ∀ pc, At wCode kw pc → C pc := fun pc h => hC pc ⟨_, .head _, h⟩
  have hCc : ∀ pc, At Common.Memcpy.code kc pc → C pc :=
    fun pc h => hC pc ⟨_, .tail _ (.head _), h⟩
  have hCs : ∀ pc, At Common.Memset.code ks pc → C pc :=
    fun pc h => hC pc ⟨_, .tail _ (.tail _ (.head _)), h⟩
  have hCu : ∀ pc, AtL [(Common.Update.code, ku), (Common.Memcpy.code, kc),
      (Common.KeccakF.code, kk)] pc → C pc := by
    intro pc h
    obtain ⟨f, hf, hat⟩ := h
    refine hC pc ⟨f, ?_, hat⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl <;> simp
  have hCf : ∀ pc, AtL [(Common.Finalize.code, kf), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc → C pc := by
    intro pc h
    obtain ⟨f, hf, hat⟩ := h
    refine hC pc ⟨f, ?_, hat⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨⟨hstk, hrc, hout⟩, hseed, hkey, hmsg, hsig, ha1, ha2, ha3, ha4, ha5,
    ha6, ha7, hrcb, hrcout, hgot⟩ := hm₀
  have hB := low_toNat hstk
  have hnw := low_noWrap hstk
  unfold NoWrap at hnw
  have at' : ∀ j, j ≤ 3088 → (lowOf m₀ 3088 + BitVec.ofNat 64 j).toNat =
      (lowOf m₀ 3088).toNat + j := fun j hj => toNat_add_ofNat _ _ (by omega)
  have hW : ∀ p, Win (wGeoD m₀ i x t).regions wWinD p → WR m₀ p :=
    wWinD_R hnw hout.2.1
  have wStack : ∀ {lo hi : Nat}, hi ≤ 3088 → ∀ p,
      Win (wGeoD m₀ i x t).regions [(0, lo, hi)] p → WR m₀ p := by
    intro lo hi hhi p hp
    exact .inr (winLow (n := 3088) (by omega) (by simp [Nat.ble_eq, hhi]) p hp)
  have seg : ∀ {a b c : Nat} {A A' : Abs} {e : Exit} {m : MachineData},
      (a.ble b && b.ble wCode.length) = true →
      check wShD wWinD A ((wCode.drop a).take (b - a)) A' = some (e, c) →
      Sat (wGeoD m₀ i x t) A m → Fr m₀ (WR m₀) m →
      Run (In C m₀ (WR m₀)) (fun st => (Sat (wGeoD m₀ i x t) A' st.data ∧
        Fr m₀ (WR m₀) st.data) ∧
        PcOk ((wGeoD m₀ i x t).env m (Host.addrOf (kw + b)).toBitVec) e
          (Host.addrOf (kw + b)) st) c ⟨m, Host.addrOf (kw + a)⟩ :=
    fun {a b c A A' e m} hj hck hm h0 =>
      segF (i := a) (j := b) _ hG hw hj hck hm h0
        (fun _ _ => rfl) hCw hW
  have pcJ : ∀ {st : MachineState} {l : String} {j : Nat} {e : Env}
      {next : Int64}, PcOk e (.jump l) next st →
      Labels.label l = Host.addrOf (kw + j) → st.pc = Host.addrOf (kw + j) := by
    intro st l j e next h hl
    simp only [PcOk] at h
    rw [hl] at h
    exact h
  have hRup : ∀ q, Win (wGeoD m₀ i x t).regions [(0, 272, 672), (0, 2240, 2584)] q →
      WR m₀ q := by
    intro q hq
    obtain ⟨a, ha, b, n, hb, h1, h2⟩ := hq
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact wStack (lo := 272) (hi := 672) (by omega) q
        ⟨(0, 272, 672), by simp, b, n, hb, h1, h2⟩
    · exact wStack (lo := 2240) (hi := 2584) (by omega) q
        ⟨(0, 2240, 2584), by simp, b, n, hb, h1, h2⟩
  have hRfi : ∀ q, Win (wGeoD m₀ i x t).regions [(0, 0, 672), (0, 2208, 2240)] q →
      WR m₀ q := by
    intro q hq
    obtain ⟨a, ha, b, n, hb, h1, h2⟩ := hq
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact wStack (lo := 0) (hi := 672) (by omega) q
        ⟨(0, 0, 672), by simp, b, n, hb, h1, h2⟩
    · exact wStack (lo := 2208) (hi := 2240) (by omega) q
        ⟨(0, 2208, 2240), by simp, b, n, hb, h1, h2⟩
  refine Run.cast (a := 5 + (cpCost ((lowOf m₀ 3088).toNat + 1208) ((lowOf m₀ 3088).toNat + 2240) 800 + (13 +
    (stCost ((lowOf m₀ 3088).toNat + 2240) 344 + (4 +
    (upCost ((lowOf m₀ 3088).toNat + 2240) 0 20 (reg m₀ .rsi).toNat + (4 +
    (upCost ((lowOf m₀ 3088).toNat + 2240) 20 22 ((lowOf m₀ 3088).toNat + 2008) + (4 +
    (upCost ((lowOf m₀ 3088).toNat + 2240) 42 800 ((lowOf m₀ 3088).toNat + 1208) + (3 +
    (fiCost ((lowOf m₀ 3088).toNat + 296) ((lowOf m₀ 3088).toNat + 2240) 26 + (27 + (8 + 0)))))))))))))) ?_ ?_
  · unfold leafCostD
    have u20 : upCost ((lowOf m₀ 3088).toNat + 2240) 0 20 (reg m₀ .rsi).toNat =
        158 := up20 _ _
    have u20' : upCost ((lowOf m₀ 3088).toNat + 2240) 0 20 0 = 158 := up20 _ _
    have u22 : upCost ((lowOf m₀ 3088).toNat + 2240) 20 22
        ((lowOf m₀ 3088).toNat + 2008) = 168 := up22 _ _
    rw [u20, u20', u22]
    generalize cpCost ((lowOf m₀ 3088).toNat + 1208) ((lowOf m₀ 3088).toNat + 2240) 800 = a
    generalize stCost ((lowOf m₀ 3088).toNat + 2240) 344 = b
    generalize upCost ((lowOf m₀ 3088).toNat + 2240) 42 800 ((lowOf m₀ 3088).toNat + 1208) = c
    generalize fiCost ((lowOf m₀ 3088).toNat + 296) ((lowOf m₀ 3088).toNat + 2240) 26 = d
    omega
  -- L1 + memcpy800 (src frame2240!)
  refine (seg (by decide +kernel) wCkL1 hm h0).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callCp' 672 (A' := wLeafMid) (B := lowOf m₀ 3088) (N := 3096)
    (d := (lowOf m₀ 3088).toNat + 1208) (s := (lowOf m₀ 3088).toNat + 2240)
    (n := 800) (r := 0) (lo := 1208) (wl := 1208) (hi := 2008) ec hG h3 h1 h2
    rfl (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1208) rfl)).trans
      (at' 1208 (by omega)))
    ((congrArg BitVec.toNat (h1.regs .rsi (.ptr 0 2240) rfl)).trans
      (at' 2240 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 800) rfl)) rfl rfl (by omega)
    (by omega) (by omega)
    (by have hrsi : reg st.data .rsi =
            lowOf m₀ 3088 + BitVec.ofNat 64 2240 :=
          h1.regs .rsi (.ptr 0 2240) rfl
        rw [hrsi]
        exact mappedSub (h1.mapped 0 _ _ rfl) (show 2240 + 800 ≤ 3096 by omega))
    (by omega) (by omega) (by omega) (wStack (by omega)) hCc
    wSvL1).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- L2 + memset344
  refine (seg (by decide +kernel) wCkL2 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callSt 672 (A' := wLeafMid') (B := lowOf m₀ 3088) (N := 3096)
    (wl := 2240) (hi := 2584) (n := 344) (r := 0) (lo := 2240)
    (d := (lowOf m₀ 3088).toNat + 2240) es hG h3 h1 h2 rfl (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 2240) rfl)).trans
      (at' 2240 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 344) rfl)) rfl rfl (by omega)
    (by omega) (by omega) (by omega) (wStack (by omega)) hCs
    wSvL2).seq _ (fun st' h => ?_) rfl
  have hfill : Fill st.data 344 st'.data := by
    have := h.2
    rw [show (reg st.data .rdx).toNat = 344 from
      congrArg BitVec.toNat (h1.regs .rdx (.lit 344) rfl)] at this
    exact this
  have hfd : reg st.data .rdi = lowOf m₀ 3088 + BitVec.ofNat 64 2240 :=
    h1.regs .rdi (.ptr 0 2240) rfl
  have hfs : reg st.data .rsi = 0 := h1.regs .rsi _ rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  have h1 : Sat (wGeoD m₀ i x t) (wLeafPos 0) st'.data := h1.add fun j hj => by
    have hj : j < 8 := hj
    have := hfill hfs (336 + j) (by omega)
    rw [hfd, addr_add, show 2240 + (336 + j) = 2576 + j from by omega] at this
    exact this.trans (congrArg some (byteOf_zero j).symm)
  obtain ⟨m, pc⟩ := st'
  cases h3
  -- pos/got helpers (tfPass pattern)
  have getPos : ∀ {p : Nat} {L : List (Reg64 × Sym)} {m : MachineData},
      p < 136 → Sat (wGeoD m₀ i x t) ⟨L, ⟨0, 2576, 8, .lit p⟩ :: wLeafSlots⟩ m →
      posOf m (lowOf m₀ 3088 + BitVec.ofNat 64 2240) = p :=
    fun {p L m} hp h => by
      refine (posOfSlot (v := BitVec.ofNat 64 p) fun j hj => ?_).trans
        (ofNat_toNat' (by omega))
      rw [addr_add, show 2240 + (336 + j) = 2576 + j from by omega]
      exact h.slots _ (.head _) j hj
  have putPos : ∀ {p : Nat} {L : List (Reg64 × Sym)} {m : MachineData},
      Sat (wGeoD m₀ i x t) ⟨L, wLeafSlots⟩ m →
      posOf m (lowOf m₀ 3088 + BitVec.ofNat 64 2240) = p →
      Sat (wGeoD m₀ i x t) ⟨L, ⟨0, 2576, 8, .lit p⟩ :: wLeafSlots⟩ m :=
    fun {p L m} h hp => h.add fun j hj => by
      have := posSlot (h := lowOf m₀ 3088 + BitVec.ofNat 64 2240)
        (mappedSub (h.mapped 0 _ _ rfl) (by omega)) j hj
      rw [addr_add, hp, show 2240 + (336 + j) = 2576 + j from by omega] at this
      exact this
  have gc : ∀ {L : List (Reg64 × Sym)} {S : List Write} {m : MachineData},
      Sat (wGeoD m₀ i x t) ⟨L, S⟩ m →
      (⟨3, 0, 8, .label "memcpy"⟩ : Write) ∈ S →
      BytesAt m.dmem (gotAddr "memcpy")
        (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt) :=
    fun h hm => bytesAtWord (h.slots _ hm)
  have gs : ∀ {L : List (Reg64 × Sym)} {S : List Write} {m : MachineData},
      Sat (wGeoD m₀ i x t) ⟨L, S⟩ m →
      (⟨1, 0, 8, .label "memset"⟩ : Write) ∈ S →
      BytesAt m.dmem (gotAddr "memset")
        (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt) :=
    fun h hm => bytesAtWord (h.slots _ hm)
  obtain ⟨gc1, gc2, gc3, -⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨gs1, gs2, gs3, -⟩ := hgot.1 "memset" (.tail _ (.head _))
  have hmemC : (⟨3, 0, 8, .label "memcpy"⟩ : Write) ∈
      (wLeafUpCall 0 20 (.ptr 6 0)).slots := by
    simp [wLeafUpCall, wLeafSlots, wSaved, wGotF]
  have hmemC' : ∀ (p n : Nat) (src : Sym),
      (⟨3, 0, 8, .label "memcpy"⟩ : Write) ∈ (wLeafUpCall p n src).slots := by
    intro p n src
    simp [wLeafUpCall, wLeafSlots, wSaved, wGotF]
  have hmemS : (⟨1, 0, 8, .label "memset"⟩ : Write) ∈ wLeafFiCall.slots := by
    simp [wLeafFiCall, wLeafSlots, wSaved, wGotF]
  have hmemC2 : (⟨3, 0, 8, .label "memcpy"⟩ : Write) ∈ wLeafFiCall.slots := by
    simp [wLeafFiCall, wLeafSlots, wSaved, wGotF]
  -- L3 update20 seed (rsi region 6 = reg m₀ .rsi)
  refine (seg (by decide +kernel) wCkL3 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callUp 672 (A' := wLeafMid') (B := lowOf m₀ 3088) (N := 3096) (lo := 2240) (n := 20) (p := 0)
    (d := reg m₀ .rsi) eu hG h3 h1 h2 rfl (by omega) (by omega) (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 2240) rfl)
    (by have h := h1.regs .rsi (.ptr 6 0) rfl
        simpa [wGeoD, wGeoF, Geo.env, Geo.base, Env.base, Sym.eval] using h)
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 20) rfl))
    (getPos (by omega) h1) (by omega)
    (fun j hj => h2.kept _ (hseed.1 j hj)) hseed.2.1
    (by have ha := hseed.2.2
        unfold Apart at ha
        have hlow : (lowOf m₀ 3088).toNat + 3088 = (rspOf m₀).toNat := hB
        have hf : (rspOf m₀ - 3088#64).toNat = (lowOf m₀ 3088).toNat := rfl
        show (lowOf m₀ 3088).toNat + 2240 + 344 ≤ (reg m₀ .rsi).toNat ∨
          (reg m₀ .rsi).toNat + 20 ≤ (lowOf m₀ 3088).toNat + 2240
        omega)
    hrc.1 hrc.2.1 hrc.2.2 (gc h1 hmemC) gc2 gc3
    hRup hCu wSvL3).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := putPos h1 h4
  rw [show (0 + 20) % 136 = 20 from by decide] at h1
  obtain ⟨m, pc⟩ := st
  cases h3
  -- L4 update22 staging
  refine (seg (by decide +kernel) wCkL4 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have t4 := at' 2008 (by omega)
  refine (Run.cast (by rw [t4]) (callUp 672 (A' := wLeafMid') (B := lowOf m₀ 3088) (N := 3096) (lo := 2240)
    (n := 22) (p := 20) (d := lowOf m₀ 3088 + BitVec.ofNat 64 2008) eu hG h3
    h1 h2 rfl (by omega) (by omega) (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 2240) rfl)
    (h1.regs .rsi (.ptr 0 2008) rfl)
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 22) rfl))
    (getPos (by omega) h1) (by omega)
    (mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by unfold NoWrap; rw [t4]; omega) (by rw [t4]; omega)
    hrc.1 hrc.2.1 hrc.2.2 (gc h1 (hmemC' 20 22 (.ptr 0 2008))) gc2 gc3
    hRup hCu wSvL4)).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := putPos h1 h4
  rw [show (20 + 22) % 136 = 42 from by decide] at h1
  obtain ⟨m, pc⟩ := st
  cases h3
  -- L5 update800
  refine (seg (by decide +kernel) wCkL5 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have t5 := at' 1208 (by omega)
  refine (Run.cast (by rw [t5]) (callUp 672 (A' := wLeafMid') (B := lowOf m₀ 3088) (N := 3096) (lo := 2240)
    (n := 800) (p := 42) (d := lowOf m₀ 3088 + BitVec.ofNat 64 1208) eu hG h3
    h1 h2 rfl (by omega) (by omega) (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 2240) rfl)
    (h1.regs .rsi (.ptr 0 1208) rfl)
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 800) rfl))
    (getPos (by omega) h1) (by omega)
    (mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by unfold NoWrap; rw [t5]; omega) (by rw [t5]; omega)
    hrc.1 hrc.2.1 hrc.2.2 (gc h1 (hmemC' 42 800 (.ptr 0 1208))) gc2 gc3
    hRup hCu wSvL5)).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := putPos h1 h4
  rw [show (42 + 800) % 136 = 26 from by decide] at h1
  obtain ⟨m, pc⟩ := st
  cases h3
  -- L6 finalize
  refine (seg (by decide +kernel) wCkL6 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callFi (A' := wLeafEpi) (B := lowOf m₀ 3088) (N := 3096) (lo := 2240) (o := 2208) (p := 26) ef hG h3
    h1 h2 rfl (by omega) (by omega) (by omega) (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 2208) rfl)
    (h1.regs .rsi (.ptr 0 2240) rfl) (getPos (by omega) h1) (by omega)
    hrc.1 hrc.2.1 hrc.2.2 (fun l hl => ?_) hgot.2
    hRfi hCf wSvL6).seq _ (fun st h => ?_) rfl
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨gc h1 hmemC2, gc2, gc3⟩
    · cases List.mem_singleton.mp hl
      exact ⟨gs h1 hmemS, gs2, gs3⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- L7 + epilogue
  refine (seg (by decide +kernel) wCkL7 h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcJ h3 (hw.label (j := 606) rfl)
  subst h3
  refine (seg (by decide +kernel) wCkEpi h1 h2).seq 0 (fun st h => ?_) ?_
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    show Done (WR m₀) m₀ st
    exact wDoneOf (by
        intro j hj1 hj2
        have hj : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [wGeoD, wvD, wv', wv, mv])
      (by simp only [wGeoD, wGeoF, Geo.base, List.getElem?_cons_zero, Option.map_some,
            Option.getD_some]
          rw [show BitVec.ofInt 64 3096 = BitVec.ofNat 64 (3088 + 8) from rfl,
            low_add m₀ 3088 8])
      (by simp [wGeoD, wvD, wv', wv, mv, Geo.env]) h1 h2 h3
  · omega


end WotsLeaf

/-! ## Ronde 3 bridges: lane D cost/interface = section cost/interface -/
namespace WotsLeaf
open NativeRustcX64 NativeRustcX64.Sym
open _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime

variable [Host]

/-- Lane D's leaf cost is definitionally the corrected `leafCost`. -/
theorem leafCostD_eq (m₀ : MachineData) :
    leafCostD m₀ = leafCost (lowOf m₀ 3088).toNat := rfl

theorem leafCostD_eq' (m₀ : MachineData) :
    leafCostD m₀ = if 8 ∣ (lowOf m₀ 3088).toNat then 48162 else 54215 :=
  leafCost_eq _

/-- `wStepRun` now names the proved lane D step run (SORRY-7). -/
theorem wStepRun {kw kc ks kk : Nat} {C : Int64 → Prop} {m₀ : MachineData} :
    WStepRunPropD (kw := kw) (kc := kc) (ks := ks) (kk := kk) C m₀ :=
  wStepRunD

/-- `wLeafRun` now names the lane D leaf run (SORRY-8). -/
theorem wLeafRun {kw kc ks kk ku kf : Nat} {C : Int64 → Prop}
    {m₀ : MachineData} :
    WLeafRunPropD (kw := kw) (kc := kc) (ks := ks) (kk := kk)
      (ku := ku) (kf := kf) C m₀ :=
  wLeafRunD

end WotsLeaf

#print axioms WotsLeaf.wots_exact
#print axioms WotsLeaf.wStepRunD
#print axioms WotsLeaf.wLeafRunD
#print axioms WotsLeaf.wStepRun
#print axioms WotsLeaf.wLeafRun
#print axioms WotsLeaf.wExact
#print axioms WotsLeaf.wSatSucc
#print axioms WotsLeaf.wStepCostId
#print axioms WotsLeaf.wFinalAux
#print axioms WotsLeaf.wChainComp
#print axioms WotsLeaf.wExactComp
#print axioms WotsLeaf.wSomeTotal
#print axioms WotsLeaf.wCost_eq
#print axioms WotsLeaf.someCost_eq
#print axioms WotsLeaf.leafCost_eq
#print axioms WotsLeaf.wWinD_R
#print axioms WotsLeaf.wBaseEval
#print axioms WotsLeaf.wCkC1c
#print axioms WotsLeaf.wCkD2c

/-! Final4 laneE+chain-enc+probe test appendix -/
namespace WotsLeaf
open NativeRustcX64 NativeRustcX64.Sym
open _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime
variable [Host]
attribute [local irreducible] _root_.Sphincs.digits
/-! ## None path (E4 + doneOf), pc 603 → Done in 10 -/

theorem wNoneRunE {kw : Nat} {C : Int64 → Prop} {m₀ : MachineData}
    (hw : Placed wCode kw) (hm₀ : WPre m₀)
    (hC : ∀ pc, At wCode kw pc → C pc)
    (m : MachineData) (hm : Sat (wGeoF m₀) wNone m) (h0 : Fr m₀ (WR m₀) m) :
    Run (In C m₀ (WR m₀)) (Done (WR m₀) m₀) 10
      ⟨m, Host.addrOf (kw + 603)⟩ := by
  have hG := wGeoF_ok hm₀
  obtain ⟨⟨hstk, -, hout⟩, -⟩ := hm₀
  have hnw := low_noWrap hstk
  unfold NoWrap at hnw
  have hW : ∀ p, Win (wGeoF m₀).regions [(0, 680, 3088), (4, 0, 1)] p →
      WR m₀ p := by
    intro p hp
    obtain ⟨a, ha, b, n, hb, h1, h2⟩ := hp
    simp only [List.mem_cons, List.mem_singleton] at ha
    rcases ha with rfl | rfl | ha
    · refine .inr ?_
      have hb' : b = lowOf m₀ 3088 ∧ n = 3096 := by
        have hreg : (wGeoF m₀).regions[0]? = some (lowOf m₀ 3088, 3096) := rfl
        rw [hreg] at hb; cases hb; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hb'
      rw [inRange_iff (by omega)]
      dsimp only at h1 h2
      omega
    · refine .inl ?_
      have hb' : b = reg m₀ .rdi ∧ n = 61 := by
        have hreg : (wGeoF m₀).regions[4]? = some (reg m₀ .rdi, 61) := rfl
        rw [hreg] at hb; cases hb; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hb'
      rw [inRange_iff hout.2.1]
      dsimp only at h1 h2
      omega
    · cases ha
  refine (segF (i := 603) (j := 615) (Host.addrOf (kw + 615)).toBitVec hG hw (by decide +kernel) wE4check
    hm h0 nofun hC hW).seq 0 (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  show Done (WR m₀) m₀ st
  exact wDoneOf (by
        intro j hj1 hj2
        have hj : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [wGeoF, wv, mv])
    (by simp only [wGeoF, Geo.base, List.getElem?_cons_zero, Option.map_some,
          Option.getD_some]
        rw [show BitVec.ofInt 64 3096 = BitVec.ofNat 64 (3088 + 8) from rfl,
          low_add m₀ 3088 8])
    (by simp [wGeoF, wv, mv, Geo.env]) h1 h2 h3

/-! ## Chain geometry: digit bytes at 688..727 as vars 20..59

The digit slots survive every chain/leaf segment and call window
(all writes are at offsets ≥ 728 or ≤ 672), so carrying them in every
Abs is what preserves the digit bytes through the black-box step/leaf
runs. Step/leaf below are lane D's, copied with `wBaseSlotsE` /
`wLeafSlotsE` (base slots ++ digit slots) and geometry `wGeoChainE`. -/

def wDigitSlots : List Write :=
  (List.range 40).map fun j => ⟨0, 688 + j, 1, .var (20 + j)⟩

def wvE (m₀ : MachineData) (ds : List Nat) (i x t : Nat) : Nat → BitVec 64 :=
  fun j => if 20 ≤ j ∧ j < 60 then BitVec.ofNat 64 (ds.getD (j - 20) 0)
    else wvD m₀ i x t j

def wGeoChainE (m₀ : MachineData) (ds : List Nat) (i x t : Nat) : Geo :=
  ⟨(wGeoF m₀).regions, wvE m₀ ds i x t, (wGeoF m₀).ro⟩

def wShE2 : Shape :=
  { wShF with bounds := [(14, 16), (15, 40), (19, 15)] ++
      (List.range 40).map fun j => (20 + j, 16) }

def wBaseSlotsE : List Write := wBaseSlots ++ wDigitSlots
def wLeafSlotsE : List Write := wLeafSlots ++ wDigitSlots
def wWinE : List (Nat × Nat × Nat) := [(0, 0, 3088), (4, 0, 61)]

theorem wGeoChainE_ok {m₀ : MachineData} (hm : WPre m₀) {ds : List Nat}
    (hds : ∀ x ∈ ds, x ≤ 15) (hlen : ds.length = 40)
    {i x t : Nat} (hi : i < 40) (hx : x < 16) (ht : t < 15) :
    (wGeoChainE m₀ ds i x t).Ok wShE2 := by
  have h := wGeoF_ok hm
  refine ⟨h.sizes, h.ro, h.noWrap, h.apart, h.labels, ⟨?_, ?_, ?_, ?_⟩,
    h.aliases, h.gots⟩
  · have e : ((wvE m₀ ds i x t) 14).toNat = x := by
      simp [wvE, wvD, wv', Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
    show ((wvE m₀ ds i x t) 14).toNat < 16; omega
  · have e : ((wvE m₀ ds i x t) 15).toNat = i := by
      simp [wvE, wvD, wv', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    show ((wvE m₀ ds i x t) 15).toNat < 40; omega
  · have e : ((wvE m₀ ds i x t) 19).toNat = t := by
      simp [wvE, wvD, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega)]
    show ((wvE m₀ ds i x t) 19).toNat < 15; omega
  · -- digit bounds
    have key : ∀ (l : List Nat), AllOf (fun p : Nat × Nat =>
        ((wvE m₀ ds i x t) p.1).toNat < p.2)
        (l.map fun j => (20 + j, 16)) := by
      intro l
      induction l with
      | nil => trivial
      | cons j l ih =>
        refine ⟨?_, ih⟩
        by_cases hj : j < 40
        · have hle : ds.getD j 0 ≤ 15 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            exact hds _ (List.getElem_mem _)
          have e : ((wvE m₀ ds i x t) (20 + j)).toNat = ds.getD j 0 := by
            have hb : 20 ≤ 20 + j ∧ 20 + j < 60 := by omega
            simp only [wvE, hb, and_self, if_true, Nat.add_sub_cancel_left,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ds.getD j 0 < 2 ^ 64 by omega)]
          show ((wvE m₀ ds i x t) (20 + j)).toNat < 16; omega
        · have e : ds.getD j 0 = 0 := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega)]; rfl
          have e2 : ((wvE m₀ ds i x t) (20 + j)).toNat = ds.getD j 0 := by
            rw [e]
            have h1 : ¬ (20 ≤ 20 + j ∧ 20 + j < 60) := by omega
            have h2 : ¬ (20 + j = 19) := by omega
            have h3 : ¬ (20 + j = 14) := by omega
            have h4 : ¬ (20 + j = 15) := by omega
            have h5 : ¬ (20 + j = 16) := by omega
            have h6 : ¬ (20 + j = 17) := by omega
            have h7 : ¬ (20 + j = 18) := by omega
            simp only [wvE, if_neg h1, wvD, if_neg h2, wv', if_neg h3,
              if_neg h4, if_neg h5, if_neg h6, if_neg h7]
            obtain ⟨k, rfl⟩ : ∃ k, j = 40 + k := ⟨j - 40, by omega⟩
            rw [show 20 + (40 + k) = k + 60 from by omega]
            rfl
          show ((wvE m₀ ds i x t) (20 + j)).toNat < 16
          rw [e2, e]; omega
    exact key (List.range 40)

theorem wWinE_R {m₀ : MachineData} {ds : List Nat} {i x t : Nat}
    (hnw : (lowOf m₀ 3088).toNat + 3096 ≤ 2 ^ 64)
    (hout : (reg m₀ .rdi).toNat + 61 ≤ 2 ^ 64)
    (p : BitVec 64) (hp : Win (wGeoChainE m₀ ds i x t).regions wWinE p) : WR m₀ p := by
  obtain ⟨a, ha, b, n, hb, h1, h2⟩ := hp
  simp only [wWinE, List.mem_cons, List.mem_singleton] at ha
  rcases ha with rfl | rfl | ha
  · refine .inr ?_
    have hb' : b = lowOf m₀ 3088 ∧ n = 3096 := by
      have hreg : (wGeoChainE m₀ ds i x t).regions[0]? = some (lowOf m₀ 3088, 3096) := rfl
      rw [hreg] at hb; cases hb; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hb'
    rw [inRange_iff (by omega)]
    dsimp only at h1 h2
    omega
  · refine .inl ?_
    have hb' : b = reg m₀ .rdi ∧ n = 61 := by
      have hreg : (wGeoChainE m₀ ds i x t).regions[4]? = some (reg m₀ .rdi, 61) := rfl
      rw [hreg] at hb; cases hb; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hb'
    rw [inRange_iff hout]
    dsimp only at h1 h2
    omega
  · cases ha

/-! ## Head / tail Abs (digit slots carried; current digest slots are
written by head as `load 2 (20i)` and read by tail as `load 0 792`,
so they are in neither Abs) -/

def wDigitExpr (j : Nat) : Sym :=
  .un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var j))

def wHeadCond (j : Nat) : SBool :=
  SBool.and (SBool.not (SBool.cmp .ult .W64 (wDigitExpr j) (.lit 14)))
    (SBool.not (SBool.cmp .eq .W64 (wDigitExpr j) (.lit 14)))

def wBase4 : List Write :=
  ⟨0, 760, 8, .ptr 5 0⟩ :: ⟨0, 864, 8, .ptr 4 0⟩ :: ⟨0, 872, 8, .ptr 6 0⟩ ::
    ⟨0, 1032, 8, .ptr 2 0⟩ :: wSaved ++ wGotF

def wHeadEE (i : Nat) : Abs :=
  ⟨[(.rax, .lit i)] ++ wStepRegs 680, wBase4 ++ wDigitSlots⟩

def wHeadOutE (i : Nat) : Abs :=
  ⟨[(.r13, wDigitExpr (20 + i))] ++ wStepRegs 680,
   ⟨0, 784, 8, .lit i⟩ :: ⟨0, 816, 8, .lit (5 * i)⟩ :: wBase4 ++ wDigitSlots⟩

def wTailEE (i : Nat) : Abs :=
  ⟨wStepRegs 680,
   ⟨0, 784, 8, .lit i⟩ :: ⟨0, 816, 8, .lit (5 * i)⟩ :: wBase4 ++ wDigitSlots⟩

def wTailOutE (i : Nat) : Abs :=
  ⟨[(.rax, .lit (i + 1))] ++ wStepRegs 680,
   ⟨0, 784, 8, .lit i⟩ :: ⟨0, 816, 8, .lit (5 * i)⟩ :: wBase4 ++ wDigitSlots⟩
/-- Step entry 279: r13 = t (var 19), counter slot = t. -/
def wStepDE : Abs :=
  ⟨(.r13, .var 19) :: wStepRegs 680, wBaseSlotsE⟩
/-- a1 call site 302: memset344 dst 1208. -/
def wStepA1CallE : Abs :=
  ⟨[(.rdi, .ptr 0 1208), (.rsi, .lit 0), (.rdx, .lit 344), (.r13, .var 19)] ++
    wStepRegs 672, wBaseSlotsE⟩
/-- After memset: pos 1544 = 0 (Fill), r13 = t. -/
def wStepA2E : Abs :=
  ⟨(.r13, .var 19) :: wStepRegs 680,
   ⟨0, 1544, 8, .lit 0⟩ :: wBaseSlotsE⟩
/-- After a2 (pos 20, r15 = 20), at _8 365. -/
def wStepBE : Abs :=
  ⟨(.r15, .lit 20) :: (.r13, .var 19) :: wStepRegs 680,
   ⟨0, 1544, 8, .lit 20⟩ :: wBaseSlotsE⟩
/-- After b: counter t+1, r13 = 22, rbp = addr src 882, at _9 377. -/
def wStepC1E : Abs :=
  ⟨[(.r15, .lit 20), (.r13, .lit 22), (.rbp, .ptr 0 882)] ++ wStepRegs 680,
   ⟨0, 1544, 8, .lit 20⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- c1 call site 391: memcpy22 dst 1428 src 882. -/
def wStepC1CallE : Abs :=
  ⟨[(.rdi, .ptr 0 1428), (.rsi, .ptr 0 882), (.rdx, .lit 22), (.rbx, .lit 22),
    (.r15, .ptr 0 1428), (.r13, .lit 22), (.rbp, .ptr 0 882), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 20⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After memcpy22, at 392: rbx = 22 survives. -/
def wStepC1bE : Abs :=
  ⟨[(.rbx, .lit 22), (.r15, .ptr 0 1428), (.r13, .lit 22), (.rbp, .ptr 0 882),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 20⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After c1b (pos 42, r15 = 42), at _13 372. -/
def wStepC2E : Abs :=
  ⟨[(.rbx, .lit 22), (.r15, .lit 42), (.r13, .lit 22), (.rbp, .ptr 0 882),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After c2 (r13 = 0, rbp = 904), at _14 451. rbx still 22. -/
def wStepD1E : Abs :=
  ⟨[(.rbx, .lit 22), (.r15, .lit 42), (.r13, .lit 0), (.rbp, .ptr 0 904),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After d1: r13 = 20, rbp = current src 1176, at _15 460. -/
def wStepD2E : Abs :=
  ⟨[(.rbx, .lit 22), (.r15, .lit 42), (.r13, .lit 20), (.rbp, .ptr 0 1176),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- d2 call site 474: memcpy20 dst 1450 src 1176. -/
def wStepD2CallE : Abs :=
  ⟨[(.rdi, .ptr 0 1450), (.rsi, .ptr 0 1176), (.rdx, .lit 20), (.rbx, .lit 20),
    (.r15, .ptr 0 1450), (.r13, .lit 20), (.rbp, .ptr 0 1176), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After memcpy20, at 475. -/
def wStepD2bE : Abs :=
  ⟨[(.rbx, .lit 20), (.r15, .ptr 0 1450), (.r13, .lit 20), (.rbp, .ptr 0 1176),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After d2b (pos 62), at _19 455. -/
def wStepD3E : Abs :=
  ⟨[(.rbx, .lit 20), (.r15, .lit 62), (.r13, .lit 20), (.rbp, .ptr 0 1176),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After d3 (r13 = 0, rbp = 1196), at _20 534. -/
def wStepE1E : Abs :=
  ⟨[(.rbx, .lit 20), (.r15, .lit 62), (.r13, .lit 0), (.rbp, .ptr 0 1196),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- e1 call site 539: memcpy200 dst 812 src 1208, r13 = 812. -/
def wStepE1CallE : Abs :=
  ⟨[(.rdi, .ptr 0 2008), (.rsi, .ptr 0 1208), (.rdx, .lit 200), (.rbx, .lit 20),
    (.r15, .lit 62), (.r13, .ptr 0 2008), (.rbp, .ptr 0 1196),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After memcpy200, at 540. -/
def wStepE2E : Abs :=
  ⟨[(.rbx, .lit 20), (.r15, .lit 62), (.r13, .ptr 0 2008), (.rbp, .ptr 0 1196),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- e2b call site 547: memset136 dst 1040, rbx reloaded. -/
def wStepE2CallE : Abs :=
  ⟨[(.rdi, .ptr 0 1040), (.rsi, .lit 0), (.rdx, .lit 136), (.rbx, .label "memset"),
    (.r15, .lit 62), (.r13, .ptr 0 2008), (.rbp, .ptr 0 1040),
    (.r12, .label "memcpy"), (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After memset136, at 548. -/
def wStepE3E : Abs :=
  ⟨[(.rbx, .label "memset"), (.r15, .lit 62), (.r13, .ptr 0 2008),
    (.rbp, .ptr 0 1040), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
    (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- e3 call site 551: memcpy62 dst 1040 src 1408 len 62. -/
def wStepE3CallE : Abs :=
  ⟨[(.rdi, .ptr 0 1040), (.rsi, .ptr 0 1408), (.rdx, .lit 62),
    (.rbx, .label "memset"), (.r15, .lit 62), (.r13, .ptr 0 2008),
    (.rbp, .ptr 0 1040), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
    (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After memcpy62, at 552 (same regs as wStepE3E). -/
def wStepE4E : Abs := wStepE3E
/-- e4 call site 589: keccak_f state 1040, rdi = 812. -/
def wStepE4CallE : Abs :=
  ⟨[(.rdi, .ptr 0 2008), (.rbx, .label "memset"), (.r15, .lit 62),
    (.r13, .ptr 0 2008), (.rbp, .ptr 0 1040), (.r12, .label "memcpy"),
    (.r14, .ptr 0 1408), (.rsp, .ptr 0 672)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- After keccak_f, at 590. -/
def wStepE5E : Abs :=
  ⟨[(.rbx, .label "memset"), (.r15, .lit 62), (.r13, .ptr 0 2008),
    (.rbp, .ptr 0 1040), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
    (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- Step exit (590..602 cond _6): counter/r13 = t+1 expr, pos slot kept. -/
def wStepNextE : Abs :=
  ⟨(.r13, .bin .add .W64 (.var 19) (.lit 1)) :: wStepRegs 680,
   ⟨0, 1544, 8, .lit 62⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
/-- Tail entry form (same Abs; geo var 19 = 15 after transfer). -/
def wTailDE : Abs := wStepNextE
/-! ## Leaf Abs chain. rbx = sig staging 1208, r15 = hasher 2240. -/
def wLeafDE : Abs :=
  ⟨[(.rbx, .label "memset"), (.r12, .label "memcpy"), (.rsp, .ptr 0 680)],
   wLeafSlotsE⟩
def wLeafL1CallE : Abs :=
  ⟨[(.rdi, .ptr 0 1208), (.rsi, .ptr 0 2240), (.rdx, .lit 800), (.rbx, .ptr 0 1208),
    (.r12, .label "memcpy"), (.rsp, .ptr 0 672)], wLeafSlotsE⟩
def wLeafMidE : Abs :=
  ⟨[(.rbx, .ptr 0 1208), (.r12, .label "memcpy"), (.rsp, .ptr 0 680)],
   wLeafSlotsE⟩
def wLeafL2CallE : Abs :=
  ⟨[(.rdi, .ptr 0 2240), (.rsi, .lit 0), (.rdx, .lit 344), (.rbx, .ptr 0 1208),
    (.r15, .ptr 0 2240), (.r12, .label "memcpy"), (.rsp, .ptr 0 672)],
   wLeafSlotsE⟩
def wLeafPosE (p : Nat) : Abs :=
  ⟨[(.rbx, .ptr 0 1208), (.r15, .ptr 0 2240), (.r12, .label "memcpy"),
    (.rsp, .ptr 0 680)], ⟨0, 2576, 8, .lit p⟩ :: wLeafSlotsE⟩
def wLeafUpCallE (p n : Nat) (src : Sym) : Abs :=
  ⟨[(.rdi, .ptr 0 2240), (.rsi, src), (.rdx, .lit n), (.rbx, .ptr 0 1208),
    (.r15, .ptr 0 2240), (.r12, .label "memcpy"), (.rsp, .ptr 0 672)],
   ⟨0, 2576, 8, .lit p⟩ :: wLeafSlotsE⟩
def wLeafFiCallE : Abs :=
  ⟨[(.rdi, .ptr 0 2208), (.rsi, .ptr 0 2240), (.rbx, .ptr 0 1208),
    (.r15, .ptr 0 2240), (.r12, .label "memcpy"), (.rsp, .ptr 0 672)],
   ⟨0, 2576, 8, .lit 26⟩ :: wLeafSlotsE⟩
/-- After finalize, at 652 (pos slot dropped: finalize may write hasher). -/
def wLeafEpiE : Abs :=
  ⟨[(.rbx, .ptr 0 1208), (.r15, .ptr 0 2240), (.r12, .label "memcpy"),
    (.rsp, .ptr 0 680)], wLeafSlotsE⟩

/-! Lane D composition (append inside namespace WotsLeaf, after Abs defs). -/

/-- Step interface with digit slots carried (lane D + wDigitSlots). -/
abbrev WStepRunPropE {kw kc ks kk : Nat} (C : Int64 → Prop)
    (m₀ : MachineData) (ds : List Nat) : Prop :=
  Placed wCode kw → Placed Common.Memcpy.code kc →
  Placed Common.Memset.code ks → Placed Common.KeccakF.code kk →
  WPre m₀ → (∀ x ∈ ds, x ≤ 15) → ds.length = 40 →
  (∀ pc, AtL [(wCode, kw), (Common.Memcpy.code, kc), (Common.Memset.code, ks),
    (Common.KeccakF.code, kk)] pc → C pc) →
  ∀ (t i x : Nat) (m : MachineData), t < 15 → i < 40 → x < 16 →
    Sat (wGeoChainE m₀ ds i x t) wStepDE m → Fr m₀ (WR m₀) m →
    Run (In C m₀ (WR m₀))
      (fun st => (Sat (wGeoChainE m₀ ds i x (t + 1)) wStepDE st.data ∧
          Fr m₀ (WR m₀) st.data) ∧
        st.pc = Host.addrOf (kw + (if t + 1 = 15 then 247 else 279)))
      (stepCost (lowOf m₀ 3088).toNat + (if t + 1 = 15 then 1 else 0))
      ⟨m, Host.addrOf (kw + 279)⟩

/-- Leaf interface with digit slots carried (lane D + wDigitSlots). -/
abbrev WLeafRunPropE {kw kc ks kk ku kf : Nat} (C : Int64 → Prop)
    (m₀ : MachineData) (ds : List Nat) : Prop :=
  Placed wCode kw → Placed Common.Memcpy.code kc →
  Placed Common.Memset.code ks → Placed Common.KeccakF.code kk →
  Placed Common.Update.code ku → Placed Common.Finalize.code kf →
  WPre m₀ → (∀ x ∈ ds, x ≤ 15) → ds.length = 40 →
  (∀ pc, AtL [(wCode, kw), (Common.Memcpy.code, kc), (Common.Memset.code, ks),
    (Common.KeccakF.code, kk), (Common.Update.code, ku),
    (Common.Finalize.code, kf)] pc → C pc) →
  ∀ (i x t : Nat) (m : MachineData), i < 40 → x < 16 → t < 15 →
    Sat (wGeoChainE m₀ ds i x t) wLeafDE m → Fr m₀ (WR m₀) m →
    Run (In C m₀ (WR m₀)) (Done (WR m₀) m₀) (leafCostD m₀)
      ⟨m, Host.addrOf (kw + 618)⟩

/-! ## Segment checks (decide+kernel) -/
theorem wCkA1E : check wShE2 wWinE wStepDE ((wCode.drop 279).take (303 - 279))
    wStepA1CallE = some (.call "memset", 23) := by decide +kernel
theorem wCkA2E : check wShE2 wWinE wStepA2E ((wCode.drop 303).take (315 - 303))
    wStepBE = some (.cond (.lit true) ".LWotsLeaf_8", 12) := by decide +kernel
theorem wCkBE : check wShE2 wWinE wStepBE ((wCode.drop 365).take (371 - 365))
    wStepC1E = some (.jump ".LWotsLeaf_9", 5) := by decide +kernel
theorem wCkC1bE : check wShE2 wWinE wStepC1bE ((wCode.drop 392).take (397 - 392))
    wStepC2E = some (.cond (.lit true) ".LWotsLeaf_13", 5) := by decide +kernel
theorem wCkC2E : check wShE2 wWinE wStepC2E ((wCode.drop 372).take (377 - 372))
    wStepD1E = some (.cond (.lit true) ".LWotsLeaf_14", 4) := by decide +kernel
theorem wCkD1E : check wShE2 wWinE wStepD1E ((wCode.drop 451).take (455 - 451))
    wStepD2E = some (.jump ".LWotsLeaf_15", 3) := by decide +kernel
theorem wCkD2bE : check wShE2 wWinE wStepD2bE ((wCode.drop 475).take (480 - 475))
    wStepD3E = some (.cond (.lit true) ".LWotsLeaf_19", 5) := by decide +kernel
theorem wCkD3E : check wShE2 wWinE wStepD3E ((wCode.drop 455).take (460 - 455))
    wStepE1E = some (.cond (.lit true) ".LWotsLeaf_20", 4) := by decide +kernel
theorem wCkE1E : check wShE2 wWinE wStepE1E ((wCode.drop 534).take (540 - 534))
    wStepE1CallE = some (.call "memcpy", 5) := by decide +kernel
theorem wCkE2aE : check wShE2 wWinE wStepE2E ((wCode.drop 540).take (542 - 540))
    wStepE2E = some (.cond (.lit false) ".LWotsLeaf_27", 2) := by decide +kernel
theorem wCkE2bE : check wShE2 wWinE wStepE2E ((wCode.drop 542).take (548 - 542))
    wStepE2CallE = some (.call "memset", 6) := by decide +kernel
theorem wCkE3E : check wShE2 wWinE wStepE3E ((wCode.drop 548).take (552 - 548))
    wStepE3CallE = some (.call "memcpy", 4) := by decide +kernel
theorem wCkE4E : check wShE2 wWinE wStepE4E ((wCode.drop 552).take (590 - 552))
    wStepE4CallE = some (.call Common.KeccakF.entryLabel, 38) := by decide +kernel
theorem wCkE5E : check wShE2 wWinE wStepE5E ((wCode.drop 590).take (602 - 590))
    wStepNextE = some (.cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.var 19) (.lit 1)) (.lit 15))) ".LWotsLeaf_6", 12) := by
  decide +kernel
theorem wCkJmpE : check wShE2 wWinE wStepNextE ((wCode.drop 602).take (603 - 602))
    wTailDE = some (.jump ".LWotsLeaf_22", 1) := by decide +kernel
theorem wCkL1E : check wShE2 wWinE wLeafDE ((wCode.drop 618).take (624 - 618))
    wLeafL1CallE = some (.call "memcpy", 5) := by decide +kernel
theorem wCkL2E : check wShE2 wWinE wLeafMidE ((wCode.drop 624).take (637 - 624))
    wLeafL2CallE = some (.call "memset", 13) := by decide +kernel
theorem wCkL3E : check wShE2 wWinE (wLeafPosE 0) ((wCode.drop 637).take (641 - 637))
    (wLeafUpCallE 0 20 (.ptr 6 0)) =
    some (.call Common.Update.entryLabel, 4) := by decide +kernel
theorem wCkL4E : check wShE2 wWinE (wLeafPosE 20) ((wCode.drop 641).take (645 - 641))
    (wLeafUpCallE 20 22 (.ptr 0 2008)) =
    some (.call Common.Update.entryLabel, 4) := by decide +kernel
theorem wCkL5E : check wShE2 wWinE (wLeafPosE 42) ((wCode.drop 645).take (649 - 645))
    (wLeafUpCallE 42 800 (.ptr 0 1208)) =
    some (.call Common.Update.entryLabel, 4) := by decide +kernel
theorem wCkL6E : check wShE2 wWinE (wLeafPosE 26) ((wCode.drop 649).take (652 - 649))
    wLeafFiCallE = some (.call Common.Finalize.entryLabel, 3) := by decide +kernel
theorem wCkL7E : check wShE2 wWinE wLeafEpiE ((wCode.drop 652).take (679 - 652))
    wLeafEpiE = some (.jump ".LWotsLeaf_25", 27) := by decide +kernel
theorem wCkEpiE : check wShE2 wWinE wLeafEpiE ((wCode.drop 606).take (615 - 606))
    wOut = some (.ret (.var 11), 8) := by decide +kernel

set_option maxRecDepth 8192 in
/-- Eval of base-slot syms is unchanged when only var 19 changes. -/
theorem wBaseEvalE {m₀ : MachineData} {ds : List Nat} {i x t t' : Nat}
    {m : MachineData} {v : Sym}
    (hv : v ∈ [Sym.var 15, .bin .mul .W64 (.lit 5) (.var 15),
      .ptr 5 0, .ptr 4 0, .ptr 6 0, .ptr 2 0, .var 5, .var 7, .var 8,
      .var 9, .var 10, .var 6, .var 11, .label "memset", .label "memcpy"] ∨
      ∃ j < 40, v = .var (20 + j)) :
    v.eval ((wGeoChainE m₀ ds i x t).env m 0) =
      v.eval ((wGeoChainE m₀ ds i x t').env m 0) := by
  rcases hv with hv | ⟨j, hj, rfl⟩
  · simp only [List.mem_cons, List.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | hv
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    · cases hv
  · have hb : 20 ≤ 20 + j ∧ 20 + j < 60 := by omega
    simp [Sym.eval, wGeoChainE, wvE, Geo.env, hb]

/-- Step exit Abs in geo t transfers to wStepDE in geo t+1. -/
theorem wSatSuccE {m₀ : MachineData} {ds : List Nat} {i x t : Nat}
    {m : MachineData} (h : Sat (wGeoChainE m₀ ds i x t) wStepNextE m) :
    Sat (wGeoChainE m₀ ds i x (t + 1)) wStepDE m := by
  refine ⟨fun r v hr => ?_, fun w hw j hj => ?_, h.mapped⟩
  · have hmem := mem_of_lookupReg hr
    simp only [wStepDE, wStepRegs, List.mem_cons, List.mem_singleton] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hmem
    · have := h.regs .r13 _ rfl
      rw [this]
      have hb1 : ¬ (20 ≤ 19 ∧ 19 < 60) := by omega
      simp only [addEval, Sym.eval, wGeoChainE, Geo.env, wvE, if_neg hb1,
        wvD, if_pos rfl]
      show BinOp.add.apply Width.W64 (BitVec.ofNat 64 t) 1#64 =
        BitVec.ofNat 64 (t + 1)
      rw [show BinOp.add.apply Width.W64 (BitVec.ofNat 64 t) 1#64 =
          BitVec.ofNat 64 t + 1#64 from rfl]
      exact (BitVec.ofNat_add t 1).symm
    · exact h.regs .rbx _ rfl
    · exact h.regs .r12 _ rfl
    · exact h.regs .r14 (.ptr 0 1408) (by rfl)
    · exact h.regs .rsp (.ptr 0 680) (by rfl)
    · cases hmem
  · have hw' : w ∈ wStepNextE.slots := by
      simp only [wStepNextE, wStepDE] at hw ⊢
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
    have := h.slots w hw' j hj
    rw [show (wGeoChainE m₀ ds i x (t + 1)).base = (wGeoChainE m₀ ds i x t).base from rfl,
      this]
    congr 2
    apply wBaseEvalE
    have hw0 : w ∈ wBaseSlotsE := hw
    simp only [wBaseSlotsE, wBaseSlots, wSaved, wGotF, wDigitSlots,
      List.mem_append, List.mem_cons, List.mem_singleton, List.mem_map,
      List.mem_range, List.not_mem_nil, or_false] at hw0
    rcases hw0 with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl) | (rfl | rfl)) | ⟨k, hk, rfl⟩
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inr ⟨k, hk, rfl⟩
def wStepA2E' : Abs := ⟨wStepA2E.regs, wBaseSlotsE⟩
def wLeafMidE' : Abs := ⟨(wLeafPosE 0).regs, wLeafSlotsE⟩

theorem wSvA1E : (survive [(0, 1208, 1552)] wStepA1CallE wStepA2E' &&
    winOk wShE2 [(0, 1208, 1552)] && slotsIn wShE2 wStepA1CallE) = true := by
  decide +kernel
theorem wSvC1E : (survive [(0, 1428, 1450)] wStepC1CallE wStepC1bE &&
    winOk wShE2 [(0, 1428, 1450)] && slotsIn wShE2 wStepC1CallE) = true := by
  decide +kernel
theorem wSvD2E : (survive [(0, 1450, 1470)] wStepD2CallE wStepD2bE &&
    winOk wShE2 [(0, 1450, 1470)] && slotsIn wShE2 wStepD2CallE) = true := by
  decide +kernel
theorem wSvE1E : (survive [(0, 2008, 2208)] wStepE1CallE wStepE2E &&
    winOk wShE2 [(0, 2008, 2208)] && slotsIn wShE2 wStepE1CallE) = true := by
  decide +kernel
theorem wSvE2E : (survive [(0, 1040, 1176)] wStepE2CallE wStepE3E &&
    winOk wShE2 [(0, 1040, 1176)] && slotsIn wShE2 wStepE2CallE) = true := by
  decide +kernel
theorem wSvE3E : (survive [(0, 1040, 1102)] wStepE3CallE wStepE4E &&
    winOk wShE2 [(0, 1040, 1102)] && slotsIn wShE2 wStepE3CallE) = true := by
  decide +kernel
theorem wSvE4E : (survive [(0, 384, 672), (0, 2008, 2208)] wStepE4CallE wStepE5E &&
    winOk wShE2 [(0, 384, 672), (0, 2008, 2208)] &&
    slotsIn wShE2 wStepE4CallE) = true := by decide +kernel
theorem wSvL1E : (survive [(0, 1208, 2008)] wLeafL1CallE wLeafMidE &&
    winOk wShE2 [(0, 1208, 2008)] && slotsIn wShE2 wLeafL1CallE) = true := by
  decide +kernel
theorem wSvL2E : (survive [(0, 2240, 2584)] wLeafL2CallE wLeafMidE' &&
    winOk wShE2 [(0, 2240, 2584)] && slotsIn wShE2 wLeafL2CallE) = true := by
  decide +kernel
theorem wSvL3E : (survive [(0, 272, 672), (0, 2240, 2584)]
    (wLeafUpCallE 0 20 (.ptr 6 0)) wLeafMidE' &&
    winOk wShE2 [(0, 272, 672), (0, 2240, 2584)] &&
    slotsIn wShE2 (wLeafUpCallE 0 20 (.ptr 6 0))) = true := by decide +kernel
theorem wSvL4E : (survive [(0, 272, 672), (0, 2240, 2584)]
    (wLeafUpCallE 20 22 (.ptr 0 2008)) wLeafMidE' &&
    winOk wShE2 [(0, 272, 672), (0, 2240, 2584)] &&
    slotsIn wShE2 (wLeafUpCallE 20 22 (.ptr 0 2008))) = true := by decide +kernel
theorem wSvL5E : (survive [(0, 272, 672), (0, 2240, 2584)]
    (wLeafUpCallE 42 800 (.ptr 0 1208)) wLeafMidE' &&
    winOk wShE2 [(0, 272, 672), (0, 2240, 2584)] &&
    slotsIn wShE2 (wLeafUpCallE 42 800 (.ptr 0 1208))) = true := by decide +kernel
theorem wSvL6E : (survive [(0, 0, 672), (0, 2208, 2240)] wLeafFiCallE wLeafEpiE &&
    winOk wShE2 [(0, 0, 672), (0, 2208, 2240)] &&
    slotsIn wShE2 wLeafFiCallE) = true := by decide +kernel


def wStepC1MidE : Abs :=
  ⟨[(.rbx, .lit 22), (.rsi, .lit 42), (.rbp, .ptr 0 882), (.r13, .lit 22),
    (.r15, .lit 20), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
    (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 20⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
def wStepD2MidE : Abs :=
  ⟨[(.rbx, .lit 20), (.rsi, .lit 62), (.rbp, .ptr 0 1176), (.r13, .lit 20),
    (.r15, .lit 42), (.r12, .label "memcpy"), (.r14, .ptr 0 1408),
    (.rsp, .ptr 0 680)],
   ⟨0, 1544, 8, .lit 42⟩ :: ⟨0, 768, 8, .bin .add .W64 (.var 19) (.lit 1)⟩ ::
     wBaseSlotsE⟩
theorem wCkC1aE : check wShE2 wWinE wStepC1E ((wCode.drop 377).take (385 - 377))
    wStepC1MidE = some (.cond (.lit false) ".LWotsLeaf_26", 7) := by decide +kernel
theorem wCkC1b2E : check wShE2 wWinE wStepC1MidE
    ((wCode.drop 385).take (387 - 385)) wStepC1MidE =
    some (.cond (.lit false) ".LWotsLeaf_26", 2) := by decide +kernel
theorem wCkC1cE : check wShE2 wWinE wStepC1MidE ((wCode.drop 387).take (392 - 387))
    wStepC1CallE = some (.call "memcpy", 5) := by decide +kernel
theorem wCkD2aE : check wShE2 wWinE wStepD2E ((wCode.drop 460).take (468 - 460))
    wStepD2MidE = some (.cond (.lit false) ".LWotsLeaf_26", 7) := by decide +kernel
theorem wCkD2b2E : check wShE2 wWinE wStepD2MidE
    ((wCode.drop 468).take (470 - 468)) wStepD2MidE =
    some (.cond (.lit false) ".LWotsLeaf_26", 2) := by decide +kernel
theorem wCkD2cE : check wShE2 wWinE wStepD2MidE ((wCode.drop 470).take (475 - 470))
    wStepD2CallE = some (.call "memcpy", 5) := by decide +kernel

attribute [local irreducible]
  _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime.Run

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem wStepRunE {kw kc ks kk : Nat} {C : Int64 → Prop} {m₀ : MachineData} {ds : List Nat} :
    WStepRunPropE (kw := kw) (kc := kc) (ks := ks) (kk := kk) C m₀ ds := by
  intro hw hc hs hk hm₀ hds hlen hC t i x m ht hi hx hm h0
  obtain ⟨ec, es, ek⟩ := entries hc hs hk
  have hG := wGeoChainE_ok hm₀ hds hlen hi hx ht
  have hCw : ∀ pc, At wCode kw pc → C pc := fun pc h => hC pc ⟨_, .head _, h⟩
  have hCc : ∀ pc, At Common.Memcpy.code kc pc → C pc :=
    fun pc h => hC pc ⟨_, .tail _ (.head _), h⟩
  have hCs : ∀ pc, At Common.Memset.code ks pc → C pc :=
    fun pc h => hC pc ⟨_, .tail _ (.tail _ (.head _)), h⟩
  have hCk : ∀ pc, At Common.KeccakF.code kk pc → C pc :=
    fun pc h => hC pc ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h⟩
  obtain ⟨⟨hstk, hrc, hout⟩, hseed, hkey, hmsg, hsig, -, -, -, -, -, -, -,
    hrcb, -, hgot⟩ := hm₀
  have hB := low_toNat hstk
  have hnw := low_noWrap hstk
  unfold NoWrap at hnw
  have at' : ∀ j, j ≤ 3088 → (lowOf m₀ 3088 + BitVec.ofNat 64 j).toNat =
      (lowOf m₀ 3088).toNat + j := fun j hj => toNat_add_ofNat _ _ (by omega)
  have hW : ∀ p, Win (wGeoChainE m₀ ds i x t).regions wWinE p → WR m₀ p :=
    wWinE_R hnw hout.2.1
  have wStack : ∀ {lo hi : Nat}, hi ≤ 3088 → ∀ p,
      Win (wGeoChainE m₀ ds i x t).regions [(0, lo, hi)] p → WR m₀ p := by
    intro lo hi hhi p hp
    refine .inr ?_
    have h := winLow (n := 3088) (by omega)
      (by simp [Nat.ble_eq, hhi]) p hp
    exact h
  -- segment wrapper
  have seg : ∀ {a b c : Nat} {A A' : Abs} {e : Exit} {m : MachineData},
      (a.ble b && b.ble wCode.length) = true →
      check wShE2 wWinE A ((wCode.drop a).take (b - a)) A' = some (e, c) →
      Sat (wGeoChainE m₀ ds i x t) A m → Fr m₀ (WR m₀) m →
      Run (In C m₀ (WR m₀)) (fun st => (Sat (wGeoChainE m₀ ds i x t) A' st.data ∧
        Fr m₀ (WR m₀) st.data) ∧
        PcOk ((wGeoChainE m₀ ds i x t).env m (Host.addrOf (kw + b)).toBitVec) e
          (Host.addrOf (kw + b)) st) c ⟨m, Host.addrOf (kw + a)⟩ :=
    fun {a b c A A' e m} hj hck hm h0 =>
      segF (i := a) (j := b) _ hG hw hj hck hm h0
        (fun _ _ => rfl) hCw hW
  -- PcOk resolvers
  have pcT : ∀ {st : MachineState} {l : String} {j : Nat} {e : Env}
      {next : Int64}, PcOk e (.cond (.lit true) l) next st →
      Labels.label l = Host.addrOf (kw + j) → st.pc = Host.addrOf (kw + j) := by
    intro st l j e next h hl
    simp only [PcOk] at h
    rw [hl] at h
    exact h
  have pcF : ∀ {st : MachineState} {l : String} {e : Env} {next : Int64},
      PcOk e (.cond (.lit false) l) next st → st.pc = next := by
    intro st l e next h
    simp only [PcOk] at h
    exact h
  have pcJ : ∀ {st : MachineState} {l : String} {j : Nat} {e : Env}
      {next : Int64}, PcOk e (.jump l) next st →
      Labels.label l = Host.addrOf (kw + j) → st.pc = Host.addrOf (kw + j) := by
    intro st l j e next h hl
    simp only [PcOk] at h
    rw [hl] at h
    exact h
  refine Run.cast (a := 23 + (stCost ((lowOf m₀ 3088).toNat + 1208) 344 + (12 + (5 + (7 + (2 + (5 +
    (cpCost ((lowOf m₀ 3088).toNat + 1428) ((lowOf m₀ 3088).toNat + 882) 22 + (5 + (4 + (3 + (7 + (2 + (5 +
    (cpCost ((lowOf m₀ 3088).toNat + 1450) ((lowOf m₀ 3088).toNat + 1176) 20 + (5 + (4 + (5 +
    (cpCost ((lowOf m₀ 3088).toNat + 2008) ((lowOf m₀ 3088).toNat + 1208) 200 + (2 + (6 +
    (stCost ((lowOf m₀ 3088).toNat + 1040) 136 + (4 +
    (cpCost ((lowOf m₀ 3088).toNat + 1040) ((lowOf m₀ 3088).toNat + 1408) 62 + (38 + (6005 + (12 +
    (if t + 1 = 15 then 1 else 0)))))))))))))))))))))))))))) ?_ ?_
  · have c22 : cpCost ((lowOf m₀ 3088).toNat + 1428) ((lowOf m₀ 3088).toNat + 882) 22 = 123 := by
      rw [cpSmall (by decide) (by decide)]
    have c20 : cpCost ((lowOf m₀ 3088).toNat + 1450) ((lowOf m₀ 3088).toNat + 1176) 20 = 113 := by
      rw [cpSmall (by decide) (by decide)]
    have c62 : cpCost ((lowOf m₀ 3088).toNat + 1040) ((lowOf m₀ 3088).toNat + 1408) 62 = 323 := by
      rw [cpSmall (by decide) (by decide)]
    unfold stepCost
    rw [c22, c20, c62]
    generalize stCost ((lowOf m₀ 3088).toNat + 1208) 344 = a
    generalize cpCost ((lowOf m₀ 3088).toNat + 2008) ((lowOf m₀ 3088).toNat + 1208) 200 = b
    generalize stCost ((lowOf m₀ 3088).toNat + 1040) 136 = c
    generalize cpCost ((lowOf m₀ 3088).toNat + 1040) ((lowOf m₀ 3088).toNat + 1408) 62 = d
    by_cases ht15 : t + 1 = 15
    · rw [if_pos ht15]; exact (wStepCostId a b c).1
    · rw [if_neg ht15]; exact (wStepCostId a b c).2
  -- a1 + memset344
  refine (seg (by decide +kernel) wCkA1E hm h0).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callSt 672 (A' := wStepA2E') (B := lowOf m₀ 3088) (N := 3096)
    (wl := 1208) (hi := 1552) (n := 344) (r := 0) (lo := 1208)
    (d := (lowOf m₀ 3088).toNat + 1208) es hG h3 h1 h2 rfl (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1208) rfl)).trans
      (at' 1208 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 344) rfl)) rfl rfl (by omega)
    (by omega) (by omega) (by omega) (wStack (by omega)) hCs
    wSvA1E).seq _ (fun st' h => ?_) rfl
  have hfill : Fill st.data 344 st'.data := by
    have := h.2
    rw [show (reg st.data .rdx).toNat = 344 from
      congrArg BitVec.toNat (h1.regs .rdx (.lit 344) rfl)] at this
    exact this
  have hfd : reg st.data .rdi = lowOf m₀ 3088 + BitVec.ofNat 64 1208 :=
    h1.regs .rdi (.ptr 0 1208) rfl
  have hfs : reg st.data .rsi = 0 := h1.regs .rsi _ rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  have h1 : Sat (wGeoChainE m₀ ds i x t) wStepA2E st'.data := h1.add fun j hj => by
    have hj : j < 8 := hj
    have := hfill hfs (336 + j) (by omega)
    rw [hfd, addr_add, show 1208 + (336 + j) = 1544 + j from by omega] at this
    exact this.trans (congrArg some (byteOf_zero j).symm)
  obtain ⟨m, pc⟩ := st'
  cases h3
  -- a2 + b
  refine (seg (by decide +kernel) wCkA2E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcT h3 (hw.label (j := 365) rfl)
  subst h3
  refine (seg (by decide +kernel) wCkBE h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcJ h3 (hw.label (j := 377) rfl)
  subst h3
  -- c1 split + memcpy22
  refine (seg (by decide +kernel) wCkC1aE h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcF h3
  subst h3
  refine (seg (by decide +kernel) wCkC1b2E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcF h3
  subst h3
  refine (seg (by decide +kernel) wCkC1cE h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callCp' 672 (A' := wStepC1bE) (B := lowOf m₀ 3088) (N := 3096)
    (d := (lowOf m₀ 3088).toNat + 1428) (s := (lowOf m₀ 3088).toNat + 882)
    (n := 22) (r := 0) (lo := 1428) (wl := 1428) (hi := 1450) ec hG h3 h1 h2
    rfl (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1428) rfl)).trans
      (at' 1428 (by omega)))
    ((congrArg BitVec.toNat (h1.regs .rsi (.ptr 0 882) rfl)).trans
      (at' 882 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 22) rfl)) rfl rfl (by omega)
    (by omega) (by omega)
    (by have hrsi : reg st.data .rsi =
            lowOf m₀ 3088 + BitVec.ofNat 64 882 :=
          h1.regs .rsi (.ptr 0 882) rfl
        rw [hrsi]
        exact mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by omega) (by omega) (by omega) (wStack (by omega)) hCc
    wSvC1E).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- c1b + c2 + d1
  refine (seg (by decide +kernel) wCkC1bE h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcT h3 (hw.label (j := 372) rfl)
  subst h3
  refine (seg (by decide +kernel) wCkC2E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcT h3 (hw.label (j := 451) rfl)
  subst h3
  refine (seg (by decide +kernel) wCkD1E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcJ h3 (hw.label (j := 460) rfl)
  subst h3
  -- d2 split + memcpy20
  refine (seg (by decide +kernel) wCkD2aE h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcF h3
  subst h3
  refine (seg (by decide +kernel) wCkD2b2E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcF h3
  subst h3
  refine (seg (by decide +kernel) wCkD2cE h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callCp' 672 (A' := wStepD2bE) (B := lowOf m₀ 3088) (N := 3096)
    (d := (lowOf m₀ 3088).toNat + 1450) (s := (lowOf m₀ 3088).toNat + 1176)
    (n := 20) (r := 0) (lo := 1450) (wl := 1450) (hi := 1470) ec hG h3 h1 h2
    rfl (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1450) rfl)).trans
      (at' 1450 (by omega)))
    ((congrArg BitVec.toNat (h1.regs .rsi (.ptr 0 1176) rfl)).trans
      (at' 1176 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 20) rfl)) rfl rfl (by omega)
    (by omega) (by omega)
    (by have hrsi : reg st.data .rsi =
            lowOf m₀ 3088 + BitVec.ofNat 64 1176 :=
          h1.regs .rsi (.ptr 0 1176) rfl
        rw [hrsi]
        exact mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by omega) (by omega) (by omega) (wStack (by omega)) hCc
    wSvD2E).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- d2b + d3
  refine (seg (by decide +kernel) wCkD2bE h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcT h3 (hw.label (j := 455) rfl)
  subst h3
  refine (seg (by decide +kernel) wCkD3E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcT h3 (hw.label (j := 534) rfl)
  subst h3
  -- e1 + memcpy200
  refine (seg (by decide +kernel) wCkE1E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callCp' 672 (A' := wStepE2E) (B := lowOf m₀ 3088) (N := 3096)
    (d := (lowOf m₀ 3088).toNat + 2008) (s := (lowOf m₀ 3088).toNat + 1208)
    (n := 200) (r := 0) (lo := 2008) (wl := 2008) (hi := 2208) ec hG h3 h1 h2
    rfl (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 2008) rfl)).trans
      (at' 2008 (by omega)))
    ((congrArg BitVec.toNat (h1.regs .rsi (.ptr 0 1208) rfl)).trans
      (at' 1208 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 200) rfl)) rfl rfl (by omega)
    (by omega) (by omega)
    (by have hrsi : reg st.data .rsi =
            lowOf m₀ 3088 + BitVec.ofNat 64 1208 :=
          h1.regs .rsi (.ptr 0 1208) rfl
        rw [hrsi]
        exact mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by omega) (by omega) (by omega) (wStack (by omega)) hCc
    wSvE1E).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- e2a + e2b + memset136
  refine (seg (by decide +kernel) wCkE2aE h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcF h3
  subst h3
  refine (seg (by decide +kernel) wCkE2bE h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callSt 672 (A' := wStepE3E) (B := lowOf m₀ 3088) (N := 3096)
    (wl := 1040) (hi := 1176) (n := 136) (r := 0) (lo := 1040)
    (d := (lowOf m₀ 3088).toNat + 1040) es hG h3 h1 h2 rfl (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1040) rfl)).trans
      (at' 1040 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 136) rfl)) rfl rfl (by omega)
    (by omega) (by omega) (by omega) (wStack (by omega)) hCs
    wSvE2E).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- e3 + memcpy62
  refine (seg (by decide +kernel) wCkE3E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callCp' 672 (A' := wStepE4E) (B := lowOf m₀ 3088) (N := 3096)
    (d := (lowOf m₀ 3088).toNat + 1040) (s := (lowOf m₀ 3088).toNat + 1408)
    (n := 62) (r := 0) (lo := 1040) (wl := 1040) (hi := 1102) ec hG h3 h1 h2
    rfl (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1040) rfl)).trans
      (at' 1040 (by omega)))
    ((congrArg BitVec.toNat (h1.regs .rsi (.ptr 0 1408) rfl)).trans
      (at' 1408 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 62) rfl)) rfl rfl (by omega)
    (by omega) (by omega)
    (by have hrsi : reg st.data .rsi =
            lowOf m₀ 3088 + BitVec.ofNat 64 1408 :=
          h1.regs .rsi (.ptr 0 1408) rfl
        rw [hrsi]
        exact mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by omega) (by omega) (by omega) (wStack (by omega)) hCc
    wSvE3E).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- e4 + keccak_f
  refine (seg (by decide +kernel) wCkE4E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callKf' 672 (A' := wStepE5E) (B := lowOf m₀ 3088) (N := 3096)
    (B' := lowOf m₀ 3088) (N' := 3096) (r := 0) (lo := 2008) ek hG h3 h1 h2 rfl (by omega) (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl) rfl (h1.regs .rdi (.ptr 0 2008) rfl)
    (by omega) (by omega) hrc.1 hrc.2.1 hrc.2.2
    (by have ha := hrc.2.2
        unfold Apart at ha
        have hf : (rspOf m₀ - 3088#64).toNat = (lowOf m₀ 3088).toNat := rfl
        show (lowOf m₀ 3088).toNat + 2008 + 200 ≤ rcAt.toNat ∨
          rcAt.toNat + 192 ≤ (lowOf m₀ 3088).toNat + 2008
        rcases ha with ha | ha <;> omega)
    (by intro p hp
        obtain ⟨a, ha, b, n, hb, h1, h2⟩ := hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl
        · exact wStack (lo := 384) (hi := 672) (by omega) p ⟨(0, 384, 672), by simp, b, n, hb, h1, h2⟩
        · exact wStack (lo := 2008) (hi := 2208) (by omega) p ⟨(0, 2008, 2208), by simp, b, n, hb, h1, h2⟩)
    hCk wSvE4E).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- e5 cond + transfer (+ jmp602 last)
  refine (seg (by decide +kernel) wCkE5E h1 h2).seq (if t + 1 = 15 then 1 else 0) (fun st h => ?_) ?_
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, pc⟩ := st
    have hcond : ∀ m' : MachineData, ((SBool.not (.cmp .eq .W64
        (.bin .add .W64 (.var 19) (.lit 1)) (.lit 15))).eval
        ((wGeoChainE m₀ ds i x t).env m' (Host.addrOf (kw + 602)).toBitVec) = true) ↔
        t + 1 ≠ 15 := by
      intro m'
      show (!_) = true ↔ t + 1 ≠ 15
      rw [eqEval, addEval]
      simp only [wGeoChainE, wvE, wvD, Geo.env, Sym.eval, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      simp
      omega
    simp only [PcOk] at h3
    by_cases ht15 : t + 1 = 15
    · rw [if_neg (fun hc => ((hcond _).mp hc) ht15)] at h3
      subst h3
      refine (seg (by decide +kernel) wCkJmpE h1 h2).seq 0 (fun st h => ?_)
        (by rw [if_pos ht15])
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, pc⟩ := st
      have h3 := pcJ h3 (hw.label (j := 247) rfl)
      subst h3
      rw [if_pos ht15]
      unfold Run
      show (Sat (wGeoChainE m₀ ds i x (t + 1)) wStepDE m ∧ Fr m₀ (WR m₀) m) ∧
        Host.addrOf (kw + 247) = Host.addrOf (kw + 247)
      exact ⟨⟨wSatSuccE h1, h2⟩, rfl⟩
    · rw [if_pos ((hcond _).mpr ht15),
        hw.label (j := 279) rfl] at h3
      subst h3
      rw [if_neg ht15, if_neg ht15]
      unfold Run
      show (Sat (wGeoChainE m₀ ds i x (t + 1)) wStepDE m ∧ Fr m₀ (WR m₀) m) ∧
        Host.addrOf (kw + 279) = Host.addrOf (kw + 279)
      exact ⟨⟨wSatSuccE h1, h2⟩, rfl⟩
  · omega

-- Ronde 3: raised from lane D's 800000 while diagnosing the
-- unsolved-goal error in this proof (see ronde3 report).
attribute [local semireducible]
  _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime.Run

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem wLeafRunE {kw kc ks kk ku kf : Nat} {C : Int64 → Prop} {m₀ : MachineData} {ds : List Nat} :
    WLeafRunPropE (kw := kw) (kc := kc) (ks := ks) (kk := kk) (ku := ku) (kf := kf) C m₀ ds := by
  intro hw hc hs hk hu hf hm₀ hds hlen hC i x t m hi hx ht hm h0
  obtain ⟨ec, es, -⟩ := entries hc hs hk
  have eu := upExact hu hc hs hk
  have ef := (fiExact hf hc hs hk).entry (hf.label (j := 0) rfl).symm
  rw [show Host.addrOf ku = Labels.label Common.Update.entryLabel from
    (hu.label (j := 0) rfl).symm] at eu
  have hG := wGeoChainE_ok hm₀ hds hlen hi hx ht
  have hCw : ∀ pc, At wCode kw pc → C pc := fun pc h => hC pc ⟨_, .head _, h⟩
  have hCc : ∀ pc, At Common.Memcpy.code kc pc → C pc :=
    fun pc h => hC pc ⟨_, .tail _ (.head _), h⟩
  have hCs : ∀ pc, At Common.Memset.code ks pc → C pc :=
    fun pc h => hC pc ⟨_, .tail _ (.tail _ (.head _)), h⟩
  have hCu : ∀ pc, AtL [(Common.Update.code, ku), (Common.Memcpy.code, kc),
      (Common.KeccakF.code, kk)] pc → C pc := by
    intro pc h
    obtain ⟨f, hf, hat⟩ := h
    refine hC pc ⟨f, ?_, hat⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl <;> simp
  have hCf : ∀ pc, AtL [(Common.Finalize.code, kf), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc → C pc := by
    intro pc h
    obtain ⟨f, hf, hat⟩ := h
    refine hC pc ⟨f, ?_, hat⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨⟨hstk, hrc, hout⟩, hseed, hkey, hmsg, hsig, ha1, ha2, ha3, ha4, ha5,
    ha6, ha7, hrcb, hrcout, hgot⟩ := hm₀
  have hB := low_toNat hstk
  have hnw := low_noWrap hstk
  unfold NoWrap at hnw
  have at' : ∀ j, j ≤ 3088 → (lowOf m₀ 3088 + BitVec.ofNat 64 j).toNat =
      (lowOf m₀ 3088).toNat + j := fun j hj => toNat_add_ofNat _ _ (by omega)
  have hW : ∀ p, Win (wGeoChainE m₀ ds i x t).regions wWinE p → WR m₀ p :=
    wWinE_R hnw hout.2.1
  have wStack : ∀ {lo hi : Nat}, hi ≤ 3088 → ∀ p,
      Win (wGeoChainE m₀ ds i x t).regions [(0, lo, hi)] p → WR m₀ p := by
    intro lo hi hhi p hp
    exact .inr (winLow (n := 3088) (by omega) (by simp [Nat.ble_eq, hhi]) p hp)
  have seg : ∀ {a b c : Nat} {A A' : Abs} {e : Exit} {m : MachineData},
      (a.ble b && b.ble wCode.length) = true →
      check wShE2 wWinE A ((wCode.drop a).take (b - a)) A' = some (e, c) →
      Sat (wGeoChainE m₀ ds i x t) A m → Fr m₀ (WR m₀) m →
      Run (In C m₀ (WR m₀)) (fun st => (Sat (wGeoChainE m₀ ds i x t) A' st.data ∧
        Fr m₀ (WR m₀) st.data) ∧
        PcOk ((wGeoChainE m₀ ds i x t).env m (Host.addrOf (kw + b)).toBitVec) e
          (Host.addrOf (kw + b)) st) c ⟨m, Host.addrOf (kw + a)⟩ :=
    fun {a b c A A' e m} hj hck hm h0 =>
      segF (i := a) (j := b) _ hG hw hj hck hm h0
        (fun _ _ => rfl) hCw hW
  have pcJ : ∀ {st : MachineState} {l : String} {j : Nat} {e : Env}
      {next : Int64}, PcOk e (.jump l) next st →
      Labels.label l = Host.addrOf (kw + j) → st.pc = Host.addrOf (kw + j) := by
    intro st l j e next h hl
    simp only [PcOk] at h
    rw [hl] at h
    exact h
  have hRup : ∀ q, Win (wGeoChainE m₀ ds i x t).regions [(0, 272, 672), (0, 2240, 2584)] q →
      WR m₀ q := by
    intro q hq
    obtain ⟨a, ha, b, n, hb, h1, h2⟩ := hq
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact wStack (lo := 272) (hi := 672) (by omega) q
        ⟨(0, 272, 672), by simp, b, n, hb, h1, h2⟩
    · exact wStack (lo := 2240) (hi := 2584) (by omega) q
        ⟨(0, 2240, 2584), by simp, b, n, hb, h1, h2⟩
  have hRfi : ∀ q, Win (wGeoChainE m₀ ds i x t).regions [(0, 0, 672), (0, 2208, 2240)] q →
      WR m₀ q := by
    intro q hq
    obtain ⟨a, ha, b, n, hb, h1, h2⟩ := hq
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact wStack (lo := 0) (hi := 672) (by omega) q
        ⟨(0, 0, 672), by simp, b, n, hb, h1, h2⟩
    · exact wStack (lo := 2208) (hi := 2240) (by omega) q
        ⟨(0, 2208, 2240), by simp, b, n, hb, h1, h2⟩
  refine Run.cast (a := 5 + (cpCost ((lowOf m₀ 3088).toNat + 1208) ((lowOf m₀ 3088).toNat + 2240) 800 + (13 +
    (stCost ((lowOf m₀ 3088).toNat + 2240) 344 + (4 +
    (upCost ((lowOf m₀ 3088).toNat + 2240) 0 20 (reg m₀ .rsi).toNat + (4 +
    (upCost ((lowOf m₀ 3088).toNat + 2240) 20 22 ((lowOf m₀ 3088).toNat + 2008) + (4 +
    (upCost ((lowOf m₀ 3088).toNat + 2240) 42 800 ((lowOf m₀ 3088).toNat + 1208) + (3 +
    (fiCost ((lowOf m₀ 3088).toNat + 296) ((lowOf m₀ 3088).toNat + 2240) 26 + (27 + (8 + 0)))))))))))))) ?_ ?_
  · unfold leafCostD
    have u20 : upCost ((lowOf m₀ 3088).toNat + 2240) 0 20 (reg m₀ .rsi).toNat =
        158 := up20 _ _
    have u20' : upCost ((lowOf m₀ 3088).toNat + 2240) 0 20 0 = 158 := up20 _ _
    have u22 : upCost ((lowOf m₀ 3088).toNat + 2240) 20 22
        ((lowOf m₀ 3088).toNat + 2008) = 168 := up22 _ _
    rw [u20, u20', u22]
    generalize cpCost ((lowOf m₀ 3088).toNat + 1208) ((lowOf m₀ 3088).toNat + 2240) 800 = a
    generalize stCost ((lowOf m₀ 3088).toNat + 2240) 344 = b
    generalize upCost ((lowOf m₀ 3088).toNat + 2240) 42 800 ((lowOf m₀ 3088).toNat + 1208) = c
    generalize fiCost ((lowOf m₀ 3088).toNat + 296) ((lowOf m₀ 3088).toNat + 2240) 26 = d
    omega
  -- L1 + memcpy800 (src frame2240!)
  refine (seg (by decide +kernel) wCkL1E hm h0).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callCp' 672 (A' := wLeafMidE) (B := lowOf m₀ 3088) (N := 3096)
    (d := (lowOf m₀ 3088).toNat + 1208) (s := (lowOf m₀ 3088).toNat + 2240)
    (n := 800) (r := 0) (lo := 1208) (wl := 1208) (hi := 2008) ec hG h3 h1 h2
    rfl (by omega) (by omega) (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 1208) rfl)).trans
      (at' 1208 (by omega)))
    ((congrArg BitVec.toNat (h1.regs .rsi (.ptr 0 2240) rfl)).trans
      (at' 2240 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 800) rfl)) rfl rfl (by omega)
    (by omega) (by omega)
    (by have hrsi : reg st.data .rsi =
            lowOf m₀ 3088 + BitVec.ofNat 64 2240 :=
          h1.regs .rsi (.ptr 0 2240) rfl
        rw [hrsi]
        exact mappedSub (h1.mapped 0 _ _ rfl) (show 2240 + 800 ≤ 3096 by omega))
    (by omega) (by omega) (by omega) (wStack (by omega)) hCc
    wSvL1E).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- L2 + memset344
  refine (seg (by decide +kernel) wCkL2E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callSt 672 (A' := wLeafMidE') (B := lowOf m₀ 3088) (N := 3096)
    (wl := 2240) (hi := 2584) (n := 344) (r := 0) (lo := 2240)
    (d := (lowOf m₀ 3088).toNat + 2240) es hG h3 h1 h2 rfl (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl)
    ((congrArg BitVec.toNat (h1.regs .rdi (.ptr 0 2240) rfl)).trans
      (at' 2240 (by omega)))
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 344) rfl)) rfl rfl (by omega)
    (by omega) (by omega) (by omega) (wStack (by omega)) hCs
    wSvL2E).seq _ (fun st' h => ?_) rfl
  have hfill : Fill st.data 344 st'.data := by
    have := h.2
    rw [show (reg st.data .rdx).toNat = 344 from
      congrArg BitVec.toNat (h1.regs .rdx (.lit 344) rfl)] at this
    exact this
  have hfd : reg st.data .rdi = lowOf m₀ 3088 + BitVec.ofNat 64 2240 :=
    h1.regs .rdi (.ptr 0 2240) rfl
  have hfs : reg st.data .rsi = 0 := h1.regs .rsi _ rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  have h1 : Sat (wGeoChainE m₀ ds i x t) (wLeafPosE 0) st'.data := h1.add fun j hj => by
    have hj : j < 8 := hj
    have := hfill hfs (336 + j) (by omega)
    rw [hfd, addr_add, show 2240 + (336 + j) = 2576 + j from by omega] at this
    exact this.trans (congrArg some (byteOf_zero j).symm)
  obtain ⟨m, pc⟩ := st'
  cases h3
  -- pos/got helpers (tfPass pattern)
  have getPos : ∀ {p : Nat} {L : List (Reg64 × Sym)} {m : MachineData},
      p < 136 → Sat (wGeoChainE m₀ ds i x t) ⟨L, ⟨0, 2576, 8, .lit p⟩ :: wLeafSlotsE⟩ m →
      posOf m (lowOf m₀ 3088 + BitVec.ofNat 64 2240) = p :=
    fun {p L m} hp h => by
      refine (posOfSlot (v := BitVec.ofNat 64 p) fun j hj => ?_).trans
        (ofNat_toNat' (by omega))
      rw [addr_add, show 2240 + (336 + j) = 2576 + j from by omega]
      exact h.slots _ (.head _) j hj
  have putPos : ∀ {p : Nat} {L : List (Reg64 × Sym)} {m : MachineData},
      Sat (wGeoChainE m₀ ds i x t) ⟨L, wLeafSlotsE⟩ m →
      posOf m (lowOf m₀ 3088 + BitVec.ofNat 64 2240) = p →
      Sat (wGeoChainE m₀ ds i x t) ⟨L, ⟨0, 2576, 8, .lit p⟩ :: wLeafSlotsE⟩ m :=
    fun {p L m} h hp => h.add fun j hj => by
      have := posSlot (h := lowOf m₀ 3088 + BitVec.ofNat 64 2240)
        (mappedSub (h.mapped 0 _ _ rfl) (by omega)) j hj
      rw [addr_add, hp, show 2240 + (336 + j) = 2576 + j from by omega] at this
      exact this
  have gc : ∀ {L : List (Reg64 × Sym)} {S : List Write} {m : MachineData},
      Sat (wGeoChainE m₀ ds i x t) ⟨L, S⟩ m →
      (⟨3, 0, 8, .label "memcpy"⟩ : Write) ∈ S →
      BytesAt m.dmem (gotAddr "memcpy")
        (Int.toBytes 8 (Labels.label "memcpy").toBitVec.toInt) :=
    fun h hm => bytesAtWord (h.slots _ hm)
  have gs : ∀ {L : List (Reg64 × Sym)} {S : List Write} {m : MachineData},
      Sat (wGeoChainE m₀ ds i x t) ⟨L, S⟩ m →
      (⟨1, 0, 8, .label "memset"⟩ : Write) ∈ S →
      BytesAt m.dmem (gotAddr "memset")
        (Int.toBytes 8 (Labels.label "memset").toBitVec.toInt) :=
    fun h hm => bytesAtWord (h.slots _ hm)
  obtain ⟨gc1, gc2, gc3, -⟩ := hgot.1 "memcpy" (.head _)
  obtain ⟨gs1, gs2, gs3, -⟩ := hgot.1 "memset" (.tail _ (.head _))
  have hmemC : (⟨3, 0, 8, .label "memcpy"⟩ : Write) ∈
      (wLeafUpCallE 0 20 (.ptr 6 0)).slots := by
    simp [wLeafUpCallE, wLeafSlotsE, wSaved, wGotF, wLeafSlots, wDigitSlots, List.mem_append]
  have hmemC' : ∀ (p n : Nat) (src : Sym),
      (⟨3, 0, 8, .label "memcpy"⟩ : Write) ∈ (wLeafUpCallE p n src).slots := by
    intro p n src
    simp [wLeafUpCallE, wLeafSlotsE, wSaved, wGotF, wLeafSlots, wDigitSlots, List.mem_append]
  have hmemS : (⟨1, 0, 8, .label "memset"⟩ : Write) ∈ wLeafFiCallE.slots := by
    simp [wLeafFiCallE, wLeafSlotsE, wSaved, wGotF, wLeafSlots, wDigitSlots, List.mem_append]
  have hmemC2 : (⟨3, 0, 8, .label "memcpy"⟩ : Write) ∈ wLeafFiCallE.slots := by
    simp [wLeafFiCallE, wLeafSlotsE, wSaved, wGotF, wLeafSlots, wDigitSlots, List.mem_append]
  -- L3 update20 seed (rsi region 6 = reg m₀ .rsi)
  refine (seg (by decide +kernel) wCkL3E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callUp 672 (A' := wLeafMidE') (B := lowOf m₀ 3088) (N := 3096) (lo := 2240) (n := 20) (p := 0)
    (d := reg m₀ .rsi) eu hG h3 h1 h2 rfl (by omega) (by omega) (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 2240) rfl)
    (by have h := h1.regs .rsi (.ptr 6 0) rfl
        simpa [wGeoChainE, wGeoF, Geo.env, Geo.base, Env.base, Sym.eval] using h)
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 20) rfl))
    (getPos (by omega) h1) (by omega)
    (fun j hj => h2.kept _ (hseed.1 j hj)) hseed.2.1
    (by have ha := hseed.2.2
        unfold Apart at ha
        have hlow : (lowOf m₀ 3088).toNat + 3088 = (rspOf m₀).toNat := hB
        have hf : (rspOf m₀ - 3088#64).toNat = (lowOf m₀ 3088).toNat := rfl
        show (lowOf m₀ 3088).toNat + 2240 + 344 ≤ (reg m₀ .rsi).toNat ∨
          (reg m₀ .rsi).toNat + 20 ≤ (lowOf m₀ 3088).toNat + 2240
        omega)
    hrc.1 hrc.2.1 hrc.2.2 (gc h1 hmemC) gc2 gc3
    hRup hCu wSvL3E).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := putPos h1 h4
  rw [show (0 + 20) % 136 = 20 from by decide] at h1
  obtain ⟨m, pc⟩ := st
  cases h3
  -- L4 update22 staging
  refine (seg (by decide +kernel) wCkL4E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have t4 := at' 2008 (by omega)
  refine (Run.cast (by rw [t4]) (callUp 672 (A' := wLeafMidE') (B := lowOf m₀ 3088) (N := 3096) (lo := 2240)
    (n := 22) (p := 20) (d := lowOf m₀ 3088 + BitVec.ofNat 64 2008) eu hG h3
    h1 h2 rfl (by omega) (by omega) (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 2240) rfl)
    (h1.regs .rsi (.ptr 0 2008) rfl)
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 22) rfl))
    (getPos (by omega) h1) (by omega)
    (mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by unfold NoWrap; rw [t4]; omega) (by rw [t4]; omega)
    hrc.1 hrc.2.1 hrc.2.2 (gc h1 (hmemC' 20 22 (.ptr 0 2008))) gc2 gc3
    hRup hCu wSvL4E)).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := putPos h1 h4
  rw [show (20 + 22) % 136 = 42 from by decide] at h1
  obtain ⟨m, pc⟩ := st
  cases h3
  -- L5 update800
  refine (seg (by decide +kernel) wCkL5E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have t5 := at' 1208 (by omega)
  refine (Run.cast (by rw [t5]) (callUp 672 (A' := wLeafMidE') (B := lowOf m₀ 3088) (N := 3096) (lo := 2240)
    (n := 800) (p := 42) (d := lowOf m₀ 3088 + BitVec.ofNat 64 1208) eu hG h3
    h1 h2 rfl (by omega) (by omega) (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 2240) rfl)
    (h1.regs .rsi (.ptr 0 1208) rfl)
    (congrArg BitVec.toNat (h1.regs .rdx (.lit 800) rfl))
    (getPos (by omega) h1) (by omega)
    (mappedSub (h1.mapped 0 _ _ rfl) (by omega))
    (by unfold NoWrap; rw [t5]; omega) (by rw [t5]; omega)
    hrc.1 hrc.2.1 hrc.2.2 (gc h1 (hmemC' 42 800 (.ptr 0 1208))) gc2 gc3
    hRup hCu wSvL5E)).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := putPos h1 h4
  rw [show (42 + 800) % 136 = 26 from by decide] at h1
  obtain ⟨m, pc⟩ := st
  cases h3
  -- L6 finalize
  refine (seg (by decide +kernel) wCkL6E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (callFi (A' := wLeafEpiE) (B := lowOf m₀ 3088) (N := 3096) (lo := 2240) (o := 2208) (p := 26) ef hG h3
    h1 h2 rfl (by omega) (by omega) (by omega) (by omega)
    (h1.regs .rsp (.ptr 0 672) rfl) (h1.regs .rdi (.ptr 0 2208) rfl)
    (h1.regs .rsi (.ptr 0 2240) rfl) (getPos (by omega) h1) (by omega)
    hrc.1 hrc.2.1 hrc.2.2 (fun l hl => ?_) hgot.2
    hRfi hCf wSvL6E).seq _ (fun st h => ?_) rfl
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨gc h1 hmemC2, gc2, gc3⟩
    · cases List.mem_singleton.mp hl
      exact ⟨gs h1 hmemS, gs2, gs3⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  cases h3
  -- L7 + epilogue
  refine (seg (by decide +kernel) wCkL7E h1 h2).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, pc⟩ := st
  have h3 := pcJ h3 (hw.label (j := 606) rfl)
  subst h3
  refine (seg (by decide +kernel) wCkEpiE h1 h2).seq 0 (fun st h => ?_) ?_
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    show Done (WR m₀) m₀ st
    exact wDoneOf (by
        intro j hj1 hj2
        have hj : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [wGeoChainE, wvE, wvD, wv', wv, mv])
      (by simp only [wGeoChainE, wGeoF, Geo.base, List.getElem?_cons_zero, Option.map_some,
            Option.getD_some]
          rw [show BitVec.ofInt 64 3096 = BitVec.ofNat 64 (3088 + 8) from rfl,
            low_add m₀ 3088 8])
      (by simp [wGeoChainE, wvE, wvD, wv', wv, mv, Geo.env]) h1 h2 h3
  · omega



/-! ## Head/tail segment checks (per chain index, decide+kernel) -/

theorem wCkHeadE : ∀ i, i < 40 → check wShE2 wWinE (wHeadEE i)
    ((wCode.drop 261).take (275 - 261)) (wHeadOutE i) =
    some (.cond (wHeadCond (20 + i)) ".LWotsLeaf_22", 13)
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel
  | 34, _ => by decide +kernel
  | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel
  | 37, _ => by decide +kernel
  | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel
  | _ + 40, h => absurd h (by omega)

theorem wCkTailE : ∀ i, i < 40 → check wShE2 wWinE (wTailEE i)
    ((wCode.drop 247).take (261 - 247)) (wTailOutE i) =
    some (.cond (.lit (decide (i = 39))) ".LWotsLeaf_23", 13)
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel
  | 34, _ => by decide +kernel
  | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel
  | 37, _ => by decide +kernel
  | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel
  | _ + 40, h => absurd h (by omega)

attribute [local irreducible] wDigitSlots

/-! Final4 chain + encoding helpers (append inside namespace WotsLeaf,
after lane E geometry/Abs/checks/step/leaf). -/

/-- `segF` keeping the symbolic post-state `Match` and the segment's
own confinement, for extracting byte facts (input66, digits, spills). -/
theorem segMatch {G : Geo} {Sh : Shape} {A A' : Abs} {W : List (Nat × Nat × Nat)}
    {F : List Directive} {k i j c : Nat} {x : Exit} {C : Int64 → Prop}
    {R : BitVec 64 → Prop} {m₀ m : MachineData} {ret : BitVec 64}
    (hG : G.Ok Sh) (hp : Placed F k)
    (hj : (Nat.ble i j && Nat.ble j F.length) = true)
    (hc : check Sh W A ((F.drop i).take (j - i)) A' = some (x, c))
    (hm : Sat G A m) (h0 : Fr m₀ R m)
    (hret : ∀ l, x = .call l → ret = (Host.addrOf (k + j)).toBitVec)
    (hC : ∀ pc, At F k pc → C pc) (hW : ∀ p, Win G.regions W p → R p) :
    ∃ S', go W ((F.drop i).take (j - i)) (A.toS Sh) 0 = some (S', x, c) ∧
      Run (In C m₀ R) (fun st => ((Sat G A' st.data ∧ Fr m₀ R st.data) ∧
        PcOk (G.env m ret) x (Host.addrOf (k + j)) st) ∧
        Match (G.env m ret) S' st.data ∧
        SameOutside m.dmem st.data.dmem (Win G.regions W)) c
        ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hj
  have h1 := Nat.ble_eq.mp h1
  have h2 := Nat.ble_eq.mp h2
  have hlen : k + i + ((F.drop i).take (j - i)).length = k + j := by
    rw [List.length_take, List.length_drop]; omega
  unfold check at hc
  cases hst : A.stable with
  | false => rw [hst] at hc; cases hc
  | true =>
    rw [hst] at hc
    simp only [ite_true] at hc
    cases hg : go W ((F.drop i).take (j - i)) (A.toS Sh) 0 with
    | none => rw [hg] at hc; cases hc
    | some r =>
      obtain ⟨S, y, N⟩ := r
      rw [hg] at hc
      dsimp only at hc
      cases hl : leaves Sh.sizes S A' && S.mem.all (inW W) with
      | false => rw [hl] at hc; cases hc
      | true =>
        rw [hl] at hc
        cases hc
        obtain ⟨hl1, hl2⟩ := (Bool.and_eq_true _ _).mp hl
        have hwf := hG.wf hm ret
        obtain ⟨c', hc', hr⟩ := goSound (env := G.env m ret) hwf (I := In C m₀ R)
          ((F.drop i).take (j - i)) (k + i) (A.toS Sh) 0 c m (infixAt hp hj)
          hlen hg (fun l hl => hret l hl) (hm.match hG hst ret)
          (fun t q ht m' hs => by
            rw [List.getElem?_take] at ht
            by_cases hlt : t < j - i
            · rw [ite_pos hlt, List.getElem?_drop] at ht
              exact ⟨hC _ ⟨i + t, q, ht, by rw [Nat.add_assoc]⟩,
                fun p hp => (hs p fun h' => hp (hW p h')).trans (h0.same p hp)⟩
            · rw [ite_neg hlt] at ht; cases ht)
        rw [Nat.zero_add] at hc'
        refine ⟨S, rfl, ?_⟩
        rw [hc']
        exact Run.mono (fun _ h => h) (fun st ⟨hs, hp⟩ =>
          ⟨⟨⟨leavesSound hG hm hs hl1,
            h0.trans (goMem hwf hs hl2) (hs.kept_ro hwf) hW⟩, hp⟩, hs,
            goMem hwf hs hl2⟩) _ _ hr

/-- Transfer `Sat` between geometries with the same regions, given
register/slot value correspondences. -/
theorem satTransfer {G G' : Geo} {A A' : Abs} {m : MachineData}
    (h : Sat G A m) (hreg : G'.regions = G.regions)
    (hr : ∀ r v, A'.regs.lookup r = some v → ∃ u, A.regs.lookup r = some u ∧
      u.eval (G.env m 0) = v.eval (G'.env m 0))
    (hs : ∀ w ∈ A'.slots, ∃ u ∈ A.slots, u.r = w.r ∧ u.off = w.off ∧
      u.n = w.n ∧ u.v.eval (G.env m 0) = w.v.eval (G'.env m 0)) :
    Sat G' A' m where
  regs r v hv := by
    obtain ⟨u, hu, he⟩ := hr r v hv
    rw [h.regs r u hu, he]
  slots w hw j hj := by
    obtain ⟨u, hu, hr1, hr2, hr3, he⟩ := hs w hw
    have hbase : G'.base = G.base := by
      funext r
      unfold Geo.base
      rw [hreg]
    have hslot := h.slots u hu j (hr3.symm ▸ hj)
    rw [hbase, ← hr1, ← hr2, ← he]
    exact hslot
  mapped r b n hb := h.mapped r b n (by rw [← hreg]; exact hb)

/-! ## Chain transfers and per-chain run -/

def wHeadFallE (i : Nat) : Abs :=
  ⟨[(.r13, wDigitExpr (20 + i))] ++ wStepRegs 680,
   ⟨0, 848, 4, .lit (i * 16777216)⟩ ::
     ⟨0, 784, 8, .lit i⟩ :: ⟨0, 816, 8, .lit (5 * i)⟩ :: wBase4 ++ wDigitSlots⟩

theorem wCkHeadFallE : ∀ i, i < 40 → check wShE2 wWinE (wHeadOutE i)
    ((wCode.drop 275).take (279 - 275)) (wHeadFallE i) = some (.fall, 4)
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel
  | 34, _ => by decide +kernel
  | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel
  | 37, _ => by decide +kernel
  | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel
  | _ + 40, h => absurd h (by omega)

theorem wDigitExpr_eval {m₀ : MachineData} {ds : List Nat} {i x t : Nat}
    {m : MachineData} {ret : BitVec 64} (hi : i < 40)
    (hx : ds.getD i 0 ≤ 15) :
    (wDigitExpr (20 + i)).eval ((wGeoChainE m₀ ds i x t).env m ret) =
      BitVec.ofNat 64 (ds.getD i 0) := by
  have hb : 20 ≤ 20 + i ∧ 20 + i < 60 := by omega
  simp only [wDigitExpr, wGeoChainE, wvE, Geo.env, Sym.eval, hb, and_self,
    if_true, Nat.add_sub_cancel_left, UnOp.apply, Width.bits]
  apply BitVec.eq_of_toNat_eq
  have he : ds[i]?.getD 0 = ds.getD i 0 := rfl
  simp only [ext, low, Sym.bytesOf, Width.bits, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth]
  omega

theorem wHeadCond_eval {m₀ : MachineData} {ds : List Nat} {i x t : Nat}
    {m : MachineData} {ret : BitVec 64} (hi : i < 40)
    (hx : ds.getD i 0 ≤ 15) :
    (wHeadCond (20 + i)).eval ((wGeoChainE m₀ ds i x t).env m ret) =
      decide (ds.getD i 0 = 15) := by
  simp only [wHeadCond, wDigitExpr_eval hi hx, SBool.eval, Sym.eval,
    CmpOp.apply, Width.bits]
  generalize ds.getD i 0 = d at hx ⊢
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
      d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨
      d = 14 ∨ d = 15 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Chain transfers -/

theorem wEvalVar15 {m₀ : MachineData} {ds : List Nat} {i x t : Nat}
    {m : MachineData} {ret : BitVec 64} :
    (Sym.var 15).eval ((wGeoChainE m₀ ds i x t).env m ret) =
      BitVec.ofNat 64 i := by
  have hb : ¬ (20 ≤ 15 ∧ 15 < 60) := by omega
  simp only [wGeoChainE, wvE, Geo.env, Sym.eval, if_neg hb, wvD,
    if_neg (by omega : ¬ (15 = 19)), wv', if_neg (by omega : ¬ (15 = 14)),
    if_true]

theorem wEvalVar19 {m₀ : MachineData} {ds : List Nat} {i x t : Nat}
    {m : MachineData} {ret : BitVec 64} :
    (Sym.var 19).eval ((wGeoChainE m₀ ds i x t).env m ret) =
      BitVec.ofNat 64 t := by
  have hb : ¬ (20 ≤ 19 ∧ 19 < 60) := by omega
  simp only [wGeoChainE, wvE, Geo.env, Sym.eval, if_neg hb, wvD, if_true]

theorem wBaseEvalE2 {m₀ : MachineData} {ds : List Nat} {i x t i' x' t' : Nat}
    {m : MachineData} {v : Sym}
    (hv : v ∈ [Sym.ptr 5 0, .ptr 4 0, .ptr 6 0, .ptr 2 0, .var 5, .var 7,
      .var 8, .var 9, .var 10, .var 6, .var 11, .label "memset",
      .label "memcpy"] ∨ ∃ j < 40, v = .var (20 + j)) :
    v.eval ((wGeoChainE m₀ ds i x t).env m 0) =
      v.eval ((wGeoChainE m₀ ds i' x' t').env m 0) := by
  rcases hv with hv | ⟨j, hj, rfl⟩
  · simp only [List.mem_cons, List.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | hv
    all_goals simp [Sym.eval, wGeoChainE, wvE, wvD, wv', Geo.env, Env.base]
    cases hv
  · have hb : 20 ≤ 20 + j ∧ 20 + j < 60 := by omega
    simp [Sym.eval, wGeoChainE, wvE, Geo.env, hb]

/-- Same-geometry transfer when target regs/slots are subsets. -/
theorem satSubset {G : Geo} {A A' : Abs} {m : MachineData}
    (h : Sat G A m)
    (hr : ∀ r v, A'.regs.lookup r = some v → A.regs.lookup r = some v)
    (hs : ∀ w ∈ A'.slots, w ∈ A.slots) : Sat G A' m :=
  satTransfer h rfl (fun r v hv => ⟨v, hr r v hv, rfl⟩)
    (fun w hw => ⟨w, hs w hw, rfl, rfl, rfl, rfl⟩)

theorem wHeadOutToTail {m₀ : MachineData} {ds : List Nat} {i x : Nat}
    {m : MachineData}
    (h : Sat (wGeoChainE m₀ ds i x 0) (wHeadOutE i) m) :
    Sat (wGeoChainE m₀ ds i x 0) (wTailEE i) m := by
  refine satSubset h (fun r v hv => ?_) (fun w hw => hw)
  have hmem := mem_of_lookupReg hv
  simp only [wTailEE, wStepRegs, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rfl


theorem wEvalBase4Digit {m₀ : MachineData} {ds : List Nat}
    {i x t i' x' t' : Nat} {m : MachineData} {w : Write}
    (hw : w ∈ wBase4 ++ wDigitSlots) :
    w.v.eval ((wGeoChainE m₀ ds i x t).env m 0) =
      w.v.eval ((wGeoChainE m₀ ds i' x' t').env m 0) := by
  rcases List.mem_append.mp hw with hw | hw
  · apply wBaseEvalE2
    left
    simp only [wBase4, wSaved, wGotF, List.mem_cons, List.mem_append,
      List.mem_singleton, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw
    · rcases hw with rfl | hw
      · simp
      rcases hw with rfl | hw
      · simp
      rcases hw with rfl | hw
      · simp
      rcases hw with rfl | hw
      · simp
      rcases hw with rfl | hw
      · simp
      rcases hw with rfl | hw
      · simp
      rcases hw with rfl | hw
      · simp
      rcases hw with rfl | hw
      · simp
      rcases hw with rfl | hw
      · simp
      rcases hw with rfl | hw
      · simp
      rcases hw with rfl | rfl
      · simp
    · rcases hw with rfl | rfl
      · simp
      · simp
  · apply wBaseEvalE2
    right
    simp only [wDigitSlots, List.mem_map, List.mem_range] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    exact ⟨k, hk, rfl⟩

theorem wTailOutToLeaf {m₀ : MachineData} {ds : List Nat} {x : Nat}
    {m : MachineData}
    (h : Sat (wGeoChainE m₀ ds 39 x 0) (wTailOutE 39) m) :
    Sat (wGeoChainE m₀ ds 39 x 0) wLeafDE m := by
  refine satSubset h (fun r v hv => ?_) (fun w hw => ?_)
  · have hmem := mem_of_lookupReg hv
    simp only [wLeafDE, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · have hw' : w ∈ wLeafSlotsE := hw
    rcases List.mem_append.mp hw' with hw' | hw'
    · show w ∈ (wTailOutE 39).slots
      simp only [wTailOutE]
      exact List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
    · show w ∈ (wTailOutE 39).slots
      simp only [wTailOutE]
      exact List.mem_append_right _ hw'

theorem wHeadFallToStep {m₀ : MachineData} {ds : List Nat} {i : Nat}
    {m : MachineData} (hi : i < 40) (hx : ds.getD i 0 ≤ 15)
    (h : Sat (wGeoChainE m₀ ds i (ds.getD i 0) 0) (wHeadFallE i) m) :
    Sat (wGeoChainE m₀ ds i (ds.getD i 0) (ds.getD i 0)) wStepDE m := by
  refine satTransfer h rfl (fun r v hv => ?_) (fun w hw => ?_)
  · have hmem := mem_of_lookupReg hv
    simp only [wStepDE, wStepRegs, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact ⟨wDigitExpr (20 + i), rfl, by
        rw [wDigitExpr_eval hi hx, wEvalVar19]⟩
    · exact ⟨.label "memset", rfl, rfl⟩
    · exact ⟨.label "memcpy", rfl, rfl⟩
    · exact ⟨.ptr 0 1408, rfl, rfl⟩
    · exact ⟨.ptr 0 680, rfl, rfl⟩
  · have hw0 : w ∈ wBaseSlotsE := hw
    rcases List.mem_append.mp hw0 with hw0 | hw0
    · -- w ∈ wBaseSlots = 784 :: 816 :: wBase4
      have hw1 : w ∈ (⟨0, 784, 8, .var 15⟩ : Write) ::
          ⟨0, 816, 8, .bin .mul .W64 (.lit 5) (.var 15)⟩ :: wBase4 := hw0
      simp only [List.mem_cons] at hw1
      rcases hw1 with rfl | rfl | hw1
      · exact ⟨⟨0, 784, 8, .lit i⟩, by
          show (⟨0, 784, 8, .lit i⟩ : Write) ∈ (wHeadFallE i).slots
          simp only [wHeadFallE]
          exact List.mem_append_left _ (List.mem_cons_of_mem _
            (List.Mem.head _)),
          rfl, rfl, rfl, by
          have h15 := wEvalVar15 (m₀ := m₀) (ds := ds) (i := i)
            (x := ds.getD i 0) (t := 0) (m := m) (ret := 0)
          simp only [Sym.eval] at h15 ⊢
          exact h15⟩
      · exact ⟨⟨0, 816, 8, .lit (5 * i)⟩, by
          show (⟨0, 816, 8, .lit (5 * i)⟩ : Write) ∈ (wHeadFallE i).slots
          simp only [wHeadFallE]
          exact List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.Mem.head _))),
          rfl, rfl, rfl, by
          have h15 := wEvalVar15 (m₀ := m₀) (ds := ds) (i := i)
            (x := ds.getD i 0) (t := ds.getD i 0) (m := m) (ret := 0)
          simp only [Sym.eval, BinOp.mul] at h15 ⊢
          rw [h15]
          show BitVec.ofNat 64 (5 * i) = 5#64 * BitVec.ofNat 64 i
          exact BitVec.ofNat_mul 5 i⟩
      · exact ⟨w, by
          show w ∈ (wHeadFallE i).slots
          simp only [wHeadFallE]
          exact List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw1))),
          rfl, rfl, rfl,
          wEvalBase4Digit (List.mem_append_left _ hw1)⟩
    · exact ⟨w, by
        show w ∈ (wHeadFallE i).slots
        simp only [wHeadFallE]
        exact List.mem_append_right _ hw0,
        rfl, rfl, rfl,
        wEvalBase4Digit (List.mem_append_right _ hw0)⟩

theorem wStepExitToTail {m₀ : MachineData} {ds : List Nat} {i x : Nat}
    {m : MachineData}
    (h : Sat (wGeoChainE m₀ ds i x 15) wStepDE m) :
    Sat (wGeoChainE m₀ ds i x 0) (wTailEE i) m := by
  refine satTransfer h rfl (fun r v hv => ?_) (fun w hw => ?_)
  · have hmem := mem_of_lookupReg hv
    simp only [wTailEE, wStepRegs, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨_, rfl, rfl⟩
  · have hw0 : w ∈ (wTailEE i).slots := hw
    simp only [wTailEE, List.mem_append, List.mem_cons] at hw0
    rcases hw0 with (rfl | rfl | hw0) | hw0
    · exact ⟨⟨0, 784, 8, .var 15⟩, by
        show (⟨0, 784, 8, .var 15⟩ : Write) ∈ wStepDE.slots
        simp only [wStepDE]
        exact List.mem_append_left _ (List.Mem.head _),
        rfl, rfl, rfl, by
        have h15 := wEvalVar15 (m₀ := m₀) (ds := ds) (i := i) (x := x)
          (t := 15) (m := m) (ret := 0)
        simp only [Sym.eval] at h15 ⊢
        exact h15⟩
    · exact ⟨⟨0, 816, 8, .bin .mul .W64 (.lit 5) (.var 15)⟩, by
        show (⟨0, 816, 8, .bin .mul .W64 (.lit 5) (.var 15)⟩ : Write) ∈
          wStepDE.slots
        simp only [wStepDE]
        exact List.mem_append_left _ (List.mem_cons_of_mem _
          (List.Mem.head _)),
        rfl, rfl, rfl, by
        have h15 := wEvalVar15 (m₀ := m₀) (ds := ds) (i := i) (x := x)
          (t := 15) (m := m) (ret := 0)
        simp only [Sym.eval, BinOp.mul] at h15 ⊢
        rw [h15]
        show 5#64 * BitVec.ofNat 64 i = BitVec.ofNat 64 (5 * i)
        exact (BitVec.ofNat_mul 5 i).symm⟩
    · exact ⟨w, by
        show w ∈ wStepDE.slots
        simp only [wStepDE]
        exact List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw0)),
        rfl, rfl, rfl,
        wEvalBase4Digit (List.mem_append_left _ hw0)⟩
    · exact ⟨w, by
        show w ∈ wStepDE.slots
        simp only [wStepDE]
        exact List.mem_append_right _ hw0,
        rfl, rfl, rfl,
        wEvalBase4Digit (List.mem_append_right _ hw0)⟩

theorem wGeoChainE_regions (m₀ : MachineData) (ds : List Nat) (i x t : Nat) :
    (wGeoChainE m₀ ds i x t).regions = (wGeoF m₀).regions := rfl

attribute [local irreducible] wGeoChainE

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem wTailOutToHead {m₀ : MachineData} {ds : List Nat} {i x : Nat}
    {m : MachineData}
    (h : Sat (wGeoChainE m₀ ds i x 0) (wTailOutE i) m) :
    Sat (wGeoChainE m₀ ds (i + 1) (ds.getD (i + 1) 0) 0) (wHeadEE (i + 1)) m := by
  refine satTransfer h (by rw [wGeoChainE_regions, wGeoChainE_regions]) (fun r v hv => ?_) (fun w hw => ?_)
  · have hmem := mem_of_lookupReg hv
    simp only [wHeadEE, wStepRegs, List.mem_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, by
        simp only [Sym.eval, Geo.env, Env.base, wGeoChainE_regions]⟩
  · have hw0 : w ∈ (wHeadEE (i + 1)).slots := hw
    simp only [wHeadEE] at hw0
    rcases List.mem_append.mp hw0 with hw0 | hw0
    · exact ⟨w, by
        show w ∈ (wTailOutE i).slots
        simp only [wTailOutE]
        exact List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hw0)),
        rfl, rfl, rfl, wEvalBase4Digit (List.mem_append_left _ hw0)⟩
    · exact ⟨w, by
        show w ∈ (wTailOutE i).slots
        simp only [wTailOutE]
        exact List.mem_append_right _ hw0,
        rfl, rfl, rfl, wEvalBase4Digit (List.mem_append_right _ hw0)⟩

theorem wStepIterE {kw kc ks kk : Nat} {C : Int64 → Prop} {m₀ : MachineData}
    {ds : List Nat} (hw : Placed wCode kw) (hc : Placed Common.Memcpy.code kc)
    (hs : Placed Common.Memset.code ks) (hk : Placed Common.KeccakF.code kk)
    (hm₀ : WPre m₀) (hds : ∀ x ∈ ds, x ≤ 15) (hlen : ds.length = 40)
    (hC : ∀ pc, AtL [(wCode, kw), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc → C pc)
    {i x : Nat} (hi : i < 40) (hx : x < 16) :
    ∀ (r t : Nat) (m : MachineData), t + r = 15 → 0 < r →
      Sat (wGeoChainE m₀ ds i x t) wStepDE m → Fr m₀ (WR m₀) m →
      Run (In C m₀ (WR m₀))
        (fun st => (Sat (wGeoChainE m₀ ds i x 15) wStepDE st.data ∧
            Fr m₀ (WR m₀) st.data) ∧ st.pc = Host.addrOf (kw + 247))
        (r * stepCost (lowOf m₀ 3088).toNat + 1)
        ⟨m, Host.addrOf (kw + 279)⟩
  | 0, t, m, htr, hr, hm, h0 => absurd hr (by omega)
  | r + 1, t, m, htr, hr, hm, h0 => by
      have ht : t < 15 := by omega
      have hstep := wStepRunE hw hc hs hk hm₀ hds hlen hC t i x m ht hi hx hm h0
      by_cases ht15 : t + 1 = 15
      · have hr0 : r = 0 := by omega
        subst hr0
        refine Run.cast (show stepCost (lowOf m₀ 3088).toNat + 1 + 0 =
            (0 + 1) * stepCost (lowOf m₀ 3088).toNat + 1 by omega) ?_
        refine hstep.seq 0 (fun st h => ?_) (by rw [if_pos ht15])
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        rw [if_pos ht15] at h3
        obtain ⟨m', pc'⟩ := st
        simp only at h3
        subst h3
        rw [ht15] at h1
        exact ⟨⟨h1, h2⟩, rfl⟩
      · have hr' : 0 < r := by omega
        refine Run.cast (show stepCost (lowOf m₀ 3088).toNat + 0 +
            (r * stepCost (lowOf m₀ 3088).toNat + 1) =
            (r + 1) * stepCost (lowOf m₀ 3088).toNat + 1 by
          rw [Nat.add_mul, Nat.one_mul]; omega) ?_
        refine hstep.seq (r * stepCost (lowOf m₀ 3088).toNat + 1)
          (fun st h => ?_) (by rw [if_neg ht15])
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        rw [if_neg ht15] at h3
        obtain ⟨m', pc'⟩ := st
        simp only at h3
        subst h3
        exact wStepIterE hw hc hs hk hm₀ hds hlen hC hi hx r (t + 1) m'
          (by omega) hr' h1 h2

set_option maxRecDepth 8192 in
theorem wTailRunE {kw : Nat} {C : Int64 → Prop} {m₀ : MachineData}
    {ds : List Nat} (hw : Placed wCode kw) (hm₀ : WPre m₀)
    (hds : ∀ x ∈ ds, x ≤ 15) (hlen : ds.length = 40)
    (hC : ∀ pc, At wCode kw pc → C pc)
    {i x : Nat} (hi : i < 40) (hx : x < 16)
    (m : MachineData) (hm : Sat (wGeoChainE m₀ ds i x 0) (wTailEE i) m)
    (h0 : Fr m₀ (WR m₀) m) :
    Run (In C m₀ (WR m₀))
      (fun st => (Sat (wGeoChainE m₀ ds i x 0) (wTailOutE i) st.data ∧
          Fr m₀ (WR m₀) st.data) ∧
        st.pc = Host.addrOf (kw + (if i = 39 then 618 else 261))) 13
      ⟨m, Host.addrOf (kw + 247)⟩ := by
  have hG := wGeoChainE_ok (i := i) (x := x) (t := 0) hm₀ hds hlen hi hx (by omega)
  obtain ⟨⟨hstk, -, hout⟩, -⟩ := hm₀
  have hW : ∀ p, Win (wGeoChainE m₀ ds i x 0).regions wWinE p → WR m₀ p :=
    wWinE_R (low_noWrap hstk) hout.2.1
  refine (segF 0 hG hw (by decide +kernel) (wCkTailE i hi) hm h0 nofun hC hW).seq
    0 (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [PcOk] at h3
  by_cases hi39 : i = 39
  · rw [if_pos hi39]
    have hcond : SBool.eval ((wGeoChainE m₀ ds i x 0).env m 0)
        (SBool.lit (decide (i = 39))) = true := by
      simp [SBool.eval, hi39]
    have hlab : Labels.label ".LWotsLeaf_23" = Host.addrOf (kw + 618) :=
      hw.label (j := 618) rfl
    rw [if_pos hcond, hlab] at h3
    obtain ⟨m', pc'⟩ := st
    simp only at h3
    subst h3
    exact ⟨⟨h1, h2⟩, rfl⟩
  · rw [if_neg hi39]
    have hcond : ¬ SBool.eval ((wGeoChainE m₀ ds i x 0).env m 0)
        (SBool.lit (decide (i = 39))) = true := by
      simp [SBool.eval, hi39]
    rw [if_neg hcond] at h3
    obtain ⟨m', pc'⟩ := st
    simp only at h3
    subst h3
    exact ⟨⟨h1, h2⟩, rfl⟩

set_option maxRecDepth 8192 in
theorem wChainRunE {kw kc ks kk : Nat} {C : Int64 → Prop} {m₀ : MachineData}
    {ds : List Nat} (hw : Placed wCode kw) (hc : Placed Common.Memcpy.code kc)
    (hs : Placed Common.Memset.code ks) (hk : Placed Common.KeccakF.code kk)
    (hm₀ : WPre m₀) (hds : ∀ x ∈ ds, x ≤ 15) (hlen : ds.length = 40)
    (hC : ∀ pc, AtL [(wCode, kw), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc → C pc)
    {i : Nat} (hi : i < 40) (hx : ds.getD i 0 ≤ 15)
    (m : MachineData)
    (hm : Sat (wGeoChainE m₀ ds i (ds.getD i 0) 0) (wHeadEE i) m)
    (h0 : Fr m₀ (WR m₀) m) :
    Run (In C m₀ (WR m₀))
      (fun st => (Sat (wGeoChainE m₀ ds i (ds.getD i 0) 0) (wTailOutE i)
            st.data ∧ Fr m₀ (WR m₀) st.data) ∧
        st.pc = Host.addrOf (kw + (if i = 39 then 618 else 261)))
      (26 + ((if ds.getD i 0 = 15 then 0 else 5) +
        (15 - ds.getD i 0) * stepCost (lowOf m₀ 3088).toNat))
      ⟨m, Host.addrOf (kw + 261)⟩ := by
  have hCw : ∀ pc, At wCode kw pc → C pc :=
    fun pc h => hC pc ⟨_, .head _, h⟩
  have hG := wGeoChainE_ok (i := i) (x := ds.getD i 0) (t := 0) hm₀ hds hlen hi (by omega) (by omega)
  have hm₀' := hm₀
  obtain ⟨⟨hstk, -, hout⟩, -⟩ := hm₀'
  have hW : ∀ p, Win (wGeoChainE m₀ ds i (ds.getD i 0) 0).regions wWinE p →
      WR m₀ p := wWinE_R (low_noWrap hstk) hout.2.1
  refine Run.cast (by omega : 13 + (13 + ((if ds.getD i 0 = 15 then 0 else 5) +
      (15 - ds.getD i 0) * stepCost (lowOf m₀ 3088).toNat)) =
      26 + ((if ds.getD i 0 = 15 then 0 else 5) +
        (15 - ds.getD i 0) * stepCost (lowOf m₀ 3088).toNat)) ?_
  refine (segF 0 hG hw (by decide +kernel) (wCkHeadE i hi) hm h0 nofun hCw
    hW).seq _ (fun st h => ?_) rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [PcOk] at h3
  rw [wHeadCond_eval hi hx] at h3
  by_cases hx15 : ds.getD i 0 = 15
  · have hcond : decide (ds.getD i 0 = 15) = true := decide_eq_true hx15
    have hlab : Labels.label ".LWotsLeaf_22" = Host.addrOf (kw + 247) :=
      hw.label (j := 247) rfl
    rw [if_pos hcond, hlab] at h3
    obtain ⟨m', pc'⟩ := st
    simp only at h3
    subst h3
    refine Run.cast (show 13 = 13 + ((if ds.getD i 0 = 15 then 0 else 5) +
        (15 - ds.getD i 0) * stepCost (lowOf m₀ 3088).toNat) by
      rw [if_pos hx15, hx15]; omega) ?_
    exact wTailRunE hw hm₀ hds hlen hCw hi (by omega) m'
      (wHeadOutToTail h1) h2
  · have hcond : ¬ decide (ds.getD i 0 = 15) = true := by simp only [decide_eq_true_eq]; exact hx15
    rw [if_neg hcond] at h3
    obtain ⟨m', pc'⟩ := st
    simp only at h3
    subst h3
    -- headfall 275..279
    refine Run.cast (by rw [if_neg hx15]; omega :
        4 + ((15 - ds.getD i 0) * stepCost (lowOf m₀ 3088).toNat + 1 + 13) =
        13 + ((if ds.getD i 0 = 15 then 0 else 5) +
          (15 - ds.getD i 0) * stepCost (lowOf m₀ 3088).toNat)) ?_
    refine (segF 0 hG hw (by decide +kernel) (wCkHeadFallE i hi) h1 h2 nofun
      hCw hW).seq _ (fun st h => ?_) rfl
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [PcOk] at h3
    obtain ⟨m'', pc''⟩ := st
    simp only at h3
    subst h3
    refine Run.cast (by omega :
        (15 - ds.getD i 0) * stepCost (lowOf m₀ 3088).toNat + 1 + 13 =
        (15 - ds.getD i 0) * stepCost (lowOf m₀ 3088).toNat + 1 + 13) ?_
    refine (wStepIterE hw hc hs hk hm₀ hds hlen hC hi (by omega)
      (15 - ds.getD i 0) (ds.getD i 0) m'' (by omega) (by omega)
      (wHeadFallToStep hi hx h1) h2).seq 13 (fun st h => ?_) rfl
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m''', pc'''⟩ := st
    simp only at h3
    subst h3
    exact wTailRunE hw hm₀ hds hlen hCw hi (by omega) m'''
      (wStepExitToTail h1) h2



theorem wChain40E {kw kc ks kk : Nat} {C : Int64 → Prop} {m₀ : MachineData}
    {ds : List Nat} (hw : Placed wCode kw) (hc : Placed Common.Memcpy.code kc)
    (hs : Placed Common.Memset.code ks) (hk : Placed Common.KeccakF.code kk)
    (hm₀ : WPre m₀) (hds : ∀ x ∈ ds, x ≤ 15) (hlen : ds.length = 40)
    (hC : ∀ pc, AtL [(wCode, kw), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc → C pc) :
    ∀ (r i : Nat) (m : MachineData), i < 40 → i + r = 40 →
      Sat (wGeoChainE m₀ ds i (ds.getD i 0) 0) (wHeadEE i) m →
      Fr m₀ (WR m₀) m →
      Run (In C m₀ (WR m₀))
        (fun st => (∃ x ≤ 15, Sat (wGeoChainE m₀ ds 39 x 0) wLeafDE st.data) ∧
          Fr m₀ (WR m₀) st.data ∧ st.pc = Host.addrOf (kw + 618))
        (wCostSum (fun j => 26 + ((if ds.getD j 0 = 15 then 0 else 5) +
          (15 - ds.getD j 0) * stepCost (lowOf m₀ 3088).toNat)) i r)
        ⟨m, Host.addrOf (kw + 261)⟩
  | 0, i, m, hi, hir, hm, h0 => absurd hir (by omega)
  | r + 1, i, m, hi, hir, hm, h0 => by
      have hgetD : ds.getD i 0 ≤ 15 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        exact hds _ (List.getElem_mem _)
      have hchain := wChainRunE hw hc hs hk hm₀ hds hlen hC hi hgetD m hm h0
      by_cases hi39 : i = 39
      · subst hi39
        have hr0 : r = 0 := by omega
        subst hr0
        refine Run.cast (show 26 + ((if ds.getD 39 0 = 15 then 0 else 5) +
            (15 - ds.getD 39 0) * stepCost (lowOf m₀ 3088).toNat) =
            wCostSum (fun j => 26 + ((if ds.getD j 0 = 15 then 0 else 5) +
              (15 - ds.getD j 0) * stepCost (lowOf m₀ 3088).toNat)) 39 1 from
          rfl) ?_
        refine hchain.seq 0 (fun st h => ?_) (by omega)
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        rw [if_pos rfl] at h3
        obtain ⟨m', pc'⟩ := st
        simp only at h3
        subst h3
        exact ⟨⟨ds.getD 39 0, hgetD, wTailOutToLeaf h1⟩, h2, rfl⟩
      · refine Run.cast (show (26 + ((if ds.getD i 0 = 15 then 0 else 5) +
            (15 - ds.getD i 0) * stepCost (lowOf m₀ 3088).toNat)) +
            wCostSum (fun j => 26 + ((if ds.getD j 0 = 15 then 0 else 5) +
              (15 - ds.getD j 0) * stepCost (lowOf m₀ 3088).toNat)) (i + 1) r =
            wCostSum (fun j => 26 + ((if ds.getD j 0 = 15 then 0 else 5) +
              (15 - ds.getD j 0) * stepCost (lowOf m₀ 3088).toNat)) i (r + 1) from
          rfl) ?_
        refine hchain.seq _ (fun st h => ?_) rfl
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        rw [if_neg hi39] at h3
        obtain ⟨m', pc'⟩ := st
        simp only at h3
        subst h3
        exact wChain40E hw hc hs hk hm₀ hds hlen hC r (i + 1) m'
          (by omega) (by omega) (wTailOutToHead h1) h2

attribute [local irreducible] Run wCostSum

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 8192 in
theorem wSomeChainE {kw kc ks kk ku kf : Nat} {C : Int64 → Prop}
    {m₀ : MachineData} {ds : List Nat}
    (hw : Placed wCode kw) (hc : Placed Common.Memcpy.code kc)
    (hs : Placed Common.Memset.code ks) (hk : Placed Common.KeccakF.code kk)
    (hu : Placed Common.Update.code ku) (hf : Placed Common.Finalize.code kf)
    (hm₀ : WPre m₀) (hds : ∀ x ∈ ds, x ≤ 15) (hlen : ds.length = 40)
    (hC : ∀ pc, AtL [(wCode, kw), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk),
      (Common.Update.code, ku), (Common.Finalize.code, kf)] pc → C pc)
    (m : MachineData)
    (hm : Sat (wGeoChainE m₀ ds 0 (ds.getD 0 0) 0) (wHeadEE 0) m)
    (h0 : Fr m₀ (WR m₀) m) :
    Run (In C m₀ (WR m₀)) (Done (WR m₀) m₀)
      ((ds.map fun x => 26 + ((if x = 15 then 0 else 5) +
          (15 - x) * stepCost (lowOf m₀ 3088).toNat)).sum +
        leafCost (lowOf m₀ 3088).toNat)
      ⟨m, Host.addrOf (kw + 261)⟩ := by
  have hC4 : ∀ pc, AtL [(wCode, kw), (Common.Memcpy.code, kc),
      (Common.Memset.code, ks), (Common.KeccakF.code, kk)] pc → C pc := by
    intro pc h
    obtain ⟨F, hF, hpc⟩ := h
    refine hC pc ⟨F, ?_, hpc⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hF ⊢
    rcases hF with rfl | rfl | rfl | rfl
    all_goals simp
  have hrun : Run (In C m₀ (WR m₀))
      (fun st => (∃ x ≤ 15, Sat (wGeoChainE m₀ ds 39 x 0) wLeafDE st.data) ∧
        Fr m₀ (WR m₀) st.data ∧ st.pc = Host.addrOf (kw + 618))
      (wCostSum (fun j => 26 + ((if ds.getD j 0 = 15 then 0 else 5) +
        (15 - ds.getD j 0) * stepCost (lowOf m₀ 3088).toNat)) 0 40)
      ⟨m, Host.addrOf (kw + 261)⟩ :=
    wChain40E hw hc hs hk hm₀ hds hlen hC4 40 0 m (by omega) (by omega) hm h0
  refine Run.cast (show wCostSum (fun j => 26 +
        ((if ds.getD j 0 = 15 then 0 else 5) +
          (15 - ds.getD j 0) * stepCost (lowOf m₀ 3088).toNat)) 0 40 +
        leafCost (lowOf m₀ 3088).toNat =
      (ds.map fun x => 26 + ((if x = 15 then 0 else 5) +
          (15 - x) * stepCost (lowOf m₀ 3088).toNat)).sum +
        leafCost (lowOf m₀ 3088).toNat by
      rw [wCostSum_map (f := fun x => 26 + ((if x = 15 then 0 else 5) +
          (15 - x) * stepCost (lowOf m₀ 3088).toNat)) 40 ds hlen]) ?_
  refine hrun.seq (leafCost (lowOf m₀ 3088).toNat) (fun st h => ?_) rfl
  obtain ⟨⟨x, hx15, hsat⟩, h2, h3⟩ := h
  obtain ⟨m', pc'⟩ := st
  simp only at h3
  subst h3
  refine Run.cast (leafCostD_eq m₀) ?_
  exact wLeafRunE hw hc hs hk hu hf hm₀ hds hlen hC 39 x 0 m'
    (by omega) (by omega) (by omega) hsat h2

namespace WotsLeaf
open NativeRustcX64 NativeRustcX64.Sym
open _root_.B_8f9fa0936dd9f461656a8224268c5984ee539897e1920ac5a55326c4913235bf.X64ExactTime
variable [Host]

def wBaseE : List Write :=
  ⟨0, 760, 8, .ptr 3 0⟩ :: ⟨0, 864, 8, .var 0⟩ :: ⟨0, 872, 8, .ptr 2 0⟩ ::
    ⟨0, 1032, 8, .var 12⟩ :: wSaved ++ wGotE
def wHashOut : Abs :=
  ⟨[(.r15, .ptr 0 1208), (.rsp, .ptr 0 680)], wBaseE⟩
def wE2b (j : Nat) : Abs :=
  ⟨[(.rax, .lit (2 * j + 1)), (.r15, .ptr 0 (1208 + j)), (.rsp, .ptr 0 680)],
   wBaseE⟩
def wE3b : Abs := ⟨[(.rsp, .ptr 0 680)], wBaseE⟩

theorem wHashSurvive : (survive [(0, 16, 672), (0, 1208, 1240)] wE0 wHashOut &&
    winOk wShE [(0, 16, 672), (0, 1208, 1240)] && slotsIn wShE wE0) = true := by
  decide +kernel
theorem wPreE2check : check wShE [(0, 680, 3088)] wHashOut
    ((wCode.drop 44).take (46 - 44)) (wE2b 0) = some (.fall, 2) := by
  decide +kernel
theorem wE2bcheck : ∀ t, t < 20 →
    check wShE [(0, 680, 3088)] (wE2b t) ((wCode.drop 46).take (57 - 46))
      (wE2b (t + 1)) = some (.cond (.lit (decide (t < 19))) ".LWotsLeaf_1", 10)
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | _ + 20, h => absurd h (by omega)
theorem wE3bcheck : check wShE [(0, 680, 3088)] (wE2b 20)
    ((wCode.drop 57).take (165 - 57)) wE3b =
    some (.cond wSumC ".LWotsLeaf_24", 108) := by decide +kernel


#print axioms wChainRunE
#print axioms wSomeChainE
end WotsLeaf
