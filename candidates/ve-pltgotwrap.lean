import Bridge.Elf.Binary.Elf64
import Mathlib.Tactic

namespace Aux
partial def sortedDiff : List (String × Lean.Name) → List (String × Lean.Name) → List Lean.Name
  | [], _ => []
  | xs, [] => xs.map Prod.snd
  | x :: xs, y :: ys =>
    if x.1 == y.1 then sortedDiff xs ys
    else if x.1 < y.1 then x.2 :: sortedDiff xs (y :: ys)
    else sortedDiff (x :: xs) ys
initialize envSnapshot : IO.Ref (Array (String × Lean.Name)) ← IO.mkRef #[]
end Aux
open Lean Elab Command in
elab "#snapshot_env" : command => do
  let env ← getEnv
  let arr := (env.constants.toList.map fun p => (p.1.toString, p.1)).toArray.qsort (fun a b => a.1 < b.1)
  Aux.envSnapshot.set arr
open Lean Elab Command in
elab "#env_diff_audit" : command => do
  let env ← getEnv
  let before ← Aux.envSnapshot.get
  let now := (env.constants.toList.map fun p => (p.1.toString, p.1)).toArray.qsort (fun a b => a.1 < b.1)
  let newDecls := Aux.sortedDiff now.toList before.toList
  let bad := newDecls.filter fun n =>
    !(n.toString.startsWith "Aux." || n.toString.startsWith "Contribution.")
  if bad.isEmpty then logInfo m!"ENV_DIFF_OK new={newDecls}"
  else logError m!"ENV_DIFF_BAD {bad}"
#snapshot_env

set_option maxHeartbeats 2000000

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Aux

open NativeRustc.Binary.Elf64

def witnessBytes : ByteArray :=
  ⟨#[127, 69, 76, 70, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 62, 0, 1, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 56, 0, 6, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80, 2, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 176, 1, 0, 0, 0, 0, 0, 0, 176, 1, 0, 0, 0, 0, 0, 0, 176, 1, 0, 0, 0, 0, 0, 0, 112, 0, 0, 0, 0, 0, 0, 0, 112, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 144, 1, 0, 0, 0, 0, 0, 0, 144, 1, 0, 0, 0, 0, 0, 0, 144, 1, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 82, 229, 116, 100, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80, 2, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 81, 229, 116, 100, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 47, 108, 105, 98, 54, 52, 47, 108, 100, 45, 108, 105, 110, 117, 120, 45, 120, 56, 54, 45, 54, 52, 46, 115, 111, 46, 50, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 248, 255, 255, 255, 255, 255, 255, 255, 23, 0, 0, 0, 0, 0, 0, 0, 56, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 32, 2, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 32, 19, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ++ ⟨Array.replicate 176 0⟩ ++ ⟨#[144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 195]⟩

def witnessFile : File where
  bytes := witnessBytes
  ehdr := ⟨3, 0x3E, 0x1300, 64, 0, 56, 6, 0, 0, 0⟩
  phdrs :=
    [⟨1, 6, 0, 0, 0x250, 0x1000⟩,
     ⟨1, 5, 0x300, 0x1300, 0x21, 0x21⟩,
     ⟨2, 6, 0x1b0, 0x1b0, 0x70, 0x70⟩,
     ⟨3, 4, 0x190, 0x190, 28, 28⟩,
     ⟨0x6474E552, 4, 0, 0, 0x250, 0x1000⟩,
     ⟨0x6474E551, 6, 0, 0, 0, 0⟩]
  shdrs := []
  symtab := []
  dynsym := []
  relas := [⟨0, 0, 8, 0x1320⟩, ⟨0x80, 0, 7, 0⟩]

end Aux

namespace Contribution

set_option maxRecDepth 100000 in
theorem result :
    ∃ (bytes : ByteArray) (f : NativeRustc.Binary.Elf64.File),
      NativeRustc.Binary.Elf64.parse bytes = .ok f
      ∧ f.ehdr.eType = 3
      ∧ f.ehdr.eMachine = 0x3E
      ∧ f.ehdr.eEntry = 0x1300
      ∧ f.dynEntries = some [(3, 0xFFFFFFFFFFFFFFF8), (23, 0x238),
          (2, 24), (20, 7), (7, 0x220), (8, 24)]
      ∧ f.bindsNow = false
      ∧ f.lazyBindWords = [18446744073709551616, 18446744073709551624]
      ∧ f.relas = [⟨0, 0, 8, 0x1320⟩, ⟨0x80, 0, 7, 0⟩]
      ∧ f.loadSegmentsDisjoint = true
      ∧ f.hasNonExecStack = true
      ∧ f.inRelro 0 8 = true
      ∧ f.entryExecutable = true
      ∧ f.resolveGotSlot 0 = .ok 0x1320
      ∧ ∃ p ∈ f.phdrs, p.pType = 3 := by
  refine ⟨Aux.witnessBytes, Aux.witnessFile,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · decide

end Contribution

#env_diff_audit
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
