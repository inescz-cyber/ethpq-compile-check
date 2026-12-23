import Bridge.Elf.Arm.BinaryBridge
import Mathlib.Tactic

namespace Aux
partial def sortedDiffStr : List String → List String → List String
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x == y then sortedDiffStr xs ys
    else if x < y then x :: sortedDiffStr xs (y :: ys)
    else sortedDiffStr (x :: xs) ys
end Aux
open Lean Elab Command in
elab "#snapshot_env" : command => do
  let env ← getEnv
  let arr := (env.constants.toList.map fun p => p.1.toString).toArray.qsort (fun a b => a < b)
  liftIO (IO.FS.writeFile "/tmp/env-before.txt" ("
".intercalate arr.toList))
open Lean Elab Command in
elab "#env_diff_audit" : command => do
  let env ← getEnv
  let beforeStr ← liftIO (IO.FS.readFile "/tmp/env-before.txt")
  let before := beforeStr.splitOn "
"
  let now := (env.constants.toList.map fun p => p.1.toString).toArray.qsort (fun a b => a < b)
  let newDecls := Aux.sortedDiffStr now.toList before
  let bad := newDecls.filter fun n =>
    !(n.startsWith "Aux." || n.startsWith "Contribution.")
  if bad.isEmpty then logInfo m!"ENV_DIFF_OK new={newDecls}"
  else logError m!"ENV_DIFF_BAD {bad}"
#snapshot_env

set_option maxHeartbeats 2000000

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Aux

open NativeRustc.Binary.Elf64
open NativeRustc.Binary.Arm
open NativeRustcArm
open NativeRustcArm.BinaryBridge

def eh (sz : UInt8) : Array UInt8 := #[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,2,0,183,0,1,0,0,0,0,16,0,0,0,0,0,0,
  64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,2,0,64,0,0,0,0,0,
  1,0,0,0,5,0,0,0,192,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,
  sz,0,0,0,0,0,0,0,sz,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,81,229,116,100,6,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]

def ehdr0 : Ehdr := {
  eType := ET_EXEC, eMachine := EM_AARCH64, eEntry := 0x1000, ePhoff := 64,
  eShoff := 0, ePhentsize := 56, ePhnum := 2, eShentsize := 64, eShnum := 0,
  eShstrndx := 0 }

def slice : ByteArray := ⟨#[0,0,0,20, 2,0,0,20]⟩
def bytes : ByteArray := ByteArray.mk (eh 8 ++ slice.data)
def elf : File := {
  bytes := bytes, ehdr := ehdr0,
  phdrs := [
    { pType := PT_LOAD, pFlags := 5, pOffset := 0xC0, pVaddr := 0x1000,
      pFilesz := 8, pMemsz := 8 },
    { pType := PT_GNU_STACK, pFlags := 6, pOffset := 0, pVaddr := 0,
      pFilesz := 0, pMemsz := 0 } ],
  shdrs := [], symtab := [], dynsym := [], relas := [] }

def prog : Program := [.label "entry", .instr ⟨.W64, .B (.label "entry")⟩]
def spec : ArmElfSpec := { codeFns := [("f", prog)], rodataSecs := [], hiddenSyms := [] }
def lay : ArmElfLayout := { codeAddrs := [0x1000], rodataAddrs := [] }

def exEq {α : Type} [DecidableEq α] (e : Except String α) (a : α) : Bool :=
  match e with | .ok v => decide (v = a) | .error _ => false

theorem ex_ok {α : Type} [DecidableEq α] {e : Except String α} {a : α}
    (h : exEq e a = true) : e = .ok a := by
  unfold exEq at h
  cases e with
  | error _ => cases h
  | ok v => exact congrArg Except.ok (of_decide_eq_true h)

theorem parse_ok : parse bytes = .ok elf := by
  unfold parse bytes elf ehdr0
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]
  rw [ex_ok (e := parseEhdr bytes) (a := ehdr0) (by decide +kernel)]
  dsimp only
  have ha : ¬((ehdr0.eType != ET_EXEC && ehdr0.eType != ET_DYN) = true) := by decide
  have hb : ¬((decide (ehdr0.ePhnum > 0) &&
      decide (ehdr0.ePhentsize < 56)) = true) := by decide
  have hc : ¬(ehdr0.ePhoff + ehdr0.ePhnum * ehdr0.ePhentsize > bytes.size) := by
    decide +kernel
  rw [ite_eq_right_of_eq_false _ _ (eq_false ha),
    ite_eq_right_of_eq_false _ _ (eq_false hb),
    ite_eq_right_of_eq_false _ _ (eq_false hc)]
  rw [ex_ok (e := parsePhdrsAux bytes ehdr0.ePhoff ehdr0.ePhentsize ehdr0.ePhnum 0 []) (a := elf.phdrs) (by decide +kernel)]
  dsimp only
  have hd : (ehdr0.eShnum == 0) = true := rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
  have hs : collectSymtab bytes [] = .ok [] := rfl
  rw [hs]; dsimp only
  rw [ex_ok (e := parseDynamic bytes ehdr0 elf.phdrs []) (a := ([], [])) (by decide +kernel)]
  dsimp only; rfl

end Aux

namespace Contribution

open NativeRustc.Binary.Elf64
open NativeRustc.Binary.Arm
open NativeRustcArm
open NativeRustcArm.BinaryBridge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem result :
    ∃ (bytes : ByteArray) (elf : File) (spec : ArmElfSpec)
        (prog : Program) (lay : ArmElfLayout),
      parse bytes = .ok elf
      ∧ prog = [.label "entry", .instr ⟨.W64, .B (.label "entry")⟩]
      ∧ spec.codeFns = [("f", prog)]
      ∧ spec.rodataSecs = []
      ∧ lay.codeAddrs = [0x1000]
      ∧ lay.rodataAddrs = []
      ∧ verifyArmElf spec bytes lay = .ok ()
      ∧ armFuncCopies elf prog [] = [0x1000, 0x1004]
      ∧ findArmFuncInLoads elf prog [] = none
      ∧ (checkLinkedElfArm spec bytes).isOk = false
      ∧ armDuplicateCopies [("f", prog)] elf = [("f", [0x1000, 0x1004])] := by
  refine ⟨Aux.bytes, Aux.elf, Aux.spec, Aux.prog, Aux.lay,
    Aux.parse_ok, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact Aux.ex_ok (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Contribution

#eval Aux.lay.structuralOk Aux.spec
#eval NativeRustcArm.BinaryBridge.verifyArmElf Aux.spec Aux.bytes Aux.lay
#eval NativeRustc.Binary.Arm.matchArmProgram Aux.slice 0x1000 Aux.prog (fun l => ((Aux.lay.labelTable Aux.spec).find? (fun x => x.1 == l)).map (·.2)) Aux.spec.allowExt false
#eval NativeRustcArm.BinaryBridge.armFuncCopies Aux.elf Aux.prog []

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
