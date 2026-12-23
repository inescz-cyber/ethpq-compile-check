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
    !(n.startsWith "Aux." || n.startsWith "Contribution." || n.startsWith "_private.")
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

def wEh (sz : UInt8) : Array UInt8 := #[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,2,0,183,0,1,0,0,0,192,0,0,0,0,0,0,0,
  64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,2,0,64,0,0,0,0,0,
  1,0,0,0,5,0,0,0,192,0,0,0,0,0,0,0,192,0,0,0,0,0,0,0,192,0,0,0,0,0,0,
  0,sz,0,0,0,0,0,0,0,sz,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,81,229,116,100,6,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]

def wEhdr : Ehdr := {
  eType := ET_EXEC, eMachine := EM_AARCH64, eEntry := 0xC0, ePhoff := 64,
  eShoff := 0, ePhentsize := 56, ePhnum := 2, eShentsize := 64, eShnum := 0,
  eShstrndx := 0 }

def wSlice : ByteArray := ⟨#[0,0,0,20, 2,0,0,20]⟩
def wBytes : ByteArray := ByteArray.mk (wEh 8 ++ wSlice.data)
def wElf : File := {
  bytes := wBytes, ehdr := wEhdr,
  phdrs := [
    { pType := PT_LOAD, pFlags := 5, pOffset := 0xC0, pVaddr := 0xC0,
      pFilesz := 8, pMemsz := 8 },
    { pType := PT_GNU_STACK, pFlags := 6, pOffset := 0, pVaddr := 0,
      pFilesz := 0, pMemsz := 0 } ],
  shdrs := [], symtab := [], dynsym := [], relas := [] }

def wProg : Program := [.label "entry", .instr ⟨.W64, .B (.label "entry")⟩]
def wSpec : ArmElfSpec := { codeFns := [("f", wProg)], rodataSecs := [], hiddenSyms := [] }
def wLay : ArmElfLayout := { codeAddrs := [0xC0], rodataAddrs := [] }

def exEq {α : Type} [DecidableEq α] (e : Except String α) (a : α) : Bool :=
  match e with | .ok v => decide (v = a) | .error _ => false

theorem ex_ok {α : Type} [DecidableEq α] {e : Except String α} {a : α}
    (h : exEq e a = true) : e = .ok a := by
  unfold exEq at h
  cases e with
  | error _ => cases h
  | ok v => exact congrArg Except.ok (of_decide_eq_true h)

theorem parse_ok : parse wBytes = .ok wElf := by
  unfold parse wBytes wElf wEhdr
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]
  rw [ex_ok (e := parseEhdr wBytes) (a := wEhdr) (by decide +kernel)]
  dsimp only
  have ha : ¬((wEhdr.eType != ET_EXEC && wEhdr.eType != ET_DYN) = true) := by decide
  have hb : ¬((decide (wEhdr.ePhnum > 0) &&
      decide (wEhdr.ePhentsize < 56)) = true) := by decide
  have hc : ¬(wEhdr.ePhoff + wEhdr.ePhnum * wEhdr.ePhentsize > wBytes.size) := by
    decide +kernel
  rw [ite_eq_right_of_eq_false _ _ (eq_false ha),
    ite_eq_right_of_eq_false _ _ (eq_false hb),
    ite_eq_right_of_eq_false _ _ (eq_false hc)]
  rw [ex_ok (e := parsePhdrsAux wBytes wEhdr.ePhoff wEhdr.ePhentsize wEhdr.ePhnum 0 []) (a := wElf.phdrs) (by decide +kernel)]
  dsimp only
  have hd : (wEhdr.eShnum == 0) = true := rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
  have hs : collectSymtab wBytes [] = .ok [] := rfl
  rw [hs]; dsimp only
  rw [ex_ok (e := parseDynamic wBytes wEhdr wElf.phdrs []) (a := ([], [])) (by decide +kernel)]
  dsimp only; rfl

set_option maxHeartbeats 8000000 in
theorem verify_ok : verifyArmElf wSpec wBytes wLay = .ok () := ex_ok (by decide +kernel)
set_option maxHeartbeats 8000000 in
theorem copies_eq : armFuncCopies wElf wProg [] = [0xC0, 0xC4] := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem find_none : findArmFuncInLoads wElf wProg [] = none := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem check_false : (checkLinkedElfArm wSpec wBytes).isOk = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem dup_eq : armDuplicateCopies [("f", wProg)] wElf = [("f", [0xC0, 0xC4])] := by decide +kernel

end Aux

namespace Contribution

open NativeRustc.Binary.Elf64
open NativeRustc.Binary.Arm
open NativeRustcArm
open NativeRustcArm.BinaryBridge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxHeartbeats 8000000 in
theorem result :
    ∃ (b : ByteArray) (e : File) (s : ArmElfSpec)
        (p : Program) (l : ArmElfLayout),
      parse b = .ok e
      ∧ p = [.label "entry", .instr ⟨.W64, .B (.label "entry")⟩]
      ∧ s.codeFns = [("f", p)]
      ∧ s.rodataSecs = []
      ∧ l.codeAddrs = [0xC0]
      ∧ l.rodataAddrs = []
      ∧ verifyArmElf s b l = .ok ()
      ∧ armFuncCopies e p [] = [0xC0, 0xC4]
      ∧ findArmFuncInLoads e p [] = none
      ∧ (checkLinkedElfArm s b).isOk = false
      ∧ armDuplicateCopies [("f", p)] e = [("f", [0xC0, 0xC4])] := by
  exact ⟨Aux.wBytes, Aux.wElf, Aux.wSpec, Aux.wProg, Aux.wLay,
    Aux.parse_ok, rfl, rfl, rfl, rfl, rfl, Aux.verify_ok, Aux.copies_eq,
    Aux.find_none, Aux.check_false, Aux.dup_eq⟩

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
