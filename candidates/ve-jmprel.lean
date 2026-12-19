import Bridge.Elf.X64.BinaryBridge

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Aux

open NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge

def witnessBytes : ByteArray :=
  ⟨#[127, 69, 76, 70, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 62, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 56, 0, 6, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 82, 229, 116, 100, 4, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 81, 229, 116, 100, 6]⟩ ++
    ⟨Array.replicate 43 0⟩ ++
    ⟨#[16]⟩ ++
    ⟨Array.replicate 119 0⟩ ++
    ⟨#[47, 108, 105, 98, 54, 52, 47, 108, 100, 45, 108, 105, 110, 117, 120, 45, 120, 56, 54, 45, 54, 52, 46, 115, 111, 46, 50]⟩ ++
    ⟨Array.replicate 229 0⟩ ++
    ⟨#[195, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 144, 144, 195]⟩ ++
    ⟨Array.replicate 3565 0⟩ ++
    ⟨#[6, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 7]⟩ ++
    ⟨Array.replicate 663 0⟩ ++
    ⟨#[1, 0, 0, 0, 1]⟩ ++
    ⟨Array.replicate 508 0⟩ ++
    ⟨#[24, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 3]⟩ ++
    ⟨Array.replicate 494 0⟩ ++
    ⟨#[16, 3]⟩ ++
    ⟨Array.replicate 254 0⟩

def witnessSpec : X64ElfSpec where
  codeFns := []
  rodataSecs := [("foo", [0xc3])]
  gotSyms := ["foo"]
  hiddenSyms := ["hidden"]

def witnessLay : X64ElfLayout :=
  ⟨[], [], [0x300], [("foo", 0x1800)]⟩

def witnessFile : File where
  bytes := witnessBytes
  ehdr := ⟨3, 0x3E, 0, 64, 0, 56, 6, 0, 0, 0⟩
  phdrs :=
    [⟨1, 5, 0, 0, 0x400, 0x400⟩,
     ⟨1, 6, 0x1000, 0x1000, 0x900, 0x1000⟩,
     ⟨2, 6, 0x1100, 0x1100, 0x80, 0x80⟩,
     ⟨3, 4, 0x200, 0x200, 28, 28⟩,
     ⟨0x6474E552, 4, 0x1000, 0x1000, 0x900, 0x1000⟩,
     ⟨0x6474E551, 6, 0, 0, 0, 0⟩]
  shdrs := []
  symtab := []
  dynsym := [⟨"", [], 0, 0, 0, 0, 0⟩]
  relas := [⟨0x1800, 0, 8, 0x300⟩]

end Aux

namespace Contribution

set_option maxRecDepth 100000 in
theorem result :
    ∃ (spec : NativeRustcX64.BinaryBridge.X64ElfSpec)
      (bytes : ByteArray)
      (lay : NativeRustcX64.BinaryBridge.X64ElfLayout)
      (f : NativeRustc.Binary.Elf64.File),
      NativeRustcX64.BinaryBridge.verifyX64Elf spec bytes lay = .ok ()
      ∧ (NativeRustc.Binary.Elf64.parse bytes).toOption = some f
      ∧ f.ehdr.eType = 3
      ∧ f.ehdr.eMachine = 0x3E
      ∧ f.relas = [⟨0x1800, 0, 8, 0x300⟩]
      ∧ f.dynsym = [⟨"", [], 0, 0, 0, 0, 0⟩]
      ∧ spec.codeFns = []
      ∧ spec.rodataSecs = [("foo", [0xc3])]
      ∧ spec.gotSyms = ["foo"]
      ∧ spec.hiddenSyms = ["hidden"]
      ∧ lay.rodataAddrs = [0x300]
      ∧ lay.gotAddrs = [("foo", 0x1800)]
      ∧ f.dynEntries = some [(6, 0x1200), (5, 0x1300), (10, 0x10), (4, 0x1400),
          (23, 0x1600), (2, 24), (20, 7)]
      ∧ f.bindsNow = false
      ∧ f.resolveGotSlot 0x1800 = .ok 0x300
      ∧ NativeRustc.Binary.Elf64.readU64LE bytes 0x1800 = some 0x310
      ∧ ∃ p ∈ f.phdrs, p.pType = 1 ∧ (p.pFlags &&& 1) != 0
          ∧ p.pVaddr ≤ 0x310 ∧ 0x310 < p.pVaddr + p.pFilesz := by
  refine ⟨Aux.witnessSpec, Aux.witnessBytes, Aux.witnessLay, Aux.witnessFile,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | rfl | decide

end Contribution

#print axioms Contribution.result
