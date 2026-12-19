import Bridge.Elf.X64.BinaryBridge

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Aux

open NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge

def witnessBytes : ByteArray :=
  ⟨#[127, 69, 76, 70, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 62, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 56, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 2, 0, 0, 0, 0, 0, 0, 64, 2, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 64, 1, 0, 0, 0, 0, 0, 0, 64, 1, 0, 0, 0, 0, 0, 0, 64, 1, 0, 0, 0, 0, 0, 0, 112, 0, 0, 0, 0, 0, 0, 0, 112, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 32, 1, 0, 0, 0, 0, 0, 0, 32, 1, 0, 0, 0, 0, 0, 0, 32, 1, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 81, 229, 116, 100, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 47, 108, 105, 98, 54, 52, 47, 108, 100, 45, 108, 105, 110, 117, 120, 45, 120, 56, 54, 45, 54, 52, 46, 115, 111, 46, 50, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 176, 1, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 240, 1, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 192, 1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 26, 0, 1, 0, 32, 2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 101, 118, 105, 108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 2, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 49, 192, 195, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

def witnessSpec : X64ElfSpec where
  codeFns := []
  rodataSecs := []
  gotSyms := []
  hiddenSyms := ["hidden"]

def witnessLay : X64ElfLayout :=
  ⟨[], [], [], []⟩

def witnessFile : File where
  bytes := witnessBytes
  ehdr := ⟨3, 0x3E, 0, 64, 0, 56, 4, 0, 0, 0⟩
  phdrs :=
    [⟨1, 7, 0, 0, 0x240, 0x240⟩,
     ⟨2, 6, 0x140, 0x140, 0x70, 0x70⟩,
     ⟨3, 4, 0x120, 0x120, 28, 28⟩,
     ⟨0x6474E551, 6, 0, 0, 0, 0⟩]
  shdrs := []
  symtab := []
  dynsym :=
    [⟨"", [], 0, 0, 0, 0, 0⟩,
     ⟨"evil", [101, 118, 105, 108], 0x1a, 0, 1, 0x220, 4⟩]
  relas := [⟨0x230, 1, 6, 0⟩]

end Aux

namespace Contribution

set_option maxRecDepth 100000 in
theorem result :
    ∃ (spec : NativeRustcX64.BinaryBridge.X64ElfSpec)
      (bytes : ByteArray)
      (lay : NativeRustcX64.BinaryBridge.X64ElfLayout)
      (f : NativeRustc.Binary.Elf64.File),
      NativeRustcX64.BinaryBridge.verifyX64Elf spec bytes lay = .ok ()
      ∧ (NativeRustc.Binary.Elf64.parse bytes).toOption.map (·.dynsym) =
          some [⟨"", [], 0, 0, 0, 0, 0⟩,
            ⟨"evil", [101, 118, 105, 108], 0x1a, 0, 1, 0x220, 4⟩]
      ∧ (NativeRustc.Binary.Elf64.parse bytes).toOption.map (·.relas) =
          some [⟨0x230, 1, 6, 0⟩]
      ∧ f.ehdr.eType = 3
      ∧ f.ehdr.eMachine = 0x3E
      ∧ f.dynsym =
          [⟨"", [], 0, 0, 0, 0, 0⟩,
           ⟨"evil", [101, 118, 105, 108], 0x1a, 0, 1, 0x220, 4⟩]
      ∧ f.relas = [⟨0x230, 1, 6, 0⟩]
      ∧ spec.codeFns = []
      ∧ lay.codeAddrs = []
      ∧ (0x1a : UInt8) &&& 0xf = 10
      ∧ ∃ p ∈ f.phdrs, p.pType = 1 ∧ (p.pFlags &&& 1) != 0
          ∧ p.pVaddr ≤ 0x220 ∧ 0x220 < p.pVaddr + p.pFilesz := by
  refine ⟨Aux.witnessSpec, Aux.witnessBytes, Aux.witnessLay, Aux.witnessFile,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end Contribution

#print axioms Contribution.result
