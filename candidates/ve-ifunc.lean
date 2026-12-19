import Bridge.Elf.X64.BinaryBridge

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

namespace Aux

open NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge

def witnessBytes : ByteArray :=
  ([(0, 127), (1, 69), (2, 76), (3, 70), (4, 2), (5, 1), (6, 1), (16, 3), (18, 62), (20, 1), (32, 64), (52, 64), (54, 56), (56, 5), (64, 1), (68, 5), (97, 4), (105, 16), (113, 16), (120, 1), (124, 6), (129, 16), (137, 16), (145, 16), (153, 8), (161, 16), (169, 16), (176, 2), (180, 6), (185, 17), (193, 17), (201, 17), (208, 112), (216, 112), (224, 8), (232, 3), (236, 4), (241, 22), (249, 22), (257, 22), (264, 28), (272, 28), (280, 1), (288, 81), (289, 229), (290, 116), (291, 100), (292, 6), (336, 16), (768, 72), (769, 49), (770, 192), (771, 195), (772, 144), (773, 144), (774, 144), (775, 144), (776, 144), (777, 144), (778, 144), (779, 144), (780, 144), (781, 144), (782, 144), (783, 144), (4352, 6), (4361, 18), (4368, 5), (4377, 19), (4384, 10), (4392, 16), (4400, 4), (4409, 20), (4416, 7), (4425, 21), (4432, 8), (4440, 24), (4632, 1), (4636, 26), (4638, 1), (4641, 3), (4648, 16), (4865, 101), (4866, 118), (4867, 105), (4868, 108), (5120, 1), (5124, 2), (5377, 23), (5384, 6), (5388, 1), (5632, 47), (5633, 108), (5634, 105), (5635, 98), (5636, 54), (5637, 52), (5638, 47), (5639, 108), (5640, 100), (5641, 45), (5642, 108), (5643, 105), (5644, 110), (5645, 117), (5646, 120), (5647, 45), (5648, 120), (5649, 56), (5650, 54), (5651, 45), (5652, 54), (5653, 52), (5654, 46), (5655, 115), (5656, 111), (5657, 46), (5658, 50)] : List (Nat × UInt8)).foldl
    (fun bs p => bs.set! p.1 p.2)
    (ByteArray.mk (Array.replicate 6144 0))

def witnessSpec : X64ElfSpec where
  codeFns := []
  rodataSecs := []
  gotSyms := []
  hiddenSyms := ["hidden"]

def witnessLay : X64ElfLayout :=
  ⟨[], [], [], []⟩

def witnessFile : File where
  bytes := witnessBytes
  ehdr := ⟨3, 0x3E, 0, 64, 0, 56, 5, 0, 0, 0⟩
  phdrs :=
    [⟨1, 5, 0, 0, 0x400, 0x1000⟩,
     ⟨1, 6, 0x1000, 0x1000, 0x800, 0x1000⟩,
     ⟨2, 6, 0x1100, 0x1100, 0x70, 0x70⟩,
     ⟨3, 4, 0x1600, 0x1600, 28, 28⟩,
     ⟨0x6474E551, 6, 0, 0, 0, 0⟩]
  shdrs := []
  symtab := []
  dynsym :=
    [⟨"", [], 0, 0, 0, 0, 0⟩,
     ⟨"evil", [101, 118, 105, 108], 0x1a, 0, 1, 0x300, 16⟩]
  relas := [⟨0x1700, 1, 6, 0⟩]

instance decidableEqExceptStringUnit : DecidableEq (Except String Unit)
  | .ok (), .ok () => isTrue rfl
  | .ok (), .error _ => isFalse (by simp)
  | .error _, .ok () => isFalse (by simp)
  | .error a, .error b =>
      match decEq a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by simp [h])

end Aux

namespace Contribution

theorem result :
    ∃ (spec : NativeRustcX64.BinaryBridge.X64ElfSpec)
      (bytes : ByteArray)
      (lay : NativeRustcX64.BinaryBridge.X64ElfLayout)
      (f : NativeRustc.Binary.Elf64.File),
      NativeRustcX64.BinaryBridge.verifyX64Elf spec bytes lay = .ok ()
      ∧ (NativeRustc.Binary.Elf64.parse bytes).toOption.map (·.dynsym) =
          some [⟨"", [], 0, 0, 0, 0, 0⟩,
            ⟨"evil", [101, 118, 105, 108], 0x1a, 0, 1, 0x300, 16⟩]
      ∧ (NativeRustc.Binary.Elf64.parse bytes).toOption.map (·.relas) =
          some [⟨0x1700, 1, 6, 0⟩]
      ∧ f.ehdr.eType = 3
      ∧ f.ehdr.eMachine = 0x3E
      ∧ f.dynsym =
          [⟨"", [], 0, 0, 0, 0, 0⟩,
           ⟨"evil", [101, 118, 105, 108], 0x1a, 0, 1, 0x300, 16⟩]
      ∧ f.relas = [⟨0x1700, 1, 6, 0⟩]
      ∧ spec.codeFns = []
      ∧ lay.codeAddrs = []
      ∧ (0x1a : UInt8) &&& 0xf = 10
      ∧ ∃ p ∈ f.phdrs, p.pType = 1 ∧ (p.pFlags &&& 1) != 0
          ∧ p.pVaddr ≤ 0x300 ∧ 0x300 < p.pVaddr + p.pFilesz := by
  refine ⟨Aux.witnessSpec, Aux.witnessBytes, Aux.witnessLay, Aux.witnessFile,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
