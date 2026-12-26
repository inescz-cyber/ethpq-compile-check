import Elf.X64.Sym
import Bridge.NativeRustcX64.Code.Common.Program
import Bridge.NativeRustcX64.Rodata.Names
import Bridge.Elf.X64.Spec.Got
import Bridge.NativeRustcX64.Code.Sphincs
import Spec.Schemes.LeanSphincs

namespace WotsProbe
open NativeRustcX64 NativeRustcX64.Sym

theorem wots_exact [Host] {kc ks kk kh ku kf kw : Nat}
    (hc : Placed Common.Memcpy.code kc) (hs : Placed Common.Memset.code ks)
    (hk : Placed Common.KeccakF.code kk) (hh : Placed Common.Hash.code kh)
    (hu : Placed Common.Update.code ku) (hf : Placed Common.Finalize.code kf)
    (hw : Placed Sphincs.WotsLeaf.code kw) :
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
        then 222222 + (if 8 ∣ (rspOf m).toNat then 0 else 1111) + (if 8 ∣ (reg m .r9).toNat then 0 else 2222)
        else 111111 + (if 8 ∣ (rspOf m).toNat then 0 else 1111) + (if 8 ∣ (reg m .r9).toNat then 0 else 2222)) := by
  sorry

#print axioms WotsProbe.wots_exact
