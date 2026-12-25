import VeAux2
namespace Aux
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate
#print equations sortDedup.dedup
theorem dedup_nil1 {α : Type} (key : α → List UInt8) :
    sortDedup.dedup key [] = [] := by simp [sortDedup.dedup]
end Aux
