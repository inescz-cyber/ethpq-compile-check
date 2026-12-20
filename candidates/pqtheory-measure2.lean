import QuantumFoundations.Measurement
import QuantumFoundations.ForMathlib.Analysis.Matrix.PosSemidef

open Matrix
open scoped ComplexOrder

#check @Quantum.Measurement.POVM
#check @Quantum.Measurement.MeasurementOps
#check @Quantum.Measurement.measureOps
#check @Quantum.Measurement.ProjectiveMeasurement
#check @Quantum.Measurement.projectiveMeasure
#check @Quantum.Measurement.bornProb
#check @Quantum.Measurement.bornProb_sum
#check @Quantum.QComp.ofKraus_branch
#check @Matrix.PosSemidef.trace_nonneg
#check @Matrix.PosSemidef.trace_eq_zero_iff
#check @Matrix.PosSemidef.trace_mul_re_nonneg
#check @Matrix.PosSemidef.mul_mul_conjTranspose_same
#check @Matrix.posSemidef_conjTranspose_mul_self
#check @Matrix.trace_conjTranspose_mul_self_eq_zero_iff
#check @Matrix.trace_sum
#check @Matrix.trace_mul_cycle
#check @Matrix.trace_mul_comm
#check @Complex.nonneg_iff
#check @Complex.sum_re
#check @Finset.single_le_sum
#check @Finset.sum_eq_zero_iff_of_nonneg
#check @Finset.add_sum_erase
#check @Matrix.trace_conjTranspose
#check @Matrix.conjTranspose_mul
#check @Matrix.IsHermitian.eq

example {d : Type} [Fintype d] [DecidableEq d] {α : Type} [Fintype α]
    (M : Quantum.Measurement.MeasurementOps d α) (a : α) (ρ : Matrix d d ℂ) :
    (Quantum.Measurement.measureOps M).branch a ρ =
      M.op a * ρ * (M.op a)ᴴ := rfl

example {d : Type} [Fintype d] [DecidableEq d] {α : Type} [Fintype α]
    (P : Quantum.Measurement.ProjectiveMeasurement d α) (a : α) (ρ : Matrix d d ℂ) :
    (Quantum.Measurement.projectiveMeasure P).branch a ρ =
      P.op a * ρ * (P.op a)ᴴ := rfl

example {d : Type} [Fintype d] [DecidableEq d] {α : Type} [Fintype α]
    (P : Quantum.Measurement.ProjectiveMeasurement d α) :
    ∑ a, (P.op a)ᴴ * P.op a = 1 := P.completeness

-- trace determination entry extraction test
example {d : Type} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) (i j : d) :
    (A * Matrix.of (fun x y => if x = j then if y = i then (1 : ℂ) else 0 else 0)).trace
      = A i j := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.of_apply, Finset.sum_ite_eq,
    Finset.sum_ite_eq']
