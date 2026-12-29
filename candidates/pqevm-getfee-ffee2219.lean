import EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests
import EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests
import EthLib.Execution.Proofs.Evm.Logic.LessGas

namespace Contribution
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Execution.Fees.BlobBaseFee
  (accum partialSum fakeExponential fakeExponential_eq_partialSum partialSum_le_of_le
    accum_eq_zero_of_le)
variable {fork : Fork} {message : Message fork} {gas : Nat}
  {state : EthLib.Execution.State.TransactionState} {substate : Substate}
  {returnData : ByteArray}
private theorem halted_gas {reverted : Bool} {output : ByteArray} {g g' : Nat}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate} {evm : Evm fork Nat}
    (h : g = g') (hh : Halted reverted output g st ss evm) :
    Halted reverted output g' st ss evm := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
  exact ⟨h1, h2, h3, h ▸ h4, h5, h6⟩
private theorem reshapeG {code : ByteArray} {pc : Nat} {s s' : List U256}
    {m m' : ByteArray} {g g' : Nat} {st : EthLib.Execution.State.TransactionState}
    {ss : Substate} {rd : ByteArray} (hs : s = s') (hm : m = m') (hg : g = g') :
    HoareG fork (At code message pc s m g st ss rd)
      (At code message pc s' m' g' st ss rd) := by
  subst hs hm hg
  exact Triple.of_imp fun _ h => h
private theorem revertExact {code : ByteArray} {revert : Nat} {stack : List U256}
    (hc : RevertCode code revert) (hfork : .shapella ≤ fork)
    (hstack : stack.length ≤ 4) (hgas : 5 ≤ gas) :
    SpecG fork (At code message revert stack .empty gas state substate returnData)
      (Halted true .empty (gas - 5) state substate) := by
  have hlt := hc.end_lt
  refine SpecG.seq (jumpdestG (by omega) hc.byte0 (by omega)) ?_
  refine SpecG.seq (push0G hfork (by omega) hc.byte1 (by omega)
    (by simp only [STACK_LIMIT]; omega)) ?_
  refine SpecG.seq (push0G hfork (by omega) hc.byte2 (by omega)
    (by simp only [STACK_LIMIT, List.length_cons]; omega)) ?_
  refine SpecG.consequence (revertG (code := code) (gas := gas - 1 - 2 - 2) (start := 0)
    (size := 0) (rest := stack) (memory := .empty) (message := message)
    (state := state) (substate := substate) (returnData := returnData)
    (Nat.le_trans (by decide) hfork) (by omega) hc.byte3
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_
  intro evm h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [extendMemory_of_length_eq_zero] at h3 h4
  refine ⟨h1, h2, ?_, by dsimp only at h4; omega, h5, h6⟩
  rw [h3]
  rfl
private theorem returnExact {code : ByteArray} {system revert size : Nat} {word : U256}
    (hc : FeePathCode code system 17 revert size) (hfork : .shapella ≤ fork)
    (hgas : 13 ≤ gas) :
    SpecG fork (At code message 130 [word] .empty gas state substate returnData)
      (Halted false (wordBytes word) (gas - 13) state substate) := by
  have hb := hc.byte
  have hl : ∀ i, i < 143 → i < code.size := fun i hi => hc.lt_size hi
  refine SpecG.seq (push0G hfork (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER])
    (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER])
    (by omega) (by simp [STACK_LIMIT])) ?_
  refine SpecG.seq (mstoreG (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER])
    (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER])
    (by simp only [ByteArray.size_empty, extendMemory_word]; omega)) ?_
  rw [ByteArray.size_empty, extendMemory_word]
  dsimp only
  rw [show BitVec.toNat (0 : U256) = 0 from rfl,
    memoryWrite_whole (by rw [size_memoryExtend, size_wordBytes]; rfl)]
  refine SpecG.seq (push1G (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER])
    (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER])
    (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER])
    (by omega) (by simp [STACK_LIMIT])) ?_
  refine SpecG.seq (push0G hfork (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER])
    (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER])
    (by omega) (by simp [STACK_LIMIT])) ?_
  have hle : extendMemory (wordBytes word).size [(0, 32#256)] =
      ⟨0, 0⟩ := extendMemory_of_le (by rw [size_wordBytes]; decide)
  refine SpecG.consequence (returnG (code := code) (pc := 135) (gas := gas - 13)
    (start := 0) (size := 32#256) (rest := []) (message := message) (state := state)
    (substate := substate) (returnData := returnData)
    (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER])
    (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER])
    (by rw [hle]; exact Nat.zero_le _)) (fun _ h => h) ?_
  intro evm h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [hle] at h3 h4
  refine ⟨h1, h2, ?_, by dsimp only at h4; omega, h5, h6⟩
  rw [h3]
  dsimp only
  rw [memoryExtend_zero]
  conv => rhs; rw [← memoryReadBytes_whole (memory := wordBytes word)]
  rw [size_wordBytes]
  rfl
private theorem loopExitG {code : ByteArray} {o : Nat} {memory : ByteArray}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The code runs the loop of the fee from byte `o + 69`.
    (hc : FeeLoopCode code o)
    -- The excess `x`, the fraction `d`, the step `j` and the gas `g`.
    {x : U256} {d j g : Nat}
    -- The fraction is positive.
    (hpos : 0 < d)
    -- The accumulator at step `j` is 0.
    (hacc : accum 1 x.toNat d j = 0)
    -- The sum of the first `j` accumulators is less than `2^256`.
    (hps : partialSum 1 x.toNat d j < 2 ^ 256)
    -- The fraction is less than `2^256`.
    (hd : d < 2 ^ 256)
    -- The frame has at least 49 gas.
    (hg : 49 ≤ g) :
    -- The frame starts at the head with the sum, the accumulator, `j + 1`, `x` and `d` stacked.
    HoareG fork (At code message (o + 77) [BitVec.ofNat 256 (partialSum 1 x.toNat d j),
        BitVec.ofNat 256 (accum 1 x.toNat d j), BitVec.ofNat 256 (j + 1), x, BitVec.ofNat 256 d]
        memory g state substate returnData)
      -- It divides the sum by the fraction and reaches byte `o + 113` with the fee, for 49 gas.
      (At code message (o + 113) [BitVec.ofNat 256 (fakeExponential 1 x.toNat d hpos)] memory
        (g - 49) state substate returnData) := by
  have hl : ∀ i, i < 113 → o + i < code.size := fun i h => by have := hc.size; omega
  have hdest : (BitVec.ofNat 256 (o + 104)).toNat = o + 104 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.dest_lt; omega)]
  rw [hacc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  -- The accumulator is 0, so the JUMPI at byte `o + 84` lands at `o + 104`.
  refine Triple.seq (jumpi_takenG (hl 84 (by decide)) (by evm_code [hc.byte, hl, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]) (by omega) (by decide)
    (by rw [hdest]; exact hc.dest104)) ?_
  rw [hdest]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  refine reshapeG ?_ rfl rfl
  rw [fakeExponential_eq_partialSum hacc, div_ofNat hps hd]
private theorem loopBodyG {code : ByteArray} {o : Nat} {memory : ByteArray}
    -- The fork is Shapella or later.
    (hfork : .shapella ≤ fork)
    -- The code runs the loop of the fee from byte `o + 69`.
    (hc : FeeLoopCode code o)
    -- The excess `x`, the fraction `d`, the step `j` and the gas `g`.
    {x : U256} {d j g : Nat}
    -- The accumulator at step `j` is not 0.
    (hacc : accum 1 x.toNat d j ≠ 0)
    -- The product of that accumulator and the excess is less than `2^256`.
    (hmul : accum 1 x.toNat d j * x.toNat < 2 ^ 256)
    -- The sum of the first `j + 1` accumulators is less than `2^256`.
    (hps : partialSum 1 x.toNat d (j + 1) < 2 ^ 256)
    -- The divisor, the fraction times `j + 1`, is less than `2^256`.
    (hd : d * (j + 1) < 2 ^ 256)
    -- The frame has at least 87 gas.
    (hg : 87 ≤ g) :
    -- The frame starts at the head with the sum, the accumulator, `j + 1`, `x` and `d` stacked.
    HoareG fork (At code message (o + 77) [BitVec.ofNat 256 (partialSum 1 x.toNat d j),
        BitVec.ofNat 256 (accum 1 x.toNat d j), BitVec.ofNat 256 (j + 1), x, BitVec.ofNat 256 d]
        memory g state substate returnData)
      -- It comes back to the head with the stack of step `j + 1`, for 87 gas.
      (At code message (o + 77) [BitVec.ofNat 256 (partialSum 1 x.toNat d (j + 1)),
        BitVec.ofNat 256 (accum 1 x.toNat d (j + 1)), BitVec.ofNat 256 (j + 1 + 1), x,
        BitVec.ofNat 256 d] memory (g - 87) state substate returnData) := by
  have hl : ∀ i, i < 113 → o + i < code.size := fun i h => by have := hc.size; omega
  have hdest : (BitVec.ofNat 256 (o + 77)).toNat = o + 77 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.dest_lt; omega)]
  have ha : accum 1 x.toNat d j < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hps
  have hz : isZero (greaterThan (BitVec.ofNat 256 (accum 1 x.toNat d j)) 0) = 0 := by
    simp [isZero, greaterThan, Nat.mod_eq_of_lt ha, Nat.pos_of_ne_zero hacc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  evm_stepG [hc.byte, hl, hc.push69, hc.push73, hc.push82, hc.push96, hc.push101, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]
  -- The JUMP at byte `o + 103` goes back to the head at `o + 77`.
  refine Triple.seq (jumpG (hl 103 (by decide)) (by evm_code [hc.byte, hl, ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, FEE_LOOP_NUMBER, Nat.add_assoc]) (by omega)
    (by rw [hdest]; exact hc.dest77)) ?_
  rw [hdest]
  have e1 : mul x (BitVec.ofNat 256 (accum 1 x.toNat d j)) =
      BitVec.ofNat 256 (accum 1 x.toNat d j * x.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mul_comm]
  have e2 : mul (BitVec.ofNat 256 (j + 1)) (BitVec.ofNat 256 d) =
      BitVec.ofNat 256 (d * (j + 1)) := by
    rw [mul, BitVec.ofNat_mul_ofNat, Nat.mul_comm]
  refine reshapeG ?_ rfl (by omega)
  rw [e1, e2, div_ofNat hmul hd, add, add, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
    Nat.add_comm (accum _ _ _ _), Nat.add_comm 1 (j + 1)]
  rfl
private theorem headG {code : ByteArray} (hfork : .shapella ≤ fork)
    (hc : FeeLoopCode code 0) {x : U256} {m n : Nat}
    (hfits : FeeFits 1 17 x.toNat m) (hn0 : accum 1 x.toNat 17 n = 0) (hnm : n ≤ m)
    (hleast : ∀ k < n, accum 1 x.toNat 17 k ≠ 0) :
    ∀ (r j g : Nat), j + r = n → 49 + 87 * r ≤ g →
      HoareG fork (At code message 77
          [BitVec.ofNat 256 (partialSum 1 x.toNat 17 j),
            BitVec.ofNat 256 (accum 1 x.toNat 17 j), BitVec.ofNat 256 (j + 1), x,
            BitVec.ofNat 256 17]
          .empty g state substate returnData)
        (At code message 113
          [BitVec.ofNat 256 (fakeExponential 1 x.toNat 17 (by decide))]
          .empty (g - (49 + 87 * r)) state substate returnData) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hfits
  intro r
  induction r with
  | zero =>
    intro j g hj hg
    have hjn : j = n := by omega
    subst hjn
    rw [show g - (49 + 87 * 0) = g - 49 by omega]
    exact loopExitG hfork hc (by decide) hn0
      (Nat.lt_of_le_of_lt (partialSum_le_of_le hnm) hf2) (by decide) (by omega)
  | succ r ih =>
    intro j g hj hg
    have hjlt : j < n := by omega
    refine Triple.seq (loopBodyG hfork hc (hleast j hjlt) (hf4 j (by omega))
      (Nat.lt_of_le_of_lt (partialSum_le_of_le (by omega : j + 1 ≤ m)) hf2)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 17 (by omega : j + 1 ≤ m + 1)) hf3)
      (by omega)) ?_
    have hnext := ih (j + 1) (g - 87) (by omega) (by omega)
    rw [show g - (49 + 87 * (r + 1)) = g - 87 - (49 + 87 * r) by omega]
    exact hnext
private theorem specExact {code : ByteArray} {system revert size m n p : Nat}
    (hc : FeePathCode code system 17 revert size)
    (hfork : .shapella ≤ fork) (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hsize : message.calldata.size ≠ size) (hpure : message.txEnv.pure = false)
    (hbound : message.calldata.size < 2 ^ 256)
    (hp : p = if decide (U256.toBeBytes 0 ∉
      substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100)
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits 1 17 (storageOf state message.currentTarget 0).toNat m)
    (hn : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      accum 1 (storageOf state message.currentTarget 0).toNat 17 n = 0 ∧ n ≤ m ∧
        ∀ k < n, accum 1 (storageOf state message.currentTarget 0).toNat 17 k ≠ 0)
    (hg1 : storageOf state message.currentTarget 0 = EXCESS_INHIBITOR →
      53 + p ≤ gas)
    (hg2 : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      message.calldata.size ≠ 0 → 157 + p + 87 * n ≤ gas)
    (hg3 : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      message.calldata.size = 0 → message.value ≠ 0 → 172 + p + 87 * n ≤ gas)
    (hg4 : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      message.calldata.size = 0 → message.value = 0 → 180 + p + 87 * n ≤ gas) :
    SpecG fork (At code message 0 [] .empty gas state substate returnData) fun evm =>
      (storageOf state message.currentTarget 0 = EXCESS_INHIBITOR →
        ∃ st ss, Halted true .empty (gas - (53 + p)) st ss evm) ∧
      (storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
        message.calldata.size ≠ 0 →
        ∃ st ss, Halted true .empty (gas - (157 + p + 87 * n)) st ss evm) ∧
      (storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
        message.calldata.size = 0 → message.value ≠ 0 →
        ∃ st ss, Halted true .empty (gas - (172 + p + 87 * n)) st ss evm) ∧
      (storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
        message.calldata.size = 0 → message.value = 0 →
        ∃ st ss, Halted false
          (wordBytes (BitVec.ofNat 256
            (fakeExponential 1 (storageOf state message.currentTarget 0).toNat 17
              (by decide))))
          (gas - (180 + p + 87 * n)) st ss evm) := by
  have hb := hc.byte
  have hl : ∀ i, i < 143 → i < code.size := fun i hi => hc.lt_size hi
  have hc' := equal_SYSTEM_ADDRESS_of_ne hcaller
  have hp100 : 100 ≤ p := by rw [hp]; split <;> omega
  have hgas0 : 53 + p ≤ gas := by
    by_cases hinh : storageOf state message.currentTarget 0 = EXCESS_INHIBITOR
    · exact hg1 hinh
    · by_cases hs0 : message.calldata.size = 0
      · by_cases hv : message.value = 0
        · have := hg4 hinh hs0 hv; omega
        · have := hg3 hinh hs0 hv; omega
      · have := hg2 hinh hs0; omega
  evm_stepG [hb, hl, hc.push1, hc.push23, hc.push26, ne_eq, Nat.reduceEqDiff,
    not_false_eq_true, FEE_PATH_NUMBER]
  evm_stepG [hb, hl, hc.push1, hc.push23, hc.push26, ne_eq, Nat.reduceEqDiff,
    not_false_eq_true, FEE_PATH_NUMBER]
  evm_stepG [hb, hl, hc.push1, hc.push23, hc.push26, ne_eq, Nat.reduceEqDiff,
    not_false_eq_true, FEE_PATH_NUMBER]
  evm_stepG [hb, hl, hc.push1, hc.push23, hc.push26, ne_eq, Nat.reduceEqDiff,
    not_false_eq_true, FEE_PATH_NUMBER]
  evm_stepG [hb, hl, hc.push1, hc.push23, hc.push26, ne_eq, Nat.reduceEqDiff,
    not_false_eq_true, FEE_PATH_NUMBER]
  evm_stepG [hb, hl, hc.push1, hc.push23, hc.push26, ne_eq, Nat.reduceEqDiff,
    not_false_eq_true, FEE_PATH_NUMBER]
  evm_stepG [hb, hl, hc.push1, hc.push23, hc.push26, ne_eq, Nat.reduceEqDiff,
    not_false_eq_true, FEE_PATH_NUMBER]
  have hcost : (if AccessKind.of (U256.toBeBytes 0)
        (substate.accessedStorageKeys.getD message.currentTarget ∅) =
        AccessKind.cold then 2100 else 100) = p := by
    rw [hp]
    by_cases hm : U256.toBeBytes 0 ∈
        substate.accessedStorageKeys.getD message.currentTarget ∅ <;>
      simp [AccessKind.of, hm]
  refine SpecG.seq (sloadG (code := code) (pc := 29) (gas := gas - 26) (key := 0)
    (rest := [BitVec.ofNat 256 17]) (Nat.le_trans (by decide) hfork)
    (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER])
    (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER]) rfl
    (by rw [hcost]; omega) hpure) ?_
  rw [hcost]
  change SpecG fork (At code message 30
    (storageOf state message.currentTarget 0 :: [BitVec.ofNat 256 17]) _ _ _ _ _) _
  generalize hx : storageOf state message.currentTarget 0 = x at hfits hn hg1 hg2 hg3 hg4 ⊢
  evm_stepG [hb, hl, hc.push31, hc.push65, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
    FEE_PATH_NUMBER]
  evm_stepG [hb, hl, hc.push31, hc.push65, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
    FEE_PATH_NUMBER]
  evm_stepG [hb, hl, hc.push31, hc.push65, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
    FEE_PATH_NUMBER]
  have hw : BitVec.ofNat 256 (2 ^ 256 - 1) = EXCESS_INHIBITOR := rfl
  evm_stepG [hb, hl, hc.push31, hc.push65, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
    FEE_PATH_NUMBER]
  have hrevto : (BitVec.ofNat 256 revert).toNat = revert := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.rev.lt; omega)]
  by_cases hinh : x = EXCESS_INHIBITOR
  · have hz : equal (BitVec.ofNat 256 (2 ^ 256 - 1)) x ≠ 0 := by
      simp [equal, hinh, hw]
    simp only [Nat.reducePow, Nat.reduceSub] at hz
    refine SpecG.seq (jumpi_takenG (hl 68 (by decide))
      (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER])
      (by omega) hz (by rw [hrevto]; exact hc.rev.dest)) ?_
    rw [hrevto]
    refine SpecG.consequence (revertExact hc.rev hfork (by simp) (by omega))
      (fun _ h => h) ?_
    intro evm hh
    refine ⟨fun _ => ⟨_, _, halted_gas (by omega) hh⟩,
      fun h => absurd hinh h, fun h => absurd hinh h, fun h => absurd hinh h⟩
  · have hz : equal (BitVec.ofNat 256 (2 ^ 256 - 1)) x = 0 := by
      rw [equal, ite_eq_right_iff, hw]
      exact fun e => absurd e.symm hinh
    simp only [Nat.reducePow, Nat.reduceSub] at hz
    evm_stepG [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER]
    have hgasn : 180 + p + 87 * n ≤ gas ∨ 172 + p + 87 * n ≤ gas ∨
        157 + p + 87 * n ≤ gas := by
      by_cases hs0 : message.calldata.size = 0
      · by_cases hv : message.value = 0
        · exact Or.inl (hg4 hinh hs0 hv)
        · exact Or.inr (Or.inl (hg3 hinh hs0 hv))
      · exact Or.inr (Or.inr (hg2 hinh hs0))
    evm_stepG [hb, hl, hc.loop.push69, hc.loop.push73, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.loop.push69, hc.loop.push73, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.loop.push69, hc.loop.push73, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.loop.push69, hc.loop.push73, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.loop.push69, hc.loop.push73, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.loop.push69, hc.loop.push73, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    refine SpecG.seq (headG hfork hc.loop (hfits hinh) (hn hinh).1 (hn hinh).2.1
      (hn hinh).2.2 n 0 _ (by omega) (by rcases hgasn with h | h | h <;> omega)) ?_
    have hs : equal (BitVec.ofNat 256 size)
        (BitVec.ofNat 256 message.calldata.size) = 0 := by
      rw [equal, ite_eq_right_iff]
      intro e
      have hto := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound,
        Nat.mod_eq_of_lt (by have := hc.size_lt; omega : size < 2 ^ 256)] at hto
      omega
    evm_stepG [hb, hl, hc.push114, hc.push117, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.push114, hc.push117, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.push114, hc.push117, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.push114, hc.push117, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.push114, hc.push117, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.push121, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
      FEE_PATH_NUMBER]
    evm_stepG [hb, hl, hc.push121, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
      FEE_PATH_NUMBER]
    by_cases hs0 : message.calldata.size = 0
    · have hz0 : BitVec.ofNat 256 message.calldata.size = 0 := by rw [hs0]; rfl
      evm_stepG [hb, hl, hc.push126, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
        FEE_PATH_NUMBER]
      evm_stepG [hb, hl, hc.push126, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
        FEE_PATH_NUMBER]
      evm_stepG [hb, hl, hc.push126, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
        FEE_PATH_NUMBER]
      by_cases hv : message.value = 0
      · have hg4' := hg4 hinh hs0 hv
        evm_stepG [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true, FEE_PATH_NUMBER]
        refine SpecG.consequence (returnExact hc hfork (by
          have := hg4 hinh hs0 hv; omega)) (fun _ h => h) ?_
        intro evm hh
        refine ⟨fun h => absurd h hinh, fun _ hne => absurd hs0 hne,
          fun _ _ hne => absurd hv hne,
          fun _ _ _ => ⟨_, _, halted_gas (by
            have := hg4 hinh hs0 hv; omega) hh⟩⟩
      · refine SpecG.seq (jumpi_takenG (hl 129 (by decide))
          (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
            FEE_PATH_NUMBER]) (by
            have := hg3 hinh hs0 hv; omega) hv
          (by rw [hrevto]; exact hc.rev.dest)) ?_
        rw [hrevto]
        refine SpecG.consequence (revertExact hc.rev hfork (by simp) (by
          have := hg3 hinh hs0 hv; omega)) (fun _ h => h) ?_
        intro evm hh
        refine ⟨fun h => absurd h hinh, fun _ hne => absurd hs0 hne,
          fun _ _ _ => ⟨_, _, halted_gas (by
            have := hg3 hinh hs0 hv; omega) hh⟩,
          fun _ _ hve => absurd hve hv⟩
    · have hnz : BitVec.ofNat 256 message.calldata.size ≠ 0 := by
        intro e
        have hto := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound] at hto
        exact hs0 hto
      refine SpecG.seq (jumpi_takenG (hl 124 (by decide))
        (by evm_code [hb, hl, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
          FEE_PATH_NUMBER]) (by
          have := hg2 hinh hs0; omega) hnz
        (by rw [hrevto]; exact hc.rev.dest)) ?_
      rw [hrevto]
      refine SpecG.consequence (revertExact hc.rev hfork (by simp) (by
        have := hg2 hinh hs0; omega)) (fun _ h => h) ?_
      intro evm hh
      refine ⟨fun h => absurd h hinh,
        fun _ _ => ⟨_, _, halted_gas (by
          have := hg2 hinh hs0; omega) hh⟩,
        fun _ hse => absurd hse hs0, fun _ hse => absurd hse hs0⟩
private theorem leastIndex {x m : Nat} (h : accum 1 x 17 m = 0) :
    ∃ n, n ≤ m ∧ accum 1 x 17 n = 0 ∧ ∀ k < n, accum 1 x 17 k ≠ 0 := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl 0, h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
    by_cases hm : accum 1 x 17 m = 0
    · obtain ⟨n, hnm, hn0, hleast⟩ := ih hm
      exact ⟨n, by omega, hn0, hleast⟩
    · refine ⟨m + 1, Nat.le_refl _, h, fun k hk hk0 => hm ?_⟩
      exact accum_eq_zero_of_le hk0 (by omega)
theorem result {code : ByteArray} {system revert size m : Nat}
    (hc : FeePathCode code system 17 revert size)
    {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {evm stopped : Evm fork Nat}
    (hfork : .shapella ≤ fork) (_hglam : fork < .glamsterdam)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hsize : message.calldata.size ≠ size)
    (hpure : message.txEnv.pure = false)
    (hbound : message.calldata.size < 2 ^ 256)
    (hfits : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
      FeeFits 1 17 (storageOf state message.currentTarget 0).toNat m)
    (start : At code message 0 [] .empty gas state substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped) :
    ∃ x p, x = storageOf state message.currentTarget 0 ∧ (p = 100 ∨ p = 2100) ∧
      (x = EXCESS_INHIBITOR → stopped.error ≠ none ∧
        (53 + p ≤ gas → ∃ st ss, Halted true .empty (gas - (53 + p)) st ss stopped)) ∧
      (x ≠ EXCESS_INHIBITOR → ∃ n, accum 1 x.toNat 17 n = 0 ∧
        (∀ k < n, accum 1 x.toNat 17 k ≠ 0) ∧ 1 ≤ n ∧ n ≤ m ∧
        (message.calldata.size ≠ 0 → stopped.error ≠ none ∧
          (157 + p + 87 * n ≤ gas →
            ∃ st ss, Halted true .empty (gas - (157 + p + 87 * n)) st ss stopped)) ∧
        (message.calldata.size = 0 → message.value ≠ 0 → stopped.error ≠ none ∧
          (172 + p + 87 * n ≤ gas →
            ∃ st ss, Halted true .empty (gas - (172 + p + 87 * n)) st ss stopped)) ∧
        (message.calldata.size = 0 → message.value = 0 →
          (180 + p + 87 * n ≤ gas → ∃ st ss, Halted false
            (wordBytes (BitVec.ofNat 256 (fakeExponential 1 x.toNat 17 (by decide))))
            (gas - (180 + p + 87 * n)) st ss stopped) ∧
          (gas < 180 + p + 87 * n → stopped.error ≠ none))) := by
  obtain ⟨p, hp⟩ : ∃ p, p = if decide (U256.toBeBytes 0 ∉
    substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100 :=
    ⟨_, rfl⟩
  refine ⟨storageOf state message.currentTarget 0, p, rfl, ?_, ?_, ?_⟩
  · rw [hp]; split <;> simp
  · intro hinh
    constructor
    · refine no_ok_of_specG (B := 53 + p)
        (Q := fun g evm => ∃ st ss, Halted true .empty (g - (53 + p)) st ss evm)
        (fun g hg => ?_) ?_ start within hrun
      · refine SpecG.consequence (specExact (gas := g) (n := 0) hc hfork hcaller hsize
          hpure hbound hp hfits (fun h => absurd hinh h) (fun _ => hg)
          (fun h => absurd hinh h) (fun h => absurd hinh h)
          (fun h => absurd hinh h)) (fun _ h => h) (fun evm hh => hh.1 hinh)
      · rintro g evm ⟨st, ss, hh⟩
        rw [hh.2.1]; simp
    · intro hge
      obtain ⟨s, hs, hq⟩ := SpecG.runFrame (specExact (n := 0) hc hfork hcaller hsize
        hpure hbound hp hfits (fun h => absurd hinh h) (fun _ => hge)
        (fun h => absurd hinh h) (fun h => absurd hinh h)
        (fun h => absurd hinh h)) start within
      rw [hrun] at hs
      cases hs
      exact hq.1 hinh
  · intro hinh
    obtain ⟨hf1, hf2, hf3, hf4⟩ := hfits hinh
    obtain ⟨n, hnm, hn0, hleast⟩ := leastIndex hf1
    have hn1 : 1 ≤ n := by
      by_cases h1 : 1 ≤ n
      · exact h1
      · have hn00 : n = 0 := by omega
        rw [hn00] at hn0
        simp [accum] at hn0
    have hn : storageOf state message.currentTarget 0 ≠ EXCESS_INHIBITOR →
        accum 1 (storageOf state message.currentTarget 0).toNat 17 n = 0 ∧ n ≤ m ∧
          ∀ k < n, accum 1 (storageOf state message.currentTarget 0).toNat 17 k ≠ 0 :=
      fun _ => ⟨hn0, hnm, hleast⟩
    refine ⟨n, hn0, hleast, hn1, hnm, ?_, ?_, ?_⟩
    · intro hs0
      constructor
      · refine no_ok_of_specG (B := 157 + p + 87 * n)
          (Q := fun g evm => ∃ st ss,
            Halted true .empty (g - (157 + p + 87 * n)) st ss evm)
          (fun g hg => ?_) ?_ start within hrun
        · refine SpecG.consequence (specExact (gas := g) hc hfork hcaller hsize hpure
            hbound hp hfits hn (fun h => absurd h hinh) (fun _ _ => hg)
            (fun _ hse => absurd hse hs0) (fun _ hse => absurd hse hs0))
            (fun _ h => h) (fun evm hh => hh.2.1 hinh hs0)
        · rintro g evm ⟨st, ss, hh⟩
          rw [hh.2.1]; simp
      · intro hge
        obtain ⟨s, hs, hq⟩ := SpecG.runFrame (specExact hc hfork hcaller hsize hpure
          hbound hp hfits hn (fun h => absurd h hinh) (fun _ _ => hge)
          (fun _ hse => absurd hse hs0) (fun _ hse => absurd hse hs0)) start within
        rw [hrun] at hs
        cases hs
        exact hq.2.1 hinh hs0
    · intro hs0 hv
      constructor
      · refine no_ok_of_specG (B := 172 + p + 87 * n)
          (Q := fun g evm => ∃ st ss,
            Halted true .empty (g - (172 + p + 87 * n)) st ss evm)
          (fun g hg => ?_) ?_ start within hrun
        · refine SpecG.consequence (specExact (gas := g) hc hfork hcaller hsize hpure
            hbound hp hfits hn (fun h => absurd h hinh) (fun _ hne => absurd hs0 hne)
            (fun _ _ _ => hg) (fun _ _ hve => absurd hve hv))
            (fun _ h => h) (fun evm hh => hh.2.2.1 hinh hs0 hv)
        · rintro g evm ⟨st, ss, hh⟩
          rw [hh.2.1]; simp
      · intro hge
        obtain ⟨s, hs, hq⟩ := SpecG.runFrame (specExact hc hfork hcaller hsize hpure
          hbound hp hfits hn (fun h => absurd h hinh) (fun _ hne => absurd hs0 hne)
          (fun _ _ _ => hge) (fun _ _ hve => absurd hve hv)) start within
        rw [hrun] at hs
        cases hs
        exact hq.2.2.1 hinh hs0 hv
    · intro hs0 hv
      constructor
      · intro hge
        obtain ⟨s, hs, hq⟩ := SpecG.runFrame (specExact hc hfork hcaller hsize hpure
          hbound hp hfits hn (fun h => absurd h hinh) (fun _ hne => absurd hs0 hne)
          (fun _ _ hve => absurd hv hve) (fun _ _ _ => hge)) start within
        rw [hrun] at hs
        cases hs
        exact hq.2.2.2 hinh hs0 hv
      · intro hlt hok
        have hspec := specExact (gas := gas + (180 + p + 87 * n)) (returnData := returnData) hc hfork hcaller hsize
          hpure hbound hp hfits hn (fun h => absurd h hinh)
          (fun _ hne => absurd hs0 hne) (fun _ _ hve => absurd hv hve)
          (fun _ _ _ => by omega)
        have hQ := SpecG.low hspec (start.addGas (180 + p + 87 * n)) within hrun hok
        obtain ⟨st, ss, hh⟩ := hQ.2.2.2 hinh hs0 hv
        have hgas_eq := hh.2.2.2.1
        simp only [gas_addGas] at hgas_eq
        omega
private theorem withdrawal_feePath :
    FeePathCode EthLib.Execution.Blocks.WithdrawalRequests.CODE 0xcb 17 500 56 :=
  EthLib.Execution.Blocks.WithdrawalRequests.feePathCode_CODE
private theorem consolidation_feePath :
    FeePathCode EthLib.Execution.Blocks.ConsolidationRequests.CODE 0xd3 17 410 96 :=
  EthLib.Execution.Blocks.ConsolidationRequests.feePathCode_CODE
end Contribution

#print axioms Contribution.result

namespace MeasureAux
open Lean
def renderLevel : Level → String
  | .zero => "0"
  | .succ l => "(succ " ++ renderLevel l ++ ")"
  | .max a b => "(max " ++ renderLevel a ++ " " ++ renderLevel b ++ ")"
  | .imax a b => "(imax " ++ renderLevel a ++ " " ++ renderLevel b ++ ")"
  | .param _ => "u0"
  | .mvar _ => "u0"
def biStr : BinderInfo → String
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"
def render : Expr → String
  | .bvar i => "#" ++ toString i
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort l => "(Sort " ++ renderLevel l ++ ")"
  | .const n ls => n.toString ++ (if ls.isEmpty then "" else ".{" ++ String.intercalate "," (ls.map renderLevel) ++ "}")
  | .app f a => "(app " ++ render f ++ " " ++ render a ++ ")"
  | .lam _ t b bi => "(lambda " ++ render t ++ " " ++ render b ++ " " ++ biStr bi ++ ")"
  | .forallE _ t b bi => "(forall " ++ render t ++ " " ++ render b ++ " " ++ biStr bi ++ ")"
  | .letE _ t v b _ => "(let " ++ render t ++ " " ++ render v ++ " " ++ render b ++ " default)"
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => toString (repr s)
  | .mdata _ e => render e
  | .proj n i e => "(proj " ++ n.toString ++ " " ++ toString i ++ " " ++ render e ++ ")"
def consts : Expr → List Name
  | .const n _ => [n]
  | .app f a => consts f ++ consts a
  | .lam _ t b _ => consts t ++ consts b
  | .forallE _ t b _ => consts t ++ consts b
  | .letE _ t v b _ => consts t ++ consts v ++ consts b
  | .mdata _ e => consts e
  | .proj n _ e => n :: consts e
  | _ => []
end MeasureAux

open Lean Elab Command MeasureAux in
elab "#measure" : command => do
  let env ← getEnv
  let isLocal (n : Name) : Bool := (n.toString.splitOn "Contribution").length > 1
  let some info := env.find? `Contribution.result | throwError "no result"
  let thmStr := "theorem : " ++ render info.type
  let mut total := thmStr.length
  let mut seen : List Name := []
  let mut queue : List Name := (consts info.type).filter isLocal
  let mut report := "MEASURE theorem=" ++ toString thmStr.length ++ "\n"
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if !seen.contains n then
      seen := n :: seen
      match env.find? n with
      | none => report := report ++ "MEASURE missing " ++ n.toString ++ "\n"
      | some ci =>
        let mut s := "\n" ++ n.toString ++ " : " ++ render ci.type
        let mut refs := consts ci.type
        match ci with
        | .defnInfo d => s := s ++ " := " ++ render d.value; refs := refs ++ consts d.value
        | .inductInfo d =>
          for c in d.ctors do queue := c :: queue
          queue := (n ++ `rec) :: queue
        | .recInfo d =>
          for r in d.rules do
            s := s ++ "\nrule " ++ r.ctor.toString ++ " := " ++ render r.rhs
            refs := refs ++ consts r.rhs
        | _ => pure ()
        total := total + s.length
        report := report ++ "MEASURE def " ++ n.toString ++ "=" ++ toString s.length ++ "\n"
        for r in refs do
          if isLocal r && !seen.contains r then queue := r :: queue
  report := report ++ "MEASURE total=" ++ toString total ++ " limit=32768"
  logInfo report

#measure
