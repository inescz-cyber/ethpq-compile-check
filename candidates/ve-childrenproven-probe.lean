import Spec.Aggregate
import Security.GuestSoundness
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Aggregate
#eval ("guestBytecode.length", guestBytecode.length)
#eval ("bytecodeVars", bytecodeVars)
#eval ("tables.length", tables.length)
#eval ("minLogMem maxLogMem", minLogMem, maxLogMem)
#eval ("busBits", busBits)
#check @assemble
#check @freshPoint
#check @ChildrenProven
#check @DeferredClaimBatched
#check @verifyDeferred
#check @announcedLayoutAndRate
-- try announced: logMemory = minLogMem, tableRows all zero, rate 1
def ann : List Nat := [minLogMem,0,0,0,0,0,0,1]
#eval ("buildLayout some?", (buildLayout guestBytecode minLogMem [0,0,0,0,0,0]).isSome)
#eval match buildLayout guestBytecode minLogMem [0,0,0,0,0,0] with
  | some l => (l.logMemory, l.logBytecode, l.stackLog, l.stackLanes, l.tableLogHeights,
      l.push.length, l.pull.length, l.count.length,
      (busLayout [0, l.logMemory, l.logBytecode] l.push).depth)
  | none => (0,0,0,0,[],0,0,0,0)
#eval ("ladder stackLog?", match buildLayout guestBytecode minLogMem [0,0,0,0,0,0] with
  | some l => (Whir.ladder l.stackLog 1).map List.length | none => none)
