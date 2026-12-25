import VCVio.CryptoFoundations.CoordinateFork.Extraction
import VCVio.OracleComp.QueryTracking.ExpectedQueryCount
import Mathlib.Tactic

open OracleComp OracleSpec SigmaProtocol
open scoped ENNReal

#check @Fintype.mPi
#check @OracleComp.simulateQ
#check @QueryImpl
#check @OracleComp.expectedSimulatedQueryCount
#check @SigmaProtocol.coordExtractOp
#check @SigmaProtocol.lintegral_cost_coordExtractOp_le
#check @SigmaProtocol.sub_div_le_prEvent_extracted_coordExtractOp
#check @OracleComp.coordForkOpT
#check @OracleComp.coordForkOp
#check @OracleComp.coordForkOpAt
#check @OracleComp.coordDraws
#check @OracleComp.collected
#check @CoordinateWise.altPool
#check @CoordinateWise.coordFamily
#check @OracleComp.transcripts
#check @ProbComp.drawUntil
#check @OracleComp.lintegral_cost_coordForkOpAt
example {ι S Resp : Type} [DecidableEq ι] [Fintype ι] [DecidableEq S] [Fintype S] :
    True := by
  trivial
#print axioms SigmaProtocol.lintegral_cost_coordExtractOp_le
