-- Adapted from o046 x0136:371041e, Clifford__stripDescent/Checks/Part6.lean
import Submission.Obl.Clifford__trialRealBound.Checks.Part2

/-! # Integer tests for stages 35 through 40 -/
set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Packed
open Rounded Tensor Pack Compute

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem stage35 :
    productLoss g (v16*v178) v179 = some 105576251673453363289118095024325327770107453106504124705146647372130574520290074181238936869697224704 := by decide +kernel

theorem stage36 :
    g.mass v180 = 25117726491135046609599784051 := by decide +kernel

theorem stage37 :
    g.mass (calc86 - v86) = 446608223985900532506987157 := by decide +kernel

theorem stage38 :
    g.mass (calc103 - v103) = 448248498986951894781770210 := by decide +kernel

theorem stage39 :
    g.mass (calc112 - v112) = 451323382579477434578040368 := by decide +kernel

theorem stage40 :
    g.mass (calc143 - v143) = 433896142265974856767960137 := by decide +kernel

end Submission.Obl.Clifford__trialRealBound.Packed
