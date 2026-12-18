-- Adapted from o046 x0136:371041e, Clifford__stripDescent/Checks/Part7.lean
import Submission.Obl.Clifford__trialRealBound.Checks.Part4

/-! # Integer tests for stages 41 through 41 -/
set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Packed
open Rounded Tensor Pack Compute

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem stage41 :
    calc178 = v178 ∧
    g.mass v178 = 4837444704396941511404329485037164708866788649381383841609403966795594858496 := by decide +kernel

end Submission.Obl.Clifford__trialRealBound.Packed
