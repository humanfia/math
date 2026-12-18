-- Adapted from o046 x0120 d084a4a, WeightBound/SwapTest.lean
import Submission.Obl.Clifford__trialWeight.WeightBound.Comparison

/-! ## The exact packed difference of the two approximants -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Submission.Obl.Clifford__trialWeight.Bezier
open Submission.Obl.Clifford__trialGrowth

theorem layout : Series.fits large (2^90) swapped := by decide +kernel

theorem surface_check : compareTest controls swapped := by
  unfold compareTest
  decide +kernel

end Submission.Obl.Clifford__trialWeight.Bezier
