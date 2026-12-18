import Submission.Lib.CliffordTrialSlope.Radial

open Submission.Lib.CliffordJetWindow (segment)
namespace Submission.Lib.CliffordTrialSlope.Slope
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

theorem row8 : test (segment 16 8) := by decide +kernel
theorem row9 : test (segment 16 9) := by decide +kernel
theorem row10 : test (segment 16 10) := by decide +kernel
theorem row11 : test (segment 16 11) := by decide +kernel

end Submission.Lib.CliffordTrialSlope.Slope
