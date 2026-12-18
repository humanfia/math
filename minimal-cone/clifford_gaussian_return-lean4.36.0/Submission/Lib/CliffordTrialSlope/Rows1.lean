import Submission.Lib.CliffordTrialSlope.Radial

open Submission.Lib.CliffordJetWindow (segment)
namespace Submission.Lib.CliffordTrialSlope.Slope
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

theorem row4 : test (segment 16 4) := by decide +kernel
theorem row5 : test (segment 16 5) := by decide +kernel
theorem row6 : test (segment 16 6) := by decide +kernel
theorem row7 : test (segment 16 7) := by decide +kernel

end Submission.Lib.CliffordTrialSlope.Slope
