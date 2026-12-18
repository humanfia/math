import Submission.Lib.CliffordTrialSlope.Radial

open Submission.Lib.CliffordJetWindow (segment)
namespace Submission.Lib.CliffordTrialSlope.Slope
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

theorem row12 : test (segment 16 12) := by decide +kernel
theorem row13 : test (segment 16 13) := by decide +kernel
theorem row14 : test (segment 16 14) := by decide +kernel
theorem row15 : test (segment 16 15) := by decide +kernel

end Submission.Lib.CliffordTrialSlope.Slope
