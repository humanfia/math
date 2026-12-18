import Submission.Lib.CliffordTrialSlope.Radial

open Submission.Lib.CliffordJetWindow (segment)
namespace Submission.Lib.CliffordTrialSlope.Slope
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

theorem row0 : test (segment 16 0) := by decide +kernel
theorem row1 : test (segment 16 1) := by decide +kernel
theorem row2 : test (segment 16 2) := by decide +kernel
theorem row3 : test (segment 16 3) := by decide +kernel

end Submission.Lib.CliffordTrialSlope.Slope
