import Submission.Lib.CliffordJetWindow.Arithmetic

namespace Submission.Lib.CliffordJetWindow
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

theorem pass64_0 : check (segment 64 0) := by decide +kernel
theorem pass64_1 : check (segment 64 1) := by decide +kernel
theorem pass32_1 : check (segment 32 1) := by decide +kernel
theorem pass32_2 : check (segment 32 2) := by decide +kernel

end Submission.Lib.CliffordJetWindow
