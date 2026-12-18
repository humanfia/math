import Submission.Lib.CliffordJetWindow.Arithmetic

namespace Submission.Lib.CliffordJetWindow
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

theorem pass32_3 : check (segment 32 3) := by decide +kernel
theorem pass32_4 : check (segment 32 4) := by decide +kernel
theorem pass32_5 : check (segment 32 5) := by decide +kernel
theorem pass16_3 : check (segment 16 3) := by decide +kernel

end Submission.Lib.CliffordJetWindow
