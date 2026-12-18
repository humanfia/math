import Submission.Lib.CliffordJetWindow.Arithmetic

namespace Submission.Lib.CliffordJetWindow
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

theorem pass16_4 : check (segment 16 4) := by decide +kernel
theorem pass16_5 : check (segment 16 5) := by decide +kernel
theorem pass16_6 : check (segment 16 6) := by decide +kernel
theorem pass16_7 : check (segment 16 7) := by decide +kernel

end Submission.Lib.CliffordJetWindow
