import Submission.Lib.CliffordJetWindow.Arithmetic

namespace Submission.Lib.CliffordJetWindow
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

theorem pass8_4 : check (segment 8 4) := by decide +kernel
theorem pass8_5 : check (segment 8 5) := by decide +kernel
theorem pass8_6 : check (segment 8 6) := by decide +kernel
theorem pass8_7 : check (segment 8 7) := by decide +kernel

end Submission.Lib.CliffordJetWindow
