import Submission.Lib.CliffordBernsteinFit.Arithmetic

namespace Submission.Lib.CliffordBernsteinFit
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem block4 : chunk 40 10 := by decide +kernel
theorem block5 : chunk 50 10 := by decide +kernel
theorem block6 : chunk 60 10 := by decide +kernel
theorem block7 : chunk 70 10 := by decide +kernel

end Submission.Lib.CliffordBernsteinFit
