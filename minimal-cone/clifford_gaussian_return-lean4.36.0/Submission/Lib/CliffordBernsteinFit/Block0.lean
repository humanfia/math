import Submission.Lib.CliffordBernsteinFit.Arithmetic

namespace Submission.Lib.CliffordBernsteinFit
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem block0 : chunk 0 10 := by decide +kernel
theorem block1 : chunk 10 10 := by decide +kernel
theorem block2 : chunk 20 10 := by decide +kernel
theorem block3 : chunk 30 10 := by decide +kernel

end Submission.Lib.CliffordBernsteinFit
