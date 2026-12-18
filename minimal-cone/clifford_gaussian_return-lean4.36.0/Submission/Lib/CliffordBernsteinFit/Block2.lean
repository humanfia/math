import Submission.Lib.CliffordBernsteinFit.Arithmetic

namespace Submission.Lib.CliffordBernsteinFit
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem block8 : chunk 80 10 := by decide +kernel
theorem block9 : chunk 90 10 := by decide +kernel
theorem block10 : chunk 100 10 := by decide +kernel
theorem block11 : chunk 110 10 := by decide +kernel

end Submission.Lib.CliffordBernsteinFit
