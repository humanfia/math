import Submission.Lib.CliffordBernsteinFit.Arithmetic

namespace Submission.Lib.CliffordBernsteinFit
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem block12 : chunk 120 10 := by decide +kernel
theorem block13 : chunk 130 10 := by decide +kernel
theorem block14 : chunk 140 10 := by decide +kernel
theorem block15 : chunk 150 11 := by decide +kernel

end Submission.Lib.CliffordBernsteinFit
