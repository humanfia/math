import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling

open IntegerCertificateData
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The bounded initialization agrees with the original integer disks. -/
theorem initRows_disks (k : ℕ) (hk : k ≤ 15) :
    rowsDisks k (initRows k) = integerCompactDisks_0 k := by
  interval_cases k <;> funext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The bounded initialization agrees with the original integer endpoints. -/
theorem initRows_ends (k : ℕ) (hk : k ≤ 15) :
    rowsEnds k (initRows k) = integerCompactEndpoints_0 k := by
  interval_cases k <;> funext i j <;> fin_cases i <;> fin_cases j <;> rfl

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling
