import Submission.Lib.BR3TwoSided.SlopeLaw

/-! Adapted from: here:o161
Original uniform-incidence slope collision statistic. -/

namespace Submission.Lib.BR3CellCollision

open Submission.Lib.BR3TwoSided
open scoped BigOperators

noncomputable def slopeCollision (h : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : ℝ :=
  ∑ k ∈ (P.biUnion T).image (slopeTag h), (incidenceLaw P m T (slopeTag h) k) ^ 2

end Submission.Lib.BR3CellCollision
