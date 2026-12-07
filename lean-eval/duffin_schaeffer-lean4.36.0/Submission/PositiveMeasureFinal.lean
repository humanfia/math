import Submission.BlockSecondMoment
import Submission.LargeRadius

open Filter MeasureTheory

open scoped Topology

namespace Submission.PositiveMeasureFinal

theorem volume_addWellApproximable_pos {ε : ℕ → ℝ}
    (hε : ∀ q, 0 ≤ ε q) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hdiverges : ¬Summable fun q : ℕ => q.totient * ε q) :
    0 < volume (addWellApproximable UnitAddCircle ε) := by
  exact PositiveMeasure.volume_addWellApproximable_pos_of_split hε hdiverges
    (LargeRadius.volume_addWellApproximable_largeRadius_pos hε hε_zero)
    (BlockSecondMoment.smallRadius_hasUniformBlockSecondMoment hε)

end Submission.PositiveMeasureFinal
