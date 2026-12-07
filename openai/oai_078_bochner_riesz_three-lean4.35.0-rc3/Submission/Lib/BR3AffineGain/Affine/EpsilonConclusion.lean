-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/EpsilonConclusion.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.Furstenberg
import Submission.Lib.BR3AffineGain.Affine.EpsilonRanges

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

/-- The accepted LOT bush proof, adapted in the owned Furstenberg modules,
supplies the exact input used by the affine normalization argument. -/
theorem set_bush_input : SetBushInput :=
  Submission.Lib.BR3AffineGain.Furstenberg.Bush.Global.wz_furstenberg_bush_line_count

/-- A fixed positive incidence gain for every point dimension at least one. -/
theorem dimension_gain_ge_one {s d : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hd : 1 ≤ d) :
    ∃ e : ℝ, 0 < e ∧ DimensionGain s d e :=
  dimension_gain_ge_one_of_bush set_bush_input hs hs1 hd

end Submission.Lib.BR3AffineGain.Affine.NormalChart
