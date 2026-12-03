-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/PointPush.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.ConstantCohomology
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush

-- Reuse the proof accepted for child o203 by offer g00525.
namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

export Submission.Obl.hs304_local_dual_stalk_costalk_zero
  (singletonLocallyConstantEquiv
    singletonPushSectionIso
    singletonConstantPushIso
    singletonDerivedConstantPushIso
    pointPushPointSubsingleton
    pointPushPointCompact
    pointPushTestT2
    pointDerivedConstantSkyscraperIso)

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
