-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/InjectiveDetection.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.InjectiveDetection

-- Reuse the proof accepted for child o203 by offer g00525.
namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

export Submission.Obl.hs304_local_dual_stalk_costalk_zero
  (homology_to_injective_lifts
    nullhomotopy_to_injective_single_of_homologyMap_zero
    exactAt_nullhomotopy_to_injective_single
    derived_to_single_zero_of_homology_hom_zero
    derived_to_single_zero_of_homology_zero
    derived_homology_to_injective_zero
    plus_homology_to_injective_zero
    plus_to_single_subsingleton_of_homology_zero
    plus_hom_subsingleton_iff_cohomology_hom_zero
    plus_cohomology_zero_iff_hom_subsingleton)

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
