import Submission.Obl.br3_abc_own_frostman
import Submission.Obl.br3_weighted_abc_projection
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Main

namespace Submission.Obl.br3_ren_wang.SharpInputs

/-- The corrected own-Frostman ABC theorem and its weighted transfer
have both been accepted. -/
theorem actual_weighted_ABC :
    Submission.Obl.br3_rw_two_scale_projection_exclusion.WeightedABC :=
  Submission.br3_weighted_abc_projection Submission.br3_abc_own_frostman

end Submission.Obl.br3_ren_wang.SharpInputs
