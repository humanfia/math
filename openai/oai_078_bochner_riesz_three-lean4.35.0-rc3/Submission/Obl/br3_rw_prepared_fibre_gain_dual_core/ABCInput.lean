/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/ABCInput.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_abc_own_frostman
import Submission.Obl.br3_weighted_abc_projection
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Main

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs

/-- The corrected own-Frostman ABC theorem and its weighted transfer
have both been accepted. -/
theorem actual_weighted_ABC :
    Submission.Obl.br3_rw_two_scale_projection_exclusion.WeightedABC :=
  Submission.br3_weighted_abc_projection Submission.br3_abc_own_frostman

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs
