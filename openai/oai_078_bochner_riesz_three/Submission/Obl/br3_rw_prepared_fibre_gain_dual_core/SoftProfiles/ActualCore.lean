/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/ActualCore.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.ActualPrimalRefinement
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CoreFromRefinement

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

/-- The literal prepared dual-core obligation, supplied entirely by the
frozen soft baseline and actual finite geometric constructions. -/
theorem actual_prepared_core : CorePreparedInput :=
  core_prepared_of_primal_refinement (fun _s _d _t hs hs1 hst htd hsd ht1 hσt hR hRdual =>
    actual_primal_refinement hs hs1 hst htd hsd ht1 hσt hR hRdual)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
