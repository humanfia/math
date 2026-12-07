/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/ActualHomogeneous.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.InteriorHomogeneous
import Submission.Obl.br3_rw_interior_pruned_spatial_collision

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs

/-- The interior collision source is now gate-accepted. -/
theorem actual_interior_input : InteriorFrozenInput :=
  Submission.br3_rw_interior_pruned_spatial_collision

/-- Every strict middle pair has a homogeneous improvement relative to
a global soft incidence baseline. All geometric and analytic inputs here
are actual accepted results. -/
theorem homogeneous_gain {γ s d : ℝ} (hγ : 0 < γ) (hsoft : SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2) :
    Submission.Lib.BR3TwoSided.FixedGain s d ((d + s) / 2 - γ) :=
  homogeneous_gain_of_interior_input actual_interior_input
    hγ hsoft hs hs1 hd hgap hγs

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs
