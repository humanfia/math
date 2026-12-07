/-
Adapted from this LOT tree, obligation o134, branch x0483, commit d842484f.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedPhysicalIncrementLimits.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedPhysicalRefinements

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology MeasureTheory PhysicalProfile
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical FiniteApertureMesh

namespace SelectedMixedMeshProfile

variable {γ β m : ℝ} (A : SelectedMixedMeshProfile γ β m)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- Physical refinement increments converge on the WHOLE selected mesh
process. The initially fixed homogeneous exponent was identified using
the physical profile subsequence, so no further precision selection is
needed here. -/
theorem physical_increment_tendsto (hm : 0 ≤ m) (w : ℝ) (L L' : Fin 4 → ℝ)
    (hadm : matchedDepthAdmissible m L w) (hadm' : matchedDepthAdmissible m L' w)
    (hL : ∀ j, L j ≤ L' j) :
    Tendsto (fun l =>
      (A.limits.meshAt l).physicalDepthProfile m (Fin.snoc L' w) -
        (A.limits.meshAt l).physicalDepthProfile m (Fin.snoc L w)) atTop
      (𝓝 (A.physical.profile (Fin.snoc L' w) - A.physical.profile (Fin.snoc L w))) := by
  have H := A.physical_refinement_homogeneity hm w L L' hadm hadm' hL
  have hmean := homogeneous_obs_condEnt_tendsto _ _ (fun l => (A.limits.meshAt l).nonneg) _ _ H
  have hfinite (l : ℕ) :
      (A.limits.meshAt l).physicalDepthProfile m (Fin.snoc L' w) -
        (A.limits.meshAt l).physicalDepthProfile m (Fin.snoc L w) =
      Obs.condEnt (A.limits.meshAt l).p (A.limits.physicalAt w L' l)
        (A.limits.physicalAt w L l) / Real.log (1 / A.limits.precisionAt l) := by
    have hh := matchedPhysicalProfile_refinement_entropy (A.limits.meshAt l).sampleMeasure
      (A.limits.particleAt l) (A.limits.VAt l) (A.limits.AAt l)
      (A.limits.precisionAt_pos l) (A.limits.precisionAt_lt_one l).le m w
      (A.limits.timeAt l) (A.limits.normalAt l) L L' hL
    simpa only [FiniteApertureMesh.physicalDepthProfile, FiniteApertureMesh.sampleMeasure,
      conditional_tableMeasure_eq_obs _ (A.limits.meshAt l).nonneg (A.limits.meshAt l).prob] using! hh
  simp only [obs_condEnt_canonical] at hmean hfinite
  exact hmean.congr (fun l => (hfinite l).symm)

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
