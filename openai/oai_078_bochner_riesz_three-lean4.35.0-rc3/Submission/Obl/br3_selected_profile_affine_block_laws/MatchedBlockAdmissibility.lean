/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockAdmissibility.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 44781dd801917d7d1233f2296a05ba0caaf5b12e.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedBlockAdmissibility.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockProfileIncrement
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshPhysicalObstacle

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Set

/-- A label advance paying both shear gaps makes every unit-cube data
refinement admissible, including singleton and grouped refinements. -/
theorem matchedDepthAdmissible_refinement {m v w h : ℝ} {L : Fin 4 → ℝ}
    (hadm : matchedDepthAdmissible m L v) (hvw : v ≤ w) (hh : 0 ≤ h)
    (hgap : h ≤ w - v) (hgapm : h ≤ m * (w - v))
    (depth : Fin 4 → ℝ) (hdepth : ∀ j, depth j ∈ Icc (0 : ℝ) 1) :
    matchedDepthAdmissible m (fun j => L j + h * depth j) w := by
  have hb (j : Fin 4) : 0 ≤ h * depth j ∧ h * depth j ≤ h :=
    ⟨mul_nonneg hh (hdepth j).1, by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left (hdepth j).2 hh)⟩
  refine ⟨hadm.1.trans hvw, ?_, ?_, ?_, ?_⟩
  · dsimp only
    linarith only [hadm.2.1, (hb 1).2, (hb 0).1, hgap]
  · dsimp only
    nlinarith only [hadm.2.2.1, (hb 2).2, (hb 0).1, hgapm]
  · dsimp only
    linarith only [hadm.2.2.2.1, (hb 3).2, (hb 2).1, hgap]
  · dsimp only
    nlinarith only [hadm.2.2.2.2, (hb 3).2, (hb 1).1, hgapm]

theorem matchedApertureDepths_admissible {m i v : ℝ} (hv : 0 ≤ v) :
    matchedDepthAdmissible m (matchedApertureDepths m i v) v := by
  have hh := matchedAperturePoint_mem_domain (m := m) (i := i) hv
  simpa only [matchedProfileDomain, Set.mem_setOf_eq, matchedAperturePoint, depthTimeSplit_snoc] using hh

theorem matchedBlockRefinedDepths_admissible {m i v w h : ℝ}
    (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 ≤ h)
    (hgap : h ≤ w - v) (hgapm : h ≤ m * (w - v))
    (depth : Fin 4 → ℝ) (hdepth : ∀ j, depth j ∈ Icc (0 : ℝ) 1) :
    matchedDepthAdmissible m (matchedBlockRefinedDepths m i v h depth) w :=
  matchedDepthAdmissible_refinement (matchedApertureDepths_admissible hv)
    hvw hh hgap hgapm depth hdepth

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
