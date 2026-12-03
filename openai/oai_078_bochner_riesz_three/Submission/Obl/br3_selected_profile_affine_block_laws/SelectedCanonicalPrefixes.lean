/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedCanonicalPrefixes.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 44781dd801917d7d1233f2296a05ba0caaf5b12e.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SelectedCanonicalPrefixes.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedPhysicalRefinements
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousFrameParents
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousJointPartitions
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockAdmissibility
import Submission.Obl.br3_selected_profile_affine_block_laws.CanonicalPrefixSurprise

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical FiniteApertureMesh

namespace SelectedMixedMeshProfile

variable {γ β m : ℝ} (A : SelectedMixedMeshProfile γ β m)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- Every canonical block prefix inherits the actual selected profile
increment, including its ORIGINAL sampled-surprise concentration. The
coarse frame and advanced label are retained on the same mesh law. -/
theorem canonical_prefix_homogeneity (hm : 0 ≤ m) {i v w h : ℝ}
    (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 ≤ h)
    (hgap : h ≤ w - v) (hgapm : h ≤ m * (w - v))
    (depth : Fin 4 → ℝ) (hdepth : ∀ j, depth j ∈ Icc (0 : ℝ) 1) :
    Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (fun l ω => (finiteGridTag (dataDepthGrid (A.limits.precisionAt l)
        (matchedApertureDepths m i v)
        (matchedPrefixData (A.limits.precisionAt l) m v (A.limits.timeAt l) (A.limits.normalAt l)
          (A.limits.VAt l ∘ A.limits.particleAt l) (A.limits.AAt l ∘ A.limits.particleAt l))) ω,
        finiteGridTag (matchedLabelGrid (A.limits.precisionAt l) m w
          (A.limits.timeAt l) (A.limits.normalAt l)) ω))
      (fun l => finiteGridTag (matchedCanonicalPrefix (A.limits.precisionAt l)
        ((A.limits.precisionAt l) ^ h) m i v w h (A.limits.timeAt l) (A.limits.normalAt l)
        (A.limits.VAt l ∘ A.limits.particleAt l) (A.limits.AAt l ∘ A.limits.particleAt l) id depth))
      (A.physical.profile (Fin.snoc (matchedBlockRefinedDepths m i v h depth) w) -
        A.physical.profile (Fin.snoc (matchedApertureDepths m i v) w)) := by
  let L := matchedApertureDepths m i v
  let L' := matchedBlockRefinedDepths m i v h depth
  have hadm := matchedApertureDepths_admissible (m := m) (i := i) hv
  have hadmW : matchedDepthAdmissible m L w :=
    ⟨hv.trans hvw, hadm.2.1.trans hvw,
      hadm.2.2.1.trans (mul_le_mul_of_nonneg_left hvw hm),
      hadm.2.2.2.1.trans hvw,
      hadm.2.2.2.2.trans (mul_le_mul_of_nonneg_left hvw hm)⟩
  have hadm' : matchedDepthAdmissible m L' w :=
    matchedBlockRefinedDepths_admissible hv hvw hh hgap hgapm depth hdepth
  have hL : ∀ j, L j ≤ L' j := fun j => le_add_of_nonneg_right (mul_nonneg hh (hdepth j).1)
  have Hfull := A.physical_refinement_homogeneity hm w L L' hadmW hadm' hL
  let fineData := fun l => finiteGridTag (dataDepthGrid (A.limits.precisionAt l) L'
    (matchedPrefixData (A.limits.precisionAt l) m w (A.limits.timeAt l) (A.limits.normalAt l)
      (A.limits.VAt l ∘ A.limits.particleAt l) (A.limits.AAt l ∘ A.limits.particleAt l)))
  have Hdata : Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (A.limits.physicalAt w L) fineData
      (A.physical.profile (Fin.snoc L' w) - A.physical.profile (Fin.snoc L w)) := by
    refine homogeneous_congr_joint_partitions _ _ _ _ _ _ (fun _ _ _ => Iff.rfl) ?_ Hfull
    intro l ω ω'
    dsimp only [DyadicShapeTimeLimits.physicalAt, physicalGridObservation, fineData]
    simp only [Prod.mk.injEq]
    tauto
  have Hold := homogeneous_original_frame_parent A.limits.precisionAt
    A.limits.precisionAt_pos A.limits.precisionAt_lt_one A.limits.precisionAt_tendsto
    (fun l => (A.limits.meshAt l).p) (fun l => (A.limits.meshAt l).nonneg)
    (fun l => (A.limits.meshAt l).prob) A.limits.particleAt A.limits.VAt A.limits.AAt
    A.limits.timeAt A.limits.normalAt hm hv hvw L hadm.2 fineData Hdata
  apply homogeneous_of_surprise_difference _ _ _ _ _ fineData
    (fun l => (A.limits.meshAt l).nonneg) (fun l => (A.limits.meshAt l).prob)
    A.limits.precisionAt_pos A.limits.precisionAt_lt_one Hold
  apply squeeze_zero
    (fun l => sum_nonneg fun ω _ => mul_nonneg ((A.limits.meshAt l).nonneg ω) (abs_nonneg _))
    (fun l => ?_)
    (show Tendsto (fun l => (4 * Real.log 7 + 4 * Real.log 1537) /
      Real.log (1 / A.limits.precisionAt l)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto
        A.limits.precisionAt_pos A.limits.precisionAt_tendsto))
  have hc := matchedBlock_prefix_surprise_difference_le (A.limits.meshAt l).p
    (A.limits.meshAt l).nonneg (A.limits.meshAt l).prob (A.limits.precisionAt_pos l)
    (A.limits.precisionAt_lt_one l) hm hi hv hvw hh
    (A.limits.timeAt l) (A.limits.normalAt l)
    (A.limits.VAt l ∘ A.limits.particleAt l) (A.limits.AAt l ∘ A.limits.particleAt l) id depth hdepth
  dsimp only at hc
  rw [matchedRecordedPrefix_all] at hc
  simpa only [Nat.cast_ofNat] using! hc

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
