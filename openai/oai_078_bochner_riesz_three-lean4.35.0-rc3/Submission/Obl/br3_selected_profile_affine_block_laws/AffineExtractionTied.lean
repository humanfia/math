import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionJointLower
import Submission.Obl.br3_selected_profile_affine_block_laws.TiedParameterSurprise
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPrecisionScale
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPowerPrecision
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockAdmissibility

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Topology Classical FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace DyadicShapeTimeLimits

variable {γ β : ℝ} {F : CriticalInput γ β 1} {S : CriticalDyadicMeshes F}
    (R : DyadicShapeTimeLimits S)

/-- The joint normalized block parameters observed on one exact dyadic
clock, with the original negative normal sign already included. -/
noncomputable abbrev blockJointDyadicAt (v w h a : ℝ) (l : ℕ) :=
  finiteGridTag (matchedLabelGrid ((R.precisionAt l) ^ h) 1 a
    (fun ω => matchedBlockParameterValues (R.precisionAt l) 1 v w
      (R.timeAt l) (R.normalAt l) ω 0)
    (fun ω => matchedBlockParameterValues (R.precisionAt l) 1 v w
      (R.timeAt l) (R.normalAt l) ω 1))

/-- Bounded two-way recovery transfers joint original-label homogeneity
onto the actual normalized block parameter prefixes. -/
theorem blockJointDyadic_homogeneous {i v w h a b α : ℝ}
    (hv : 0 ≤ v) (hh : 0 ≤ h) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hadvance : v + h ≤ w)
    (H : Homogeneous R.precisionAt (fun l => (R.meshAt l).p)
      (fun l ω => (R.physicalAt v (matchedApertureDepths 1 i v) l ω,
        R.originalLabelAt (v + h * a) l ω))
      (R.originalLabelAt (v + h * b)) α) :
    Homogeneous R.precisionAt (fun l => (R.meshAt l).p)
      (fun l ω => (R.physicalAt v (matchedApertureDepths 1 i v) l ω,
        R.blockJointDyadicAt v w h a l ω))
      (R.blockJointDyadicAt v w h b) α := by
  apply homogeneous_of_surprise_difference R.precisionAt (fun l => (R.meshAt l).p)
    _ _ _ _ (fun l => (R.meshAt l).nonneg) (fun l => (R.meshAt l).prob)
    R.precisionAt_pos R.precisionAt_lt_one H
  apply squeeze_zero
    (fun l => sum_nonneg fun ω _ => mul_nonneg ((R.meshAt l).nonneg ω) (abs_nonneg _))
    (fun l => ?_)
    (show Tendsto (fun l => (4 * (Real.log 7 + Real.log 49 + 2 * Real.log 3)) /
      Real.log (1 / R.precisionAt l)) atTop (𝓝 (0 : ℝ)) from
        tendsto_const_nhds.div_atTop
          (Submission.Lib.BR3DepthProfiles.log_precision_tendsto R.precisionAt_pos R.precisionAt_tendsto))
  have hbnd := tiedParameter_conditional_surprise_difference_le (R.meshAt l).p
    (R.meshAt l).nonneg (R.meshAt l).prob
    (R.physicalAt v (matchedApertureDepths 1 i v) l) (fun q => q.2.val)
    (R.timeAt l) (R.normalAt l) (R.precisionAt_pos l) (R.precisionAt_lt_one l)
    hv hh ha hb hab hadvance (fun _ => rfl)
  simpa only [blockJointDyadicAt, originalLabelAt] using! hbnd

end DyadicShapeTimeLimits

namespace MixedSelectedMeshProfile

variable {γ β : ℝ} (A : MixedSelectedMeshProfile γ β 1)

/-- The actual tied dyadic block child has a homogeneous center at
least the time-profile increment, in block precision units. -/
theorem exists_tied_dyadic_center_lower
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < 1 → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    {i v w h a b : ℝ} (hv : 0 < v) (hh : 0 < h)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) (hadvance : v + h ≤ w) (htop : v + h * a < 1) :
    ∃ α : ℝ, Homogeneous (fun l => (A.limits.precisionAt l) ^ h)
      (fun l => (A.limits.meshAt l).p)
      (fun l ω => (A.limits.physicalAt v (matchedApertureDepths 1 i v) l ω,
        A.limits.blockJointDyadicAt v w h a l ω))
      (A.limits.blockJointDyadicAt v w h b) α ∧
      (A.limits.time (v + h * b) - A.limits.time (v + h * a)) / h ≤ α := by
  have hva : v ≤ v + h * a := le_add_of_nonneg_right (mul_nonneg hh.le ha.1)
  have hab' : v + h * a ≤ v + h * b := add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hh.le)
  obtain ⟨α, H, hα⟩ := A.exists_joint_label_center_lower hγ hγ1 hβ (by norm_num)
    Hbase Hbelow (matchedApertureDepths 1 i v) (matchedApertureDepths_admissible hv.le)
    ⟨hv.trans_le hva, htop⟩ hva hab'
  have Hθ := A.limits.blockJointDyadic_homogeneous hv.le hh.le ha hb hab hadvance H
  exact ⟨α / h, homogeneous_power_precision A.limits.precisionAt A.limits.precisionAt_pos
    (fun l => (A.limits.meshAt l).p) _ _ hh Hθ,
    div_le_div_of_nonneg_right hα hh.le⟩

end MixedSelectedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
