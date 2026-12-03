/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedBlockParameterProfiles.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 63969d82f3d36565a66183fc0aecc938afa19460.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SelectedBlockParameterProfiles.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedScalarHomogeneity
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshBlockObservations
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousBlockParameters

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical FiniteApertureMesh

namespace SelectedMixedMeshProfile

variable {γ β m : ℝ} (A : SelectedMixedMeshProfile γ β m)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
/-- Actual time-parameter prefixes inherit the initial independent
time-child exponent over the original coarse physical parent. -/
theorem exists_time_block_profile (hm : 0 ≤ m) {v w d : ℝ} (hvw : v ≤ w)
    (L : Fin 4 → ℝ) (hadm : matchedDepthAdmissible m L v) (hvd : v ≤ d) (hdw : d ≤ w) :
    ∃ α : ℝ,
      Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
        (A.limits.physicalAt v L)
        (fun l => rawObservationCode (fun ω =>
          (⌊A.limits.blockTimeParameterAt v w l ω / (A.limits.precisionAt l) ^ (d - v)⌋ : ℤ))) α ∧
      Tendsto (fun l => Obs.condEnt (A.limits.meshAt l).p
        (A.limits.scalarBinAt false d l) (A.limits.physicalAt v L l) /
          Real.log (1 / A.limits.precisionAt l)) atTop (𝓝 α) := by
  obtain ⟨α, Hsource, hmean⟩ := A.scalar_prefix_homogeneity hm false v L hadm d
  let origin (l : ℕ) (q : PhysicalGridAlphabet (A.limits.precisionAt l) m v L
      (A.limits.timeAt l) (A.limits.normalAt l) (A.limits.particleAt l)
      (A.limits.VAt l) (A.limits.AAt l)) : ℝ := matchedLabelTime (A.limits.precisionAt l) v q.2.val
  have horigin (l : ℕ) (ω : (A.limits.meshAt l).Ω) : origin l (A.limits.physicalAt v L l ω) =
      scalarDepthRepresentative (A.limits.precisionAt l) v (A.limits.timeAt l ω) := rfl
  have hrelation (l : ℕ) (ω : (A.limits.meshAt l).Ω) :
      A.limits.blockTimeParameterAt v w l ω =
        (1 : ℝ) * (scalarDepthRepresentative (A.limits.precisionAt l) w (A.limits.timeAt l ω) -
          origin l (A.limits.physicalAt v L l ω)) / (4 * (A.limits.precisionAt l) ^ v) := by
    rw [horigin]
    simp only [DyadicShapeTimeLimits.blockTimeParameterAt, matchedPrefixTimeStep, matchedLabelTime_grid,
      scalarDepthRepresentative_nested (A.limits.precisionAt_pos l) (A.limits.precisionAt_lt_one l).le hvw,
      one_mul]
  refine ⟨α, ?_, hmean⟩
  exact homogeneous_block_parameter A.limits.precisionAt A.limits.precisionAt_pos
    A.limits.precisionAt_lt_one A.limits.precisionAt_tendsto
    (fun l => (A.limits.meshAt l).p) (fun l => (A.limits.meshAt l).nonneg)
    (fun l => (A.limits.meshAt l).prob) (A.limits.physicalAt v L) A.limits.timeAt
    (A.limits.blockTimeParameterAt v w) origin (a := v) (b := w) (d := d) (σ := 1)
    (hadm.1.trans hvd) hdw (by norm_num) hrelation Hsource

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
/-- The signed original normal increment has the same selected
normal-child exponent. Its original coarse parent remains observed. -/
theorem exists_normal_block_profile (hm : 0 ≤ m) {v w d : ℝ} (hvw : v ≤ w)
    (L : Fin 4 → ℝ) (hadm : matchedDepthAdmissible m L v) (hvd : m * v ≤ d) (hdw : d ≤ m * w) :
    ∃ α : ℝ,
      Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
        (A.limits.physicalAt v L)
        (fun l => rawObservationCode (fun ω =>
          (⌊A.limits.blockNormalParameterAt v w l ω / (A.limits.precisionAt l) ^ (d - m * v)⌋ : ℤ))) α ∧
      Tendsto (fun l => Obs.condEnt (A.limits.meshAt l).p
        (A.limits.scalarBinAt true d l) (A.limits.physicalAt v L l) /
          Real.log (1 / A.limits.precisionAt l)) atTop (𝓝 α) := by
  obtain ⟨α, Hsource, hmean⟩ := A.scalar_prefix_homogeneity hm true v L hadm d
  let origin (l : ℕ) (q : PhysicalGridAlphabet (A.limits.precisionAt l) m v L
      (A.limits.timeAt l) (A.limits.normalAt l) (A.limits.particleAt l)
      (A.limits.VAt l) (A.limits.AAt l)) : ℝ := matchedLabelSlope (A.limits.precisionAt l) m v q.2.val
  have horigin (l : ℕ) (ω : (A.limits.meshAt l).Ω) : origin l (A.limits.physicalAt v L l ω) =
      scalarDepthRepresentative (A.limits.precisionAt l) (m * v) (A.limits.normalAt l ω) := rfl
  have hrelation (l : ℕ) (ω : (A.limits.meshAt l).Ω) :
      A.limits.blockNormalParameterAt v w l ω =
        (-1 : ℝ) * (scalarDepthRepresentative (A.limits.precisionAt l) (m * w) (A.limits.normalAt l ω) -
          origin l (A.limits.physicalAt v L l ω)) / (4 * (A.limits.precisionAt l) ^ (m * v)) := by
    rw [horigin]
    simp only [DyadicShapeTimeLimits.blockNormalParameterAt, matchedPrefixSlopeStep, matchedLabelSlope_grid,
      scalarDepthRepresentative_nested (A.limits.precisionAt_pos l) (A.limits.precisionAt_lt_one l).le
        (mul_le_mul_of_nonneg_left hvw hm)]
    ring
  refine ⟨α, ?_, hmean⟩
  exact homogeneous_block_parameter A.limits.precisionAt A.limits.precisionAt_pos
    A.limits.precisionAt_lt_one A.limits.precisionAt_tendsto
    (fun l => (A.limits.meshAt l).p) (fun l => (A.limits.meshAt l).nonneg)
    (fun l => (A.limits.meshAt l).prob) (A.limits.physicalAt v L) A.limits.normalAt
    (A.limits.blockNormalParameterAt v w) origin (a := m * v) (b := m * w) (d := d) (σ := -1)
    ((mul_nonneg hm hadm.1).trans hvd) hdw (by norm_num) hrelation Hsource

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
