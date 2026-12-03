/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedBlockTestProfiles.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 63969d82f3d36565a66183fc0aecc938afa19460.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SelectedBlockTestProfiles.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshFiniteBlock
import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedCanonicalScalar
import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedBlockParameterProfiles
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPowerPrecision

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical FiniteApertureMesh

namespace SelectedMixedMeshProfile

variable {γ β m : ℝ} (A : SelectedMixedMeshProfile γ β m)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- Every coordinate test on the actual finite block law has its
physical-profile increment as homogeneous exponent, in block units. -/
theorem coordinate_block_test_homogeneity (hm : 0 ≤ m) {i v w h : ℝ}
    (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 < h)
    (hgap : h ≤ w - v) (hgapm : h ≤ m * (w - v))
    {N : ℕ} (hN : 0 < N) (j : Fin 4) (k : Fin (N + 1)) :
    Homogeneous (fun l => (A.limits.precisionAt l) ^ h) (fun l => (A.limits.meshAt l).p)
      (A.limits.blockTestParentAt i v w h (.inl (j, k)))
      (fun l => rawObservationCode (A.limits.blockTestChildAt i v w h (.inl (j, k)) l))
      ((A.physical.profile
          (Fin.snoc (matchedBlockRefinedDepths m i v h (Pi.single j (blockPrefixDepth N k))) w) -
        A.physical.profile (Fin.snoc (matchedApertureDepths m i v) w)) / h) := by
  have H := A.canonical_scalar_homogeneity hm hi hv hvw hh hgap hgapm
    (blockPrefixDepth_bounds hN k) j
  have Hρ := homogeneous_power_precision A.limits.precisionAt A.limits.precisionAt_pos
    (fun l => (A.limits.meshAt l).p) _ _ hh H
  refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ Hρ
  · intro l ω ω'
    exact (A.limits.blockTestParentAt_coordinate_partition hm hvw j k l ω ω').symm
  · intro l ω ω'
    simp only [DyadicShapeTimeLimits.blockScalarPrefixAt, rawObservationCode,
      finiteCoreCoordinateCode, Subtype.mk.injEq, A.limits.blockTestChildAt_coordinate]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
/-- Actual time parameter tests keep the initial scalar exponent and
its original conditional-entropy limit, with no later reselection. -/
theorem exists_time_block_test_profile (hm : 0 ≤ m) {i v w h : ℝ}
    (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 < h) (hgap : h ≤ w - v)
    {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) :
    ∃ α : ℝ,
      Homogeneous (fun l => (A.limits.precisionAt l) ^ h) (fun l => (A.limits.meshAt l).p)
        (A.limits.blockTestParentAt i v w h (.inr (0, k)))
        (fun l => rawObservationCode (A.limits.blockTestChildAt i v w h (.inr (0, k)) l)) (α / h) ∧
      Tendsto (fun l => Obs.condEnt (A.limits.meshAt l).p
        (A.limits.scalarBinAt false (v + h * blockPrefixDepth N k) l)
        (A.limits.physicalAt v (matchedApertureDepths m i v) l) /
          Real.log (1 / A.limits.precisionAt l)) atTop (𝓝 α) := by
  have ha := blockPrefixDepth_bounds hN k
  have hlow : v ≤ v + h * blockPrefixDepth N k := le_add_of_nonneg_right (mul_nonneg hh.le ha.1)
  have hupp : v + h * blockPrefixDepth N k ≤ w := by
    have := mul_le_mul_of_nonneg_left ha.2 hh.le
    linarith only [this, hgap]
  obtain ⟨α, H, hmean⟩ := A.exists_time_block_profile hm hvw (matchedApertureDepths m i v)
    (matchedApertureDepths_admissible hv) hlow hupp
  refine ⟨α, ?_, hmean⟩
  have Hρ := homogeneous_power_precision A.limits.precisionAt A.limits.precisionAt_pos
    (fun l => (A.limits.meshAt l).p) _ _ hh H
  refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ Hρ
  · intro l ω ω'
    exact (A.limits.blockTestParentAt_parameter_partition i v w h 0 k l ω ω').symm
  · intro l ω ω'
    simp only [rawObservationCode, finiteCoreCoordinateCode, Subtype.mk.injEq,
      A.limits.blockTestChildAt_time, show v + h * blockPrefixDepth N k - v = h * blockPrefixDepth N k by ring]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
/-- Signed normal parameter tests on the same original law inherit
precisely the corresponding independent original-normal exponent. -/
theorem exists_normal_block_test_profile (hm : 0 ≤ m) {i v w h : ℝ}
    (hv : 0 ≤ v) (hvw : v ≤ w) (hh : 0 < h) (hgapm : h ≤ m * (w - v))
    {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) :
    ∃ α : ℝ,
      Homogeneous (fun l => (A.limits.precisionAt l) ^ h) (fun l => (A.limits.meshAt l).p)
        (A.limits.blockTestParentAt i v w h (.inr (1, k)))
        (fun l => rawObservationCode (A.limits.blockTestChildAt i v w h (.inr (1, k)) l)) (α / h) ∧
      Tendsto (fun l => Obs.condEnt (A.limits.meshAt l).p
        (A.limits.scalarBinAt true (m * v + h * blockPrefixDepth N k) l)
        (A.limits.physicalAt v (matchedApertureDepths m i v) l) /
          Real.log (1 / A.limits.precisionAt l)) atTop (𝓝 α) := by
  have ha := blockPrefixDepth_bounds hN k
  have hlow : m * v ≤ m * v + h * blockPrefixDepth N k := le_add_of_nonneg_right (mul_nonneg hh.le ha.1)
  have hupp : m * v + h * blockPrefixDepth N k ≤ m * w := by
    have := mul_le_mul_of_nonneg_left ha.2 hh.le
    nlinarith only [this, hgapm]
  obtain ⟨α, H, hmean⟩ := A.exists_normal_block_profile hm hvw (matchedApertureDepths m i v)
    (matchedApertureDepths_admissible hv) hlow hupp
  refine ⟨α, ?_, hmean⟩
  have Hρ := homogeneous_power_precision A.limits.precisionAt A.limits.precisionAt_pos
    (fun l => (A.limits.meshAt l).p) _ _ hh H
  refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ Hρ
  · intro l ω ω'
    exact (A.limits.blockTestParentAt_parameter_partition i v w h 1 k l ω ω').symm
  · intro l ω ω'
    simp only [rawObservationCode, finiteCoreCoordinateCode, Subtype.mk.injEq,
      A.limits.blockTestChildAt_normal,
      show m * v + h * blockPrefixDepth N k - m * v = h * blockPrefixDepth N k by ring]

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
