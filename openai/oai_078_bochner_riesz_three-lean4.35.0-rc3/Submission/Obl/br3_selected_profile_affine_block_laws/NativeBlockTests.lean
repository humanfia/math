import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionGroups
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionParameters
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionTiedFloor
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Topology Classical FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

/-- A finite menu of homogeneous tests on the ORIGINAL selected mesh
laws. The mesh, coarse cell, pre-points, and normalized parameters are
fixed throughout the menu. -/
structure NativeBlockTests {γ β m : ℝ} (M : MixedSelectedMeshProfile γ β m)
    (n N : ℕ) (r : Fin 4 → Fin n) (A : Fin n → ℝ) (i v w h s σ η : ℝ) where
  groupCenter : Fin n → Fin (N + 1) → ℝ
  parameterCenter : Fin 2 → Fin (N + 1) → ℝ
  tiedCenter : Fin (N + 1) → Fin (N + 1) → ℝ
  group_homogeneous : ∀ j k,
    Homogeneous (fun l => (M.limits.precisionAt l) ^ h) (fun l => (M.limits.meshAt l).p)
      (M.limits.blockParentAt i v w)
      (fun l => finiteGridTag (subsetSelectedGrid ((M.limits.precisionAt l) ^ (h * blockPrefixDepth N k))
        (M.limits.blockDataAt i v w h l) (clockCoordinateGroup r j))) (groupCenter j k)
  parameter_homogeneous : ∀ j k,
    Homogeneous (fun l => (M.limits.precisionAt l) ^ h) (fun l => (M.limits.meshAt l).p)
      (M.limits.blockTestParentAt i v w h (.inr (j, k)))
      (fun l => rawObservationCode (M.limits.blockTestChildAt i v w h (.inr (j, k)) l))
      (parameterCenter j k)
  tied_homogeneous : r 1 = r 2 → ∀ k₀ k₁, k₀ ≤ k₁ →
    Homogeneous (fun l => (M.limits.precisionAt l) ^ h) (fun l => (M.limits.meshAt l).p)
      (fun l ω => (M.limits.physicalAt v (matchedApertureDepths m i v) l ω,
        M.limits.blockJointFloorAt v w h N k₀ l ω))
      (M.limits.blockJointFloorAt v w h N k₁) (tiedCenter k₀ k₁)
  group_close : ∀ j k, |groupCenter j k - A j * blockPrefixDepth N k| ≤ η
  parameter_lower : ∀ j k, (![s, σ] : Fin 2 → ℝ) j * blockPrefixDepth N k - η ≤ parameterCenter j k
  tied_lower : r 1 = r 2 → ∀ k₀ k₁, k₀ ≤ k₁ →
    s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀) - η ≤ tiedCenter k₀ k₁

end Submission.Obl.br3_selected_profile_affine_block_laws
