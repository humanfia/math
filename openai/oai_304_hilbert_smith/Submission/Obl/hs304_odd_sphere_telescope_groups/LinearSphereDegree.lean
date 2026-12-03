-- Public wrapper around `Smale.LinearSphereAction.homology_eq_sign_smul` of
-- `LeanPool.HopfProblem` (Recognition/Smale11.lean), imported with `import all`.
module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Recognition.Smale9
import all LeanPool.HopfProblem.Recognition.Smale11

/-!
# Integral homology action of linear isometries of spheres

A linear isometry of `ℝ^(n+2)` acts on the top integral homology of the unit sphere
by the sign of its determinant.
-/

open Mathoverflow1973

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

/-- The restriction of a linear isometry to the unit sphere. -/
@[expose] public def linearSphereMap {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
  ⟨fun z => ⟨L z, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact norm_eq_of_mem_sphere z⟩,
    (L.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem linearSphereMap_eq_sphereMap {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) :
    linearSphereMap L =
      Smale.LinearSphereAction.sphereMap L.toContinuousLinearEquiv.toContinuousLinearMap
        L.injective := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change L z = ‖L z‖⁻¹ • L z
  rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere z, inv_one, one_smul]

/-- A linear isometry acts on the top homology of the sphere by the sign of its
determinant. -/
public theorem linearSphereMap_homology {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) (k : ℕ)
    (a : SingularMayerVietoris.SingularHomology
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) (k + 1)) :
    SingularMayerVietoris.singularHomologyMap (linearSphereMap L) (k + 1) a =
      (SignType.sign L.toLinearEquiv.toLinearMap.det : ℤ) • a := by
  rw [linearSphereMap_eq_sphereMap]
  exact Smale.LinearSphereAction.homology_eq_sign_smul n L.toContinuousLinearEquiv k a

end Submission.Obl.hs304_odd_sphere_telescope_groups
