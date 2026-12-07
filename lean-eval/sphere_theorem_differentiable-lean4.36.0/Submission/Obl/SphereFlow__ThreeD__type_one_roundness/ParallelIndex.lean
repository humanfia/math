import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartSecondVariation

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplying a parallel vector by a scalar leaves only the scalar derivative
in its covariant derivative. -/
theorem scalar_parallel_covariant_derivative
    (Γ : F →L[ℝ] F →L[ℝ] F) (T e e' : F) (f f' : ℝ)
    (he : e' = -Γ T e) :
    f' • e + f • e' + Γ T (f • e) = f' • e := by
  rw [he, map_smul]
  module

/-- The index density of a scalar multiple of a parallel unit vector is the
scalar energy density minus its sectional curvature term. -/
theorem indexDensity_scalar_parallel
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {Γ : F → F →L[ℝ] F →L[ℝ] F}
    {y T e e' : ℝ → F} {φ φ' : ℝ → ℝ} {t : ℝ}
    (he : e' t = -Γ (y t) (T t) (e t))
    (hunit : G (y t) (e t) (e t) = 1) :
    indexDensity G Γ y T (fun s => φ s • e s)
      (fun s => φ' s • e s + φ s • e' s) t =
      φ' t ^ 2 - φ t ^ 2 *
        G (y t) (coordinateCurvature (Γ (y t)) (fderiv ℝ Γ (y t)) (e t) (T t) (T t)) (e t) := by
  unfold indexDensity
  dsimp only
  rw [scalar_parallel_covariant_derivative _ _ _ _ _ _ he]
  simp only [coordinateCurvature, map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply, smul_eq_mul, hunit]
  ring

/-- A sectional lower bound gives the scalar comparison for a normal parallel
variation, with no positivity condition on the scalar test function. -/
theorem indexDensity_scalar_parallel_le
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {Γ : F → F →L[ℝ] F →L[ℝ] F}
    {y T e e' : ℝ → F} {φ φ' : ℝ → ℝ} {t k : ℝ}
    (he : e' t = -Γ (y t) (T t) (e t))
    (hunit : G (y t) (e t) (e t) = 1)
    (hcurv : k ≤ G (y t)
      (coordinateCurvature (Γ (y t)) (fderiv ℝ Γ (y t)) (e t) (T t) (T t)) (e t)) :
    indexDensity G Γ y T (fun s => φ s • e s)
      (fun s => φ' s • e s + φ s • e' s) t ≤ φ' t ^ 2 - k * φ t ^ 2 := by
  rw [indexDensity_scalar_parallel he hunit]
  nlinarith [mul_le_mul_of_nonneg_left hcurv (sq_nonneg (φ t))]

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
