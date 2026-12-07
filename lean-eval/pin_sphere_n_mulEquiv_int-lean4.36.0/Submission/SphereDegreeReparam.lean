import Submission.SphereDegreeNormalizeFormula

open scoped ContDiff

noncomputable section

namespace Submission.SphereDegreeReparam

open Submission.SphereDegreeIntegral
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- Pulling the sphere volume density back through a differentiable
reparametrization multiplies it by the determinant of the
reparametrization. -/
theorem mapDensity_comp
    (F : CubeAmbient m → Target m)
    (φ : CubeAmbient m → CubeAmbient m)
    (v : CubeAmbient m)
    (hF : DifferentiableAt ℝ F (φ v))
    (hφ : DifferentiableAt ℝ φ v) :
    mapDensity (F ∘ φ) v =
      (fderiv ℝ φ v).det * mapDensity F (φ v) := by
  have hcomp :=
    fderiv_comp (x := v) hF hφ
  unfold mapDensity mapPulledVolume
  rw [hcomp]
  simp only [
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let e : Module.Basis (Fin (m + 1)) ℝ (CubeAmbient m) :=
    Pi.basisFun ℝ (Fin (m + 1))
  let form :=
    ((SphereDegreeForm.volumeForm m (F (φ v))).compContinuousLinearMap
      (fderiv ℝ F (φ v))).toAlternatingMap
  have he (i : Fin (m + 1)) :
      e i = Pi.single i 1 := by
    ext j
    simp [e]
  change
    form (fun i => (fderiv ℝ φ v) (Pi.single i 1)) =
      (fderiv ℝ φ v).det * form (fun i => Pi.single i 1)
  simp_rw [← he]
  rw [form.eq_smul_basis_det e]
  have hdet :
      e.det (fun i => (fderiv ℝ φ v) (e i)) =
        (fderiv ℝ φ v).det := by
    change
      e.det ((fderiv ℝ φ v).toLinearMap ∘ e) =
        LinearMap.det (fderiv ℝ φ v).toLinearMap
    simpa only [Module.Basis.det_self, mul_one] using
      (Module.Basis.det_comp e (fderiv ℝ φ v).toLinearMap e)
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  rw [hdet, Module.Basis.det_self, mul_one]
  exact mul_comm _ _

end Submission.SphereDegreeReparam
