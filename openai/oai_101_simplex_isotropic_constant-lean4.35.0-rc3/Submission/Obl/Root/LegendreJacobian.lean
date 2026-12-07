import Submission.Obl.Root.LegendreInverse

open Set
open scoped ContDiff Matrix MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.LegendreInverse

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- The derivative of the inverse is represented by the inverse Jacobian matrix. -/
theorem derivative_inverse_matrix {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : E ≃ₜ E) (he : ∀ x, gradient φ x = e x) (hg : Differentiable ℝ e.symm)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hD : ∀ x, fderiv ℝ (gradient φ) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) (y : E) :
    fderiv ℝ e.symm y = Matrix.toEuclideanCLM (𝕜 := ℝ) ((J (e.symm y))⁻¹) := by
  have hAB : Matrix.toEuclideanCLM (𝕜 := ℝ) (J (e.symm y)) * fderiv ℝ e.symm y = 1 := by
    have hh := derivative_inverse hφ e he hg y
    rw [hD] at hh
    convert! hh using 1
  have hBA : Matrix.toEuclideanCLM (𝕜 := ℝ) ((J (e.symm y))⁻¹) *
      Matrix.toEuclideanCLM (𝕜 := ℝ) (J (e.symm y)) = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hJ _).det_pos.ne'), map_one]
  calc
    fderiv ℝ e.symm y = 1 * fderiv ℝ e.symm y := (one_mul _).symm
    _ = (Matrix.toEuclideanCLM (𝕜 := ℝ) ((J (e.symm y))⁻¹) *
        Matrix.toEuclideanCLM (𝕜 := ℝ) (J (e.symm y))) * fderiv ℝ e.symm y := by rw [hBA]
    _ = Matrix.toEuclideanCLM (𝕜 := ℝ) ((J (e.symm y))⁻¹) := by rw [mul_assoc, hAB, mul_one]

/-- The inverse Jacobian represents the Hessian of the Legendre potential. -/
theorem quadratic_inverse_matrix {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : E ≃ₜ E) (he : ∀ x, gradient φ x = e x) (hg : ContDiff ℝ ∞ e.symm)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hD : ∀ x, fderiv ℝ (gradient φ) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) (y v : E) :
    v ⬝ᵥ ((J (e.symm y))⁻¹ *ᵥ v) =
      fderiv ℝ (fderiv ℝ (potential φ e)) y v v := by
  rw [hessian_inverse hφ e he hg, derivative_inverse_matrix hφ e he
    (hg.differentiable (by simp)) hJ hD, real_inner_comm, Matrix.inner_toEuclideanCLM]

/-- The Monge-Ampere identity reverses the two density potentials under inversion. -/
theorem logdet_inverse_matrix {φ U V : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : E ≃ₜ E) (he : ∀ x, gradient φ x = e x) (hg : ContDiff ℝ ∞ e.symm)
    {J : E → Mat}
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x) (y : E) :
    Real.log ((J (e.symm y))⁻¹).det = U (gradient (potential φ e) y) - V y := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv, hMA,
    gradient_potential (hφ.differentiable (by simp)) e he (hg.differentiable (by simp)),
    he, e.apply_symm_apply]
  ring

end Submission.Obl.Root.LegendreInverse
