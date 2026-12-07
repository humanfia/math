import Mathlib

open Set
open scoped NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.HessianGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative of the gradient represents the second derivative by the inner product. -/
theorem inner_derivative {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x u v : E) :
    inner ℝ (fderiv ℝ (gradient f) x u) v = fderiv ℝ (fderiv ℝ f) x u v := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have he := ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
    (hd x).hasFDerivAt).fderiv
  have hval := congrArg (fun A : E →L[ℝ] E => inner ℝ (A u) v) he
  convert! hval using 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  convert! (congrArg (fun A : E →L[ℝ] ℝ => A v)
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ (fderiv ℝ f) x u))).symm using 1

/-- A C2 potential has a symmetric derivative of its gradient. -/
theorem symmetric_derivative {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (gradient f) x).IsSymmetric := by
  intro u v
  change inner ℝ (fderiv ℝ (gradient f) x u) v = inner ℝ u (fderiv ℝ (gradient f) x v)
  rw [inner_derivative hf, real_inner_comm (fderiv ℝ (gradient f) x v) u, inner_derivative hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) u v

/-- Uniform positive quadratic Hessian bounds imply the corresponding gradient Lipschitz bound. -/
theorem lipschitz_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) {L : ℝ≥0}
    (hlo : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    (hhi : ∀ x v, fderiv ℝ (fderiv ℝ f) x v v ≤ (L : ℝ) * ‖v‖ ^ 2) :
    LipschitzWith L (gradient f) := by
  have hgc : ContDiff ℝ 1 (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by norm_num))
  apply lipschitzWith_of_nnnorm_fderiv_le (hgc.differentiable one_ne_zero)
  intro x
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ (gradient f) x‖ ≤ (L : ℝ)
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient (fderiv ℝ (gradient f) x) (symmetric_derivative hf x)]
  apply ciSup_le
  intro v
  change |inner ℝ (fderiv ℝ (gradient f) x v) v / ‖v‖ ^ 2| ≤ (L : ℝ)
  rw [inner_derivative hf, abs_of_nonneg (div_nonneg (hlo x v) (sq_nonneg _))]
  by_cases hv : v = 0
  · simp [hv]
  · exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))).mpr (hhi x v)

/-- A global Lipschitz bound controls linear growth of a gradient. -/
theorem norm_gradient_le {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L (gradient f)) (x : E) :
    ‖gradient f x‖ ≤ (L : ℝ) * ‖x‖ + ‖gradient f 0‖ := by
  calc
    ‖gradient f x‖ ≤ ‖gradient f x - gradient f 0‖ + ‖gradient f 0‖ := by
      simpa only [add_comm] using norm_le_insert' (gradient f x) (gradient f 0)
    _ ≤ (L : ℝ) * ‖x‖ + ‖gradient f 0‖ := by
      gcongr
      simpa only [dist_eq_norm, sub_zero] using hf.dist_le_mul x 0

end Submission.Obl.Root.HessianGradient
