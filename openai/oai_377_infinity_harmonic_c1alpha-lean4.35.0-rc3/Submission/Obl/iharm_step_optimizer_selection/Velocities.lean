import Mathlib

namespace Submission.Obl.iharm_step_optimizer_selection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem forward_endpoint {r : ℝ} (hr : 0 < r) (x y : E) :
    x + r • (r⁻¹ • (y - x)) = y := by
  simp [smul_smul, hr.ne']

theorem backward_endpoint {r : ℝ} (hr : 0 < r) (x y : E) :
    x - r • (r⁻¹ • (x - y)) = y := by
  simp [smul_smul, hr.ne']

theorem velocity_norm {r : ℝ} (hr : 0 < r) (d : E) :
    r * ‖r⁻¹ • d‖ = ‖d‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  field_simp

theorem velocity_cost {r : ℝ} (hr : 0 < r) (d : E) :
    r * ‖r⁻¹ • d‖ ^ 2 / 2 = ‖d‖ ^ 2 / (2 * r) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  field_simp

end Submission.Obl.iharm_step_optimizer_selection
