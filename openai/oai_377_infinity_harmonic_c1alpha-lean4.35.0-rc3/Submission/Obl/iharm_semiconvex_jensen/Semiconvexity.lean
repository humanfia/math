import Mathlib

namespace Submission.Obl.iharm_semiconvex_jensen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma semiconvex_constant_mono {f : E → ℝ} {s : Set E} {K L : ℝ} (hKL : K ≤ L)
    (hc : ConvexOn ℝ s (fun x => f x+K/2*‖x‖^2)) :
    ConvexOn ℝ s (fun x => f x+L/2*‖x‖^2) := by
  have hnorm : ConvexOn ℝ s (fun x : E => ‖x‖^2) :=
    (convexOn_norm hc.1).pow (fun x _ => norm_nonneg x) 2
  have hmore := hnorm.smul (by linarith : (0:ℝ) ≤ (L-K)/2)
  convert hc.add hmore using 1
  ext x
  simp only [Pi.add_apply, smul_eq_mul]
  ring

end Submission.Obl.iharm_semiconvex_jensen
