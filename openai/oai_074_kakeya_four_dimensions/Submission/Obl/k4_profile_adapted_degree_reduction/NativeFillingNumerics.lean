import Mathlib

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- Exact cancellation of the OLD block length in native MK filling. The
cell time cap is h*mesh, and duration efficiency uses the SAME old h. -/
theorem native_filling_cancel_time {M h eff V mesh β cells A : ℝ}
    (hM : 0 < M) (heff : 0 ≤ eff) (hV : 0 ≤ V) (hh : 0 ≤ h)
    (hcells : 0 ≤ cells) (hmesh : 0 ≤ mesh) (hprior : eff*h*V ≤ M)
    (hbudget : β*M^3 ≤ cells*A^2*(h*mesh)^3*V^3) :
    β*eff^3 ≤ cells*A^2*mesh^3 := by
  have hprior3 := pow_le_pow_left₀ (by positivity : 0 ≤ eff*h*V) hprior 3
  have hupper : (cells*A^2*(h*mesh)^3*V^3)*eff^3 ≤ cells*A^2*mesh^3*M^3 := by
    calc
      _ = (cells*A^2*mesh^3)*(eff*h*V)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprior3 (by positivity)
  have hh' := (mul_le_mul_of_nonneg_right hbudget (pow_nonneg heff 3)).trans hupper
  apply (mul_le_mul_iff_right₀ (pow_pos hM 3)).mp
  convert hh' using 1 <;> ring

end Submission.Obl.k4_profile_adapted_degree_reduction
