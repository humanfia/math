import Mathlib

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

/-- A family of quadratic graph shapes for one quadratic test and a quartic
potential. This identity records why a tiny hidden quadratic coefficient
must have its own alternative in an intercept-rigidity argument. -/
theorem quadratic_graph_family_residual (a H k c z : ℝ) :
    a*(k*H*z+c)^2+(k*H*z+c)-H*z-a*H^2*z^2 =
      a*H^2*(k^2-1)*z^2+H*(k+2*a*k*c-1)*z+a*c^2+c := by
  ring

theorem quadratic_graph_family_residual_difference (a H k c z z₀ : ℝ)
    (hk : (1+2*a*c)*k = 1) :
    (a*(k*H*z+c)^2+(k*H*z+c)-H*z-a*H^2*z^2)-
      (a*(k*H*z₀+c)^2+(k*H*z₀+c)-H*z₀-a*H^2*z₀^2) =
      a*H^2*(k^2-1)*(z^2-z₀^2) := by
  rw [quadratic_graph_family_residual, quadratic_graph_family_residual]
  linear_combination H*(z-z₀)*hk

end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
