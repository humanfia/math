import Submission.Obl.k4_profile_adapted_degree_reduction.Defs
import Submission.Obl.k4_fixed_budget_quadratic_recovery.Numerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Filter

/-- The finite list, chart-slack and determinant conditions of the actual
plane-template width construction hold at all sufficiently large scales. -/
theorem eventually_template_power_margins (q : ℕ) {g τ α : ℝ}
    (hg : 0 < g) (hτ : 0 < τ) (hα : 0 ≤ α)
    (hατ : 2*α < τ) (hαg : 2*α < g) :
    ∀ᶠ N : ℝ in atTop,
      4 ≤ N^τ ∧ 4*N^α ≤ N^(2*g) ∧
      10*N^(2*α) ≤ N^τ ∧ (162*(q : ℝ))*N^(2*α) ≤ N^τ ∧
      5*N^(2*α) ≤ N^g := by
  have hα2g : α < 2*g := by linarith
  filter_upwards [
    Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le 4 hτ,
    Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le 4 hα2g,
    Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le 10 hατ,
    Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le
      (162*(q : ℝ)) hατ,
    Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le 5 hαg]
    with N h4 hK hsize hmult hdet
  exact ⟨by simpa only [Real.rpow_zero, mul_one] using h4, hK, hsize, hmult, hdet⟩

end Submission.Obl.k4_profile_adapted_degree_reduction
