import Mathlib

open Set

namespace Submission.Obl.iharm_step_drift_from_optimizers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cost of two equal time intervals through an arbitrary intermediate point. -/
lemma half_cost_ineq {eps : ℝ} (heps : 0 < eps) (x w q : E) :
    ‖w - x‖ ^ 2 / (4 * eps) ≤
      ‖w - (x + eps • q)‖ ^ 2 / (2 * eps) + eps / 2 * ‖q‖ ^ 2 := by
  have he : ‖w - (x + eps • q)‖ ^ 2 / (2 * eps) + eps / 2 * ‖q‖ ^ 2 -
      ‖w - x‖ ^ 2 / (4 * eps) = ‖(w - x) - (2 * eps) • q‖ ^ 2 / (4 * eps) := by
    rw [show w - (x + eps • q) = (w - x) - eps • q by abel]
    simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    <;> ring
  have hn : 0 ≤ ‖(w - x) - (2 * eps) • q‖ ^ 2 / (4 * eps) := by positivity
  linarith only [he, hn]

lemma twice_step_cost {eps : ℝ} (heps : 0 < eps) (x q : E) :
    ‖(x + (2 * eps) • q) - x‖ ^ 2 / (4 * eps) = eps * ‖q‖ ^ 2 := by
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  <;> ring

lemma half_step_cost {eps : ℝ} (heps : 0 < eps) (x q : E) :
    ‖(x + (2 * eps) • q) - (x + eps • q)‖ ^ 2 / (2 * eps) = eps / 2 * ‖q‖ ^ 2 := by
  rw [show (x + (2 * eps) • q) - (x + eps • q) = eps • q by module]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  <;> ring

/-- A full-step maximizer induces an exact half-step value. -/
lemma maximizing_half_step {f : E → ℝ} {eps : ℝ} (heps : 0 < eps) (x q : E)
    (hmax : ∀ w, f w - ‖w - x‖ ^ 2 / (4 * eps) ≤
      f (x + (2 * eps) • q) - ‖(x + (2 * eps) • q) - x‖ ^ 2 / (4 * eps)) :
    sSup (Set.range fun w => f w - ‖w - (x + eps • q)‖ ^ 2 / (2 * eps)) =
      f (x + (2 * eps) • q) - eps / 2 * ‖q‖ ^ 2 := by
  have hu (w : E) : f w - ‖w - (x + eps • q)‖ ^ 2 / (2 * eps) ≤
      f (x + (2 * eps) • q) - eps / 2 * ‖q‖ ^ 2 := by
    have hm := hmax w
    rw [twice_step_cost heps] at hm
    linarith only [hm, half_cost_ineq heps x w q]
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hu w)
  · have hbd : BddAbove (Set.range fun w => f w - ‖w - (x + eps • q)‖ ^ 2 / (2 * eps)) :=
      ⟨_, by rintro _ ⟨w, rfl⟩; exact hu w⟩
    have hl := le_csSup hbd (Set.mem_range_self (x + (2 * eps) • q))
    rwa [half_step_cost heps] at hl

/-- A full-step minimizer induces an exact half-step value. -/
lemma minimizing_half_step {f : E → ℝ} {eps : ℝ} (heps : 0 < eps) (x q : E)
    (hmin : ∀ w, f (x + (2 * eps) • q) +
      ‖(x + (2 * eps) • q) - x‖ ^ 2 / (4 * eps) ≤ f w + ‖w - x‖ ^ 2 / (4 * eps)) :
    sInf (Set.range fun w => f w + ‖w - (x + eps • q)‖ ^ 2 / (2 * eps)) =
      f (x + (2 * eps) • q) + eps / 2 * ‖q‖ ^ 2 := by
  have hl (w : E) : f (x + (2 * eps) • q) + eps / 2 * ‖q‖ ^ 2 ≤
      f w + ‖w - (x + eps • q)‖ ^ 2 / (2 * eps) := by
    have hm := hmin w
    rw [twice_step_cost heps] at hm
    linarith only [hm, half_cost_ineq heps x w q]
  apply le_antisymm
  · have hbd : BddBelow (Set.range fun w => f w + ‖w - (x + eps • q)‖ ^ 2 / (2 * eps)) :=
      ⟨_, by rintro _ ⟨w, rfl⟩; exact hl w⟩
    have hu := csInf_le hbd (Set.mem_range_self (x + (2 * eps) • q))
    rwa [half_step_cost heps] at hu
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hl w)

/-- Expansion of the cost of a competitor viewed from the opposite step. -/
lemma competitor_cost {eps : ℝ} (heps : 0 < eps) (q h : E) :
    ‖h + eps • q‖ ^ 2 / (2 * eps) =
      eps / 2 * ‖q‖ ^ 2 + inner ℝ q h + ‖h‖ ^ 2 / (2 * eps) := by
  simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_comm h q]
  field_simp
  <;> ring

end Submission.Obl.iharm_step_drift_from_optimizers
