import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Submission.Obl.iharm_barycentric_limit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic and linear terms average exactly at a fixed barycenter. -/
lemma average_paraboloid {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E)
    (x p : E) (r b : ℝ) (hθ : ∑ i, θ i = 1) (hy : ∑ i, θ i • y i = x) :
    (∑ i, θ i * (‖y i‖ ^ 2 / (2 * r) + inner ℝ p (y i - x) + b)) -
      (∑ i, θ i * ‖y i - x‖ ^ 2) / (2 * r) = b + ‖x‖ ^ 2 / (2 * r) := by
  have hmean : ∑ i, θ i • (y i - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ, hy,
      one_smul, sub_self]
  have hinner : ∑ i, θ i * inner ℝ p (y i - x) = 0 := by
    rw [show (∑ i, θ i * inner ℝ p (y i - x)) =
      inner ℝ p (∑ i, θ i • (y i - x)) by simp [inner_sum, real_inner_smul_right]]
    simp [hmean]
  have hcross : ∑ i, θ i * inner ℝ (y i) x = ‖x‖ ^ 2 := by
    rw [show (∑ i, θ i * inner ℝ (y i) x) =
      inner ℝ (∑ i, θ i • y i) x by simp [sum_inner, real_inner_smul_left]]
    simp [hy]
  have hvar : ∑ i, θ i * ‖y i - x‖ ^ 2 = (∑ i, θ i * ‖y i‖ ^ 2) - ‖x‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, mul_add, mul_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.sum_mul, hθ, one_mul]
    have hh : ∑ i, θ i * (2 * inner ℝ (y i) x) = 2 * ‖x‖ ^ 2 := by
      calc
        _ = 2 * ∑ i, θ i * inner ℝ (y i) x := by rw [Finset.mul_sum]; congr 1; funext i; ring
        _ = _ := by rw [hcross]
    rw [hh]
    ring
  simp_rw [mul_add, ← mul_div_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    hinner, ← Finset.sum_mul, hθ, one_mul, hvar]
  ring

/-- A global quadratic supporting majorant bounds every finite configuration. -/
lemma configuration_le_of_majorant {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E)
    (x p : E) (r b : ℝ) (f : E → ℝ) (hpos : ∀ i, 0 ≤ θ i)
    (hθ : ∑ i, θ i = 1) (hy : ∑ i, θ i • y i = x)
    (hmajor : ∀ w, f w - ‖w‖ ^ 2 / (2 * r) - inner ℝ p (w - x) ≤ b) :
    (∑ i, θ i * f (y i)) - (∑ i, θ i * ‖y i - x‖ ^ 2) / (2 * r) ≤
      b + ‖x‖ ^ 2 / (2 * r) := by
  calc
    _ ≤ (∑ i, θ i * (‖y i‖ ^ 2 / (2 * r) + inner ℝ p (y i - x) + b)) -
        (∑ i, θ i * ‖y i - x‖ ^ 2) / (2 * r) := by
      apply sub_le_sub_right
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hpos i)
      have := hmajor (y i)
      linarith
    _ = _ := average_paraboloid θ y x p r b hθ hy

end Submission.Obl.iharm_barycentric_limit
