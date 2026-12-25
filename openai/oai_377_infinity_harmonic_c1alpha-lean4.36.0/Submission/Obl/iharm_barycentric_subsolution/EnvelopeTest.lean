import Submission.Obl.iharm_barycentric_subsolution.LiftedTest

open Filter
open scoped Topology BigOperators ContDiff

namespace Submission.Obl.iharm_barycentric_subsolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- A supporting quadratic majorant bounds every finite configuration. -/
lemma configuration_le_of_support (θ : Fin n → ℝ) (hθ : ∑ i, θ i = 1)
    (hpos : ∀ i, 0 ≤ θ i) (Y : Fin n → E) (t b : ℝ) (p : E) (f : E × ℝ → ℝ)
    (hsupport : ∀ y : E, f (y, t) - ‖y‖ ^ 2 / (2 * t) -
      inner ℝ p (y - barycenter θ Y) ≤ b - ‖barycenter θ Y‖ ^ 2 / (2 * t)) :
    (∑ i, θ i * f (Y i, t)) - variance θ Y / (2 * t) ≤ b := by
  have hi : (∑ i, θ i * inner ℝ p (Y i - barycenter θ Y)) = 0 := by
    rw [show (∑ i, θ i * inner ℝ p (Y i - barycenter θ Y)) =
      inner ℝ p (∑ i, θ i • (Y i - barycenter θ Y)) by
        simp only [inner_sum, real_inner_smul_right]]
    rw [sum_weighted_offset θ hθ Y, inner_zero_right]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hsupport (Y i)) (hpos i))
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div,
    ← Finset.sum_mul, hθ, one_mul, hi, sub_zero] at hs
  dsimp [variance]
  rw [sub_div]
  linarith

end Submission.Obl.iharm_barycentric_subsolution
