import Submission.Obl.iharm_barycentric_regular.LogGrowth
import Submission.Obl.iharm_barycentric_regular.AffineMajorant

open Set

namespace Submission.Obl.iharm_propagation_step_certificate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global affine upper supports imply concavity. -/
lemma concaveOn_of_upper_supports {f : E → ℝ}
    (hf : ∀ x, ∃ p : E, ∀ y, f y ≤ f x + inner ℝ p (y - x)) :
    ConcaveOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨p, hp⟩ := hf (a • x + b • y)
  have hx := mul_le_mul_of_nonneg_left (hp x) ha
  have hy := mul_le_mul_of_nonneg_left (hp y) hb
  have hi : a * inner ℝ p (x - (a • x + b • y)) +
      b * inner ℝ p (y - (a • x + b • y)) = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right]
    have he : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
      calc
        _ = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
        _ = 0 := by rw [hab, one_smul, sub_self]
    rw [he, inner_zero_right]
  simp only [smul_eq_mul]
  have hsum : a * f (a • x + b • y) + b * f (a • x + b • y) = f (a • x + b • y) := by
    rw [← add_mul, hab, one_mul]
  linarith only [hx, hy, hi, hsum]

open Submission.Obl.iharm_barycentric_regular

/-- The barycentric envelope inherits the sharp support of each attaining configuration. -/
lemma barycentric_upper_support {f : E → ℝ} {s : ℝ} {x p : E}
    (hx : ∀ w, f w - ‖w‖ ^ 2 / (2 * s) - inner ℝ p (w - x) ≤
      barycentricEnvelope s f x - ‖x‖ ^ 2 / (2 * s)) :
    ∀ y, barycentricEnvelope s f y - ‖y‖ ^ 2 / (2 * s) ≤
      barycentricEnvelope s f x - ‖x‖ ^ 2 / (2 * s) + inner ℝ p (y - x) := by
  intro y
  have hmajor (w : E) : f w - ‖w‖ ^ 2 / (2 * s) - inner ℝ p (w - y) ≤
      barycentricEnvelope s f x - ‖x‖ ^ 2 / (2 * s) + inner ℝ p (y - x) := by
    have h := hx w
    simp only [inner_sub_right] at h ⊢
    linarith only [h]
  have h := barycentricEnvelope_le_of_majorant f y p _ hmajor
  linarith only [h]

/-- The spatial semiconcavity in Lemma 5.1, obtained from the accepted attainment theorem. -/
lemma barycentric_semiconcave_of_log_growth [FiniteDimensional ℝ E]
    {f : E × ℝ → ℝ} {G : ℝ} (hG : 0 ≤ G) (hc : Continuous f)
    (hbox : ∀ K : ℝ, 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |f (y, t)| ≤ G * K * (1 + Real.log K) ^ 2) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : E => barycentricEnvelope s (fun y => f (y, t)) x -
      ‖x‖ ^ 2 / (2 * s)) := by
  apply concaveOn_of_upper_supports
  intro x
  obtain ⟨p, n, θ, y, _, _, _, _, hmajor, _⟩ :=
    barycentricEnvelope_attainment_of_log_growth hG hc hbox hs (x, t)
  exact ⟨p, barycentric_upper_support hmajor⟩

end Submission.Obl.iharm_propagation_step_certificate
