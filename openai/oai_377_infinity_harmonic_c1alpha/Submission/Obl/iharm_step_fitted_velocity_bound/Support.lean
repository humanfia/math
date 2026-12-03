import Submission.Obl.iharm_barycentric_regular.LogGrowth

namespace Submission.Obl.iharm_step_fitted_velocity_bound

open Submission.Obl.iharm_barycentric_regular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The barycentric envelope has a global supporting paraboloid at each positive time. -/
lemma barycentric_support {G : ℝ} (hG : 0 ≤ G) {v : E × ℝ → ℝ}
    (hc : Continuous v)
    (hg : ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
      |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    {T : ℝ} (hT : 0 < T) (x : E) :
    ∃ b : E, ∀ h : E,
      barycentricEnvelope T (fun y => v (y, T)) (x + h) -
        barycentricEnvelope T (fun y => v (y, T)) x ≤
          inner ℝ b h + ‖h‖ ^ 2 / (2 * T) := by
  obtain ⟨p, n, θ, y, hpos, hsum, hmean, hext, hmajor, harg⟩ :=
    barycentricEnvelope_attainment_of_log_growth hG hc hg hT (x, T)
  refine ⟨p + T⁻¹ • x, ?_⟩
  intro h
  have hm : ∀ z : E,
      v (z, T) - ‖z‖ ^ 2 / (2 * T) - inner ℝ p (z - (x + h)) ≤
        barycentricEnvelope T (fun y => v (y, T)) x - ‖x‖ ^ 2 / (2 * T) + inner ℝ p h := by
    intro z
    have hi : inner ℝ p (z - (x + h)) = inner ℝ p (z - x) - inner ℝ p h := by
      simp only [inner_sub_right, inner_add_right]
      ring
    rw [hi]
    exact (by linarith only [hmajor z])
  have hb := barycentricEnvelope_le_of_majorant (fun y => v (y, T)) (x + h) p
    (barycentricEnvelope T (fun y => v (y, T)) x - ‖x‖ ^ 2 / (2 * T) + inner ℝ p h) hm
  calc
    barycentricEnvelope T (fun y => v (y, T)) (x + h) -
        barycentricEnvelope T (fun y => v (y, T)) x ≤
      -(‖x‖ ^ 2 / (2 * T)) + inner ℝ p h + ‖x + h‖ ^ 2 / (2 * T) := by
        linarith only [hb]
    _ = inner ℝ (p + T⁻¹ • x) h + ‖h‖ ^ 2 / (2 * T) := by
      rw [norm_add_sq_real, inner_add_left, real_inner_smul_left]
      field_simp
      ring

end Submission.Obl.iharm_step_fitted_velocity_bound
