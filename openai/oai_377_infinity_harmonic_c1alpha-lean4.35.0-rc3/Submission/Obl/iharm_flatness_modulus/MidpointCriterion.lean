import Submission.Obl.iharm_flatness_modulus.AlmostMidpoint
import Submission.Obl.iharm_flatness_modulus.CylinderOfBall

namespace Submission.Obl.iharm_flatness_modulus

open Set Filter Topology

/-- A uniform small midpoint defect gives all cylinder fits above a fixed tolerance. -/
lemma cylinder_fit_of_small_midpoint_via_compactness (n : ℕ)
    (e : EuclideanSpace ℝ (Fin n)) (L δ : ℝ) (he : ‖e‖ = 1) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (U : EuclideanSpace ℝ (Fin n) → ℝ)
      (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      (∀ x ∈ Metric.closedBall z (2 * r), ∀ y ∈ Metric.closedBall z (2 * r),
        |U x - U y| ≤ L * ‖x - y‖) →
      U (z + r • e) = U z + r →
      (∀ x ∈ Metric.closedBall z (2 * r), ∀ y ∈ Metric.closedBall z (2 * r),
        |U x + U y - 2 * U ((1 / 2 : ℝ) • (x + y))| ≤ η * ‖x - y‖) →
      ∀ l : ℝ, δ ≤ l → l < 1 → FitCylinder U z r l := by
  obtain ⟨η, hη, hlinear⟩ := linear_approx_of_small_midpoint n L (min δ (1 / 2))
    (lt_min hδ (by norm_num))
  refine ⟨η, hη, ?_⟩
  intro U z r hr hUL hinc hmid l hδl hl1
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun H => (U (z + r • H) - U z) / r
  have hW0 : W 0 = 0 := by simp [W]
  have hpoint (H : EuclideanSpace ℝ (Fin n)) (hH : H ∈ Metric.closedBall 0 2) :
      z + r • H ∈ Metric.closedBall z (2 * r) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_zero_right] at hH
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  have hnorm (H K : EuclideanSpace ℝ (Fin n)) :
      ‖z + r • H - (z + r • K)‖ = r * ‖H - K‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hWL : ∀ H ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
      ∀ K ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
        |W H - W K| ≤ L * ‖H - K‖ := by
    intro H hH K hK
    have h := hUL _ (hpoint H hH) _ (hpoint K hK)
    rw [hnorm] at h
    have heq : W H - W K = (U (z + r • H) - U (z + r • K)) / r := by
      dsimp [W]; ring
    rw [heq, abs_div, abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    nlinarith
  have hWMid : ∀ H ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
      ∀ K ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
        |W H + W K - 2 * W ((1 / 2 : ℝ) • (H + K))| ≤ η * ‖H - K‖ := by
    intro H hH K hK
    have h := hmid _ (hpoint H hH) _ (hpoint K hK)
    have hM : (1 / 2 : ℝ) • (z + r • H + (z + r • K)) =
        z + r • ((1 / 2 : ℝ) • (H + K)) := by module
    rw [hM, hnorm] at h
    have heq : W H + W K - 2 * W ((1 / 2 : ℝ) • (H + K)) =
        (U (z + r • H) + U (z + r • K) - 2 * U (z + r • ((1 / 2 : ℝ) • (H + K)))) / r := by
      dsimp [W]; ring
    rw [heq, abs_div, abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    nlinarith
  obtain ⟨P, hP⟩ := hlinear W hW0 hWL hWMid
  exact cylinder_fit_of_rescaled_linear hr he
    ((min_le_right δ (1 / 2)).trans_lt (by norm_num))
    ((min_le_left δ (1 / 2)).trans hδl) (hδ.trans_le hδl) hl1 hinc hP

end Submission.Obl.iharm_flatness_modulus
