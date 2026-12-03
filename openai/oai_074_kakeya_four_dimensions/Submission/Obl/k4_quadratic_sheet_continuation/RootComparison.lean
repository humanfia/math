import Submission.Lib.K4PolynomialRemez

namespace Submission.Obl.k4_quadratic_sheet_continuation

/-- A root outside a tube cannot change its distance to a point by more than
a polynomial factor between the segment and a small initial disc. -/
theorem root_distance_comparison {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {z : ℂ} (hz : ∀ t ∈ segment ℝ (0 : ℂ) 1, ρ ≤ ‖t - z‖)
    {t u : ℂ} (ht : t ∈ segment ℝ (0 : ℂ) 1)
    (hu : u ∈ Metric.closedBall (0 : ℂ) (ρ / 2)) :
    ‖t - z‖ ≤ (4 / ρ) * ‖u - z‖ ∧
      ‖u - z‖ ≤ (4 / ρ) * ‖t - z‖ := by
  have htnorm : ‖t‖ ≤ 1 := by
    have hmem : t ∈ Metric.closedBall (0 : ℂ) 1 :=
      (convex_closedBall (0 : ℂ) 1).segment_subset (by simp) (by simp) ht
    simpa using hmem
  have hunorm : ‖u‖ ≤ ρ / 2 := by simpa using hu
  have htroot := hz t ht
  have hzero := hz 0 (left_mem_segment ℝ (0 : ℂ) 1)
  have huroot : ρ / 2 ≤ ‖u - z‖ := by
    have htri : ‖(0 : ℂ) - z‖ ≤ ‖u - z‖ + ‖u‖ := by
      calc
        _ = ‖(u - z) - u‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have htu : ‖t - u‖ ≤ 1 + ρ / 2 :=
    (norm_sub_le _ _).trans (add_le_add htnorm hunorm)
  have hforward : ‖t - z‖ ≤ ‖u - z‖ + (1 + ρ / 2) := by
    calc
      _ = ‖(u - z) + (t - u)‖ := by congr 1; ring
      _ ≤ ‖u - z‖ + ‖t - u‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl htu
  have hreverse : ‖u - z‖ ≤ ‖t - z‖ + (1 + ρ / 2) := by
    calc
      _ = ‖(t - z) - (t - u)‖ := by congr 1; ring
      _ ≤ ‖t - z‖ + ‖t - u‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl htu
  constructor
  · rw [mul_comm (4 / ρ), ← mul_div_assoc]
    apply (le_div_iff₀ hρ).mpr
    have hmul := mul_le_mul_of_nonneg_right hforward hρ.le
    have hnorm := mul_le_mul_of_nonneg_right hρ1 (norm_nonneg (u - z))
    have hsquare := mul_le_mul_of_nonneg_left hρ1 hρ.le
    nlinarith
  · rw [mul_comm (4 / ρ), ← mul_div_assoc]
    apply (le_div_iff₀ hρ).mpr
    have hmul := mul_le_mul_of_nonneg_right hreverse hρ.le
    have hnorm := mul_le_mul_of_nonneg_right hρ1 (norm_nonneg (t - z))
    have hsquare := mul_le_mul_of_nonneg_left hρ1 hρ.le
    nlinarith

/-- Coefficient-independent two-sided comparison for a polynomial without
zeros in a prescribed tube. -/
theorem polynomial_norm_comparison_on_tube (p : Polynomial ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hfree : ∀ w ∈ Metric.thickening ρ (segment ℝ (0 : ℂ) 1), p.eval w ≠ 0)
    {t u : ℂ} (ht : t ∈ segment ℝ (0 : ℂ) 1)
    (hu : u ∈ Metric.closedBall (0 : ℂ) (ρ / 2)) :
    ‖p.eval t‖ ≤ (4 / ρ) ^ p.natDegree * ‖p.eval u‖ ∧
      ‖p.eval u‖ ≤ (4 / ρ) ^ p.natDegree * ‖p.eval t‖ := by
  have hroots : ∀ z ∈ p.roots,
      ‖t - z‖ ≤ (4 / ρ) * ‖u - z‖ ∧
        ‖u - z‖ ≤ (4 / ρ) * ‖t - z‖ := by
    intro z hz
    apply root_distance_comparison hρ hρ1 _ ht hu
    intro x hx
    by_contra h
    have hmem : z ∈ Metric.thickening ρ (segment ℝ (0 : ℂ) 1) := by
      apply Metric.mem_thickening_iff.mpr
      refine ⟨x, hx, ?_⟩
      simpa only [dist_eq_norm, norm_sub_rev] using lt_of_not_ge h
    exact hfree z hmem (Polynomial.isRoot_of_mem_roots hz)
  exact ⟨Submission.Lib.K4PolynomialRemez.norm_eval_le_of_root_comparison p t u
      (by positivity) (fun z hz => (hroots z hz).1),
    Submission.Lib.K4PolynomialRemez.norm_eval_le_of_root_comparison p u t
      (by positivity) (fun z hz => (hroots z hz).2)⟩

end Submission.Obl.k4_quadratic_sheet_continuation
