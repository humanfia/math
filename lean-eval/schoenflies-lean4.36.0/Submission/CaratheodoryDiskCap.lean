import Submission.CaratheodoryDiskArc

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def normalizedDiskCap (center : ℂ) (radius : ℝ) : Set ℂ :=
  Metric.ball center radius ∩ Metric.ball 0 1

theorem normalizedDiskCap_isOpen (center : ℂ) (radius : ℝ) :
    IsOpen (normalizedDiskCap center radius) :=
  isOpen_ball.inter isOpen_ball

theorem normalizedDiskCap_isConvex (center : ℂ) (radius : ℝ) :
    Convex ℝ (normalizedDiskCap center radius) :=
  convex_ball center radius |>.inter (convex_ball 0 1)

theorem normalizedDiskCap_subset_centerBall (center : ℂ) (radius : ℝ) :
    normalizedDiskCap center radius ⊆ Metric.ball center radius :=
  Set.inter_subset_left

theorem normalizedDiskCap_subset_unitBall (center : ℂ) (radius : ℝ) :
    normalizedDiskCap center radius ⊆ Metric.ball 0 1 :=
  Set.inter_subset_right

theorem normalizedDiskCap_isBounded (center : ℂ) (radius : ℝ) :
    Bornology.IsBounded (normalizedDiskCap center radius) :=
  Metric.isBounded_ball.subset (normalizedDiskCap_subset_unitBall center radius)

theorem normalizedDiskCap_nonempty {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    (normalizedDiskCap center radius).Nonempty := by
  let point : ℂ := center * (1 - (radius / 2 : ℝ))
  refine ⟨point, ?_, ?_⟩
  · rw [mem_ball, Complex.dist_eq]
    have difference : point - center = center * (-(radius / 2 : ℝ)) := by
      dsimp [point]
      push_cast
      ring
    rw [difference, norm_mul, center_norm, one_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < radius / 2)]
    linarith
  · rw [mem_ball, dist_zero_right]
    dsimp [point]
    rw [norm_mul, center_norm, one_mul, show
      (1 : ℂ) - (radius / 2 : ℝ) = ((1 - radius / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 - radius / 2)]
    linarith

theorem normalizedDiskCap_isConnected {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    IsConnected (normalizedDiskCap center radius) :=
  (normalizedDiskCap_isConvex center radius).isConnected
    (normalizedDiskCap_nonempty center_norm radius_pos radius_lt_two)

theorem normalizedDiskCap_frontier_inter_unitBall {center : ℂ} {radius : ℝ}
    (radius_pos : 0 < radius) :
    frontier (normalizedDiskCap center radius) ∩ Metric.ball 0 1 =
      Metric.sphere center radius ∩ Metric.ball 0 1 := by
  rw [normalizedDiskCap, frontier_inter_open_inter isOpen_ball,
    frontier_ball center radius_pos.ne']

theorem diskCircleArc_mem_normalizedDiskCap_frontier
    {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    {angle : ℝ} (angle_mem : angle ∈
      Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius)) :
    diskCircleArc center radius angle ∈ frontier (normalizedDiskCap center radius) := by
  have sphere_mem : diskCircleArc center radius angle ∈ Metric.sphere center radius :=
    diskCircleArc_mem_center_sphere center_norm radius_pos.le angle
  have ball_mem : diskCircleArc center radius angle ∈ Metric.ball (0 : ℂ) 1 :=
    diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two angle_mem
  have frontier_inter_mem :
      diskCircleArc center radius angle ∈
        frontier (normalizedDiskCap center radius) ∩ Metric.ball 0 1 := by
    rw [normalizedDiskCap_frontier_inter_unitBall radius_pos]
    exact ⟨sphere_mem, ball_mem⟩
  exact frontier_inter_mem.1

end Submission
