import Submission.CaratheodoryCapLoopBasepoint

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def normalizedDiskRemainder (center : ℂ) (radius : ℝ) : Set ℂ :=
  Metric.ball (0 : ℂ) 1 \ Metric.closedBall center radius

noncomputable def normalizedDiskRemainderBridge (center point : ℂ) : ℂ :=
  AffineMap.lineMap point (-center) (3 / 4 : ℝ)

theorem normalizedDiskRemainder_isOpen (center : ℂ) (radius : ℝ) :
    IsOpen (normalizedDiskRemainder center radius) :=
  isOpen_ball.sdiff isClosed_closedBall

theorem norm_sub_le_norm_lineMap_antipode_sub
    {center point : ℂ} (center_norm : ‖center‖ = 1) (point_norm : ‖point‖ < 1)
    {t : ℝ} (t_nonneg : 0 ≤ t) :
    ‖point - center‖ ≤ ‖AffineMap.lineMap point (-center) t - center‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [AffineMap.lineMap_apply_module, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.neg_re, Complex.neg_im, smul_eq_mul]
  have center_sq : center.re ^ 2 + center.im ^ 2 = 1 := by
    calc
      center.re ^ 2 + center.im ^ 2 = Complex.normSq center := by
        simp [Complex.normSq_apply, pow_two]
      _ = ‖center‖ ^ 2 := (Complex.sq_norm center).symm
      _ = 1 := by rw [center_norm]; norm_num
  have point_sq : point.re ^ 2 + point.im ^ 2 < 1 := by
    calc
      point.re ^ 2 + point.im ^ 2 = Complex.normSq point := by
        simp [Complex.normSq_apply, pow_two]
      _ = ‖point‖ ^ 2 := (Complex.sq_norm point).symm
      _ < 1 := by nlinarith [norm_nonneg point]
  have first_nonneg : 0 ≤ 2 * t *
      (1 - (point.re ^ 2 + point.im ^ 2)) :=
    mul_nonneg (mul_nonneg (by norm_num) t_nonneg) (sub_nonneg.mpr point_sq.le)
  have second_nonneg : 0 ≤ t ^ 2 *
      ((point.re + center.re) ^ 2 + (point.im + center.im) ^ 2) :=
    mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith

theorem normalizedDiskRemainder_nonempty
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ} (radius_lt_one : radius < 1) :
    (normalizedDiskRemainder center radius).Nonempty := by
  refine ⟨0, mem_ball_self (by norm_num), ?_⟩
  rw [mem_closedBall, dist_zero_left, center_norm]
  exact not_le.mpr radius_lt_one

theorem antipode_dist_center {center : ℂ} (center_norm : ‖center‖ = 1) :
    dist (-center) center = 2 := by
  rw [Complex.dist_eq]
  have difference : -center - center = (-2 : ℂ) * center := by ring
  rw [difference, norm_mul, norm_neg, Complex.norm_ofNat, center_norm, mul_one]

theorem normalizedDiskRemainder_antipodeNeighborhood_subset
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ} (radius_lt_one : radius < 1) :
    Metric.ball (0 : ℂ) 1 ∩ Metric.ball (-center) (1 / 2 : ℝ) ⊆
      normalizedDiskRemainder center radius := by
  intro point point_mem
  refine ⟨point_mem.1, ?_⟩
  rw [mem_closedBall]
  apply not_le.mpr
  have antipode_point : dist (-center) point < 1 / 2 := by
    have point_antipode := point_mem.2
    rw [mem_ball] at point_antipode
    simpa only [dist_comm] using point_antipode
  have triangle := dist_triangle (-center) point center
  rw [antipode_dist_center center_norm] at triangle
  linarith

theorem normalizedDiskRemainder_bridge_mem_antipodeNeighborhood
    {center point : ℂ} (center_norm : ‖center‖ = 1)
    (point_mem : point ∈ Metric.ball (0 : ℂ) 1) :
    normalizedDiskRemainderBridge center point ∈
      Metric.ball (0 : ℂ) 1 ∩ Metric.ball (-center) (1 / 2 : ℝ) := by
  constructor
  · have point_interior : point ∈ interior (Metric.closedBall (0 : ℂ) 1) := by
      rw [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
      exact point_mem
    have antipode_closed : -center ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_neg, center_norm]
    have bridge_segment : normalizedDiskRemainderBridge center point ∈
        openSegment ℝ point (-center) := by
      exact lineMap_mem_openSegment ℝ point (-center) (by constructor <;> norm_num)
    have bridge_interior :=
      (convex_closedBall (0 : ℂ) 1).openSegment_interior_self_subset_interior
        point_interior antipode_closed bridge_segment
    rw [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at bridge_interior
    exact bridge_interior
  · rw [normalizedDiskRemainderBridge, mem_ball, dist_lineMap_right]
    have point_antipode_lt_two : dist point (-center) < 2 := by
      calc
        dist point (-center) ≤ dist point 0 + dist 0 (-center) := dist_triangle _ _ _
        _ < 2 := by
          rw [dist_zero_right, dist_zero_left, norm_neg, center_norm]
          have point_norm_lt : ‖point‖ < 1 := by
            rw [mem_ball, dist_zero_right] at point_mem
            exact point_mem
          linarith
    norm_num at point_antipode_lt_two ⊢
    linarith

theorem normalizedDiskRemainder_segment_to_bridge_subset
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ}
    {point : ℂ} (point_mem : point ∈ normalizedDiskRemainder center radius) :
    segment ℝ point (normalizedDiskRemainderBridge center point) ⊆
      normalizedDiskRemainder center radius := by
  have bridge_neighborhood :=
    normalizedDiskRemainder_bridge_mem_antipodeNeighborhood center_norm point_mem.1
  have bridge_mem_unit : normalizedDiskRemainderBridge center point ∈ Metric.ball (0 : ℂ) 1 :=
    bridge_neighborhood.1
  have bridge_mem_segment : normalizedDiskRemainderBridge center point ∈
      segment ℝ point (-center) :=
    lineMap_mem_segment ℝ point (-center) (by constructor <;> norm_num)
  have nested_segment : segment ℝ point (normalizedDiskRemainderBridge center point) ⊆
      segment ℝ point (-center) :=
    (convex_segment point (-center)).segment_subset (left_mem_segment ℝ point (-center))
      bridge_mem_segment
  intro member member_mem
  refine ⟨(convex_ball (0 : ℂ) 1).segment_subset point_mem.1 bridge_mem_unit member_mem, ?_⟩
  have member_antipode_segment := nested_segment member_mem
  rw [segment_eq_image_lineMap] at member_antipode_segment
  obtain ⟨t, t_mem, rfl⟩ := member_antipode_segment
  rw [mem_closedBall]
  apply not_le.mpr
  have point_outside : radius < dist point center := by
    have point_not_closed := point_mem.2
    rw [mem_closedBall] at point_not_closed
    exact lt_of_not_ge point_not_closed
  have point_norm : ‖point‖ < 1 := by
    have point_unit := point_mem.1
    rw [mem_ball, dist_zero_right] at point_unit
    exact point_unit
  have radial_mono := norm_sub_le_norm_lineMap_antipode_sub center_norm
    point_norm t_mem.1
  exact point_outside.trans_le (by simpa only [Complex.dist_eq] using radial_mono)

theorem normalizedDiskRemainder_isPathConnected
    {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (_radius_pos : 0 < radius) (radius_lt_one : radius < 1) :
    IsPathConnected (normalizedDiskRemainder center radius) := by
  rw [isPathConnected_iff]
  constructor
  · exact normalizedDiskRemainder_nonempty center_norm radius_lt_one
  · intro left left_mem right right_mem
    let leftBridge := normalizedDiskRemainderBridge center left
    let rightBridge := normalizedDiskRemainderBridge center right
    have leftBridge_neighborhood : leftBridge ∈
        Metric.ball (0 : ℂ) 1 ∩ Metric.ball (-center) (1 / 2 : ℝ) :=
      normalizedDiskRemainder_bridge_mem_antipodeNeighborhood center_norm left_mem.1
    have rightBridge_neighborhood : rightBridge ∈
        Metric.ball (0 : ℂ) 1 ∩ Metric.ball (-center) (1 / 2 : ℝ) :=
      normalizedDiskRemainder_bridge_mem_antipodeNeighborhood center_norm right_mem.1
    have neighborhood_subset :=
      normalizedDiskRemainder_antipodeNeighborhood_subset center_norm radius_lt_one
    have left_join : JoinedIn (normalizedDiskRemainder center radius) left leftBridge :=
      JoinedIn.of_segment_subset
        (normalizedDiskRemainder_segment_to_bridge_subset center_norm left_mem)
    have bridges_join : JoinedIn (normalizedDiskRemainder center radius)
        leftBridge rightBridge :=
      JoinedIn.of_segment_subset <|
        ((convex_ball (0 : ℂ) 1).inter (convex_ball (-center) (1 / 2 : ℝ))).segment_subset
          leftBridge_neighborhood rightBridge_neighborhood |>.trans neighborhood_subset
    have right_join : JoinedIn (normalizedDiskRemainder center radius) right rightBridge :=
      JoinedIn.of_segment_subset
        (normalizedDiskRemainder_segment_to_bridge_subset center_norm right_mem)
    exact left_join.trans (bridges_join.trans right_join.symm)

theorem normalizedDiskRemainder_isConnected
    {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1) :
    IsConnected (normalizedDiskRemainder center radius) :=
  (normalizedDiskRemainder_isPathConnected center_norm radius_pos radius_lt_one).isConnected

end Submission
