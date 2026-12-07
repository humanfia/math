import Submission.CaratheodoryBoundaryZeroExtension

open Set Metric Function Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real Interval

namespace Submission

noncomputable section

abbrev ComplexUpperClosedHalfPlane := {point : ℂ // 0 ≤ point.im}

noncomputable def exponentialChartClosedDiskPoint
    (center : ℂ) (center_norm : ‖center‖ = 1)
    (point : ComplexUpperClosedHalfPlane) : ComplexClosedUnitDisk :=
  ⟨complexBoundaryExponentialChart center point,
    (complexBoundaryExponentialChart_mem_closedUnitBall_iff center_norm point).mpr
      point.property⟩

@[simp]
theorem coe_exponentialChartClosedDiskPoint
    (center : ℂ) (center_norm : ‖center‖ = 1)
    (point : ComplexUpperClosedHalfPlane) :
    (exponentialChartClosedDiskPoint center center_norm point : ℂ) =
      complexBoundaryExponentialChart center point :=
  rfl

theorem exponentialChartClosedDiskPoint_continuous
    (center : ℂ) (center_norm : ‖center‖ = 1) :
    Continuous (exponentialChartClosedDiskPoint center center_norm) := by
  rw [continuous_iff_continuousAt]
  intro point
  rw [ContinuousAt, tendsto_subtype_rng]
  exact (complexBoundaryExponentialChart_continuous center).continuousAt.comp
    continuousAt_subtype_val

namespace JordanInsideRiemannData

noncomputable def chartedClosedDiskBoundaryDifference
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (center : ℂ) (center_norm : ‖center‖ = 1) (boundaryPoint : Plane)
    (point : ℂ) : ℂ := by
  classical
  exact if point_nonneg : 0 ≤ point.im then
    planeComplexHomeomorph
      (data.normalizedInversePlaneClosedDiskMap
        (exponentialChartClosedDiskPoint center center_norm ⟨point, point_nonneg⟩) : Plane) -
      planeComplexHomeomorph boundaryPoint
  else 0

theorem chartedClosedDiskBoundaryDifference_continuousOn_upper
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (center : ℂ) (center_norm : ‖center‖ = 1) (boundaryPoint : Plane) :
    ContinuousOn (data.chartedClosedDiskBoundaryDifference center center_norm boundaryPoint)
      {point : ℂ | 0 ≤ point.im} := by
  rw [continuousOn_iff_continuous_restrict]
  let upperValue : ComplexUpperClosedHalfPlane → ℂ := fun point ↦
    planeComplexHomeomorph
      (data.normalizedInversePlaneClosedDiskMap
        (exponentialChartClosedDiskPoint center center_norm point) : Plane) -
      planeComplexHomeomorph boundaryPoint
  have upperValue_continuous : Continuous upperValue := by
    exact (planeComplexHomeomorph.continuous.comp
      (continuous_subtype_val.comp (data.normalizedInversePlaneClosedDiskMap_continuous.comp
        (exponentialChartClosedDiskPoint_continuous center center_norm)))).sub continuous_const
  change Continuous (fun point : ComplexUpperClosedHalfPlane ↦
    data.chartedClosedDiskBoundaryDifference center center_norm boundaryPoint point)
  have functions_eq :
      (fun point : ComplexUpperClosedHalfPlane ↦
        data.chartedClosedDiskBoundaryDifference center center_norm boundaryPoint point) =
        upperValue := by
    funext point
    rw [chartedClosedDiskBoundaryDifference, dif_pos point.property]
  rw [functions_eq]
  exact upperValue_continuous

theorem chartedClosedDiskBoundaryDifference_eq_inverseMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (center : ℂ) (center_norm : ‖center‖ = 1) (boundaryPoint : Plane)
    {point : ℂ} (point_im_pos : 0 < point.im) :
    data.chartedClosedDiskBoundaryDifference center center_norm boundaryPoint point =
      data.complexInverseMap (complexBoundaryExponentialChart center point) -
        planeComplexHomeomorph boundaryPoint := by
  rw [chartedClosedDiskBoundaryDifference, dif_pos point_im_pos.le]
  let diskPoint := exponentialChartClosedDiskPoint center center_norm
    ⟨point, point_im_pos.le⟩
  have diskPoint_mem : (diskPoint : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    exact (complexBoundaryExponentialChart_mem_unitBall_iff center_norm point).mpr point_im_pos
  rw [data.normalizedInversePlaneClosedDiskMap_apply_of_mem_ball diskPoint diskPoint_mem]
  change planeComplexHomeomorph
      (data.normalizedInversePlaneValue (complexBoundaryExponentialChart center point)) -
      planeComplexHomeomorph boundaryPoint = _
  rw [normalizedInversePlaneValue, planeComplexHomeomorph.apply_symm_apply]

theorem chartedClosedDiskBoundaryDifference_differentiableOn_upper
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (center : ℂ) (center_norm : ‖center‖ = 1) (boundaryPoint : Plane) :
    DifferentiableOn ℂ
      (data.chartedClosedDiskBoundaryDifference center center_norm boundaryPoint)
      {point : ℂ | 0 < point.im} := by
  let interiorFunction : ℂ → ℂ := fun point ↦
    data.complexInverseMap (complexBoundaryExponentialChart center point) -
      planeComplexHomeomorph boundaryPoint
  have interior_differentiable : DifferentiableOn ℂ interiorFunction {point : ℂ | 0 < point.im} := by
    intro point point_im_pos
    have chart_mem : complexBoundaryExponentialChart center point ∈ Metric.ball (0 : ℂ) 1 :=
      (complexBoundaryExponentialChart_mem_unitBall_iff center_norm point).mpr point_im_pos
    have inverse_differentiable : DifferentiableAt ℂ data.complexInverseMap
        (complexBoundaryExponentialChart center point) :=
      (data.complexInverseMap_differentiable _ chart_mem).differentiableAt
        (isOpen_ball.mem_nhds chart_mem)
    change DifferentiableWithinAt ℂ
      (fun value ↦ data.complexInverseMap (complexBoundaryExponentialChart center value) -
        planeComplexHomeomorph boundaryPoint) {point : ℂ | 0 < point.im} point
    exact ((inverse_differentiable.comp point
      (complexBoundaryExponentialChart_differentiable center).differentiableAt).sub_const _).differentiableWithinAt
  exact interior_differentiable.congr fun point point_im_pos ↦ by
    change data.chartedClosedDiskBoundaryDifference center center_norm boundaryPoint point =
      data.complexInverseMap (complexBoundaryExponentialChart center point) -
        planeComplexHomeomorph boundaryPoint
    exact data.chartedClosedDiskBoundaryDifference_eq_inverseMap center center_norm boundaryPoint
      point_im_pos

theorem chartedClosedDiskBoundaryDifference_eq_zero_of_real
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (center : ℂ) (center_norm : ‖center‖ = 1) {arcRadius : ℝ}
    (boundaryPoint : Plane)
    (collapsed : ∀ (target : ℂ) (target_norm : ‖target‖ = 1),
      target ∈ Metric.ball center arcRadius →
        (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) = boundaryPoint)
    {point : ℂ} (point_im_zero : point.im = 0)
    (point_mem_arc : complexBoundaryExponentialChart center point ∈
      Metric.ball center arcRadius) :
    data.chartedClosedDiskBoundaryDifference center center_norm boundaryPoint point = 0 := by
  rw [chartedClosedDiskBoundaryDifference, dif_pos point_im_zero.ge]
  let diskPoint := exponentialChartClosedDiskPoint center center_norm ⟨point, point_im_zero.ge⟩
  have chart_norm : ‖complexBoundaryExponentialChart center point‖ = 1 := by
    exact mem_sphere_zero_iff_norm.mp
      ((complexBoundaryExponentialChart_mem_unitSphere_iff center_norm point).mpr point_im_zero)
  have diskPoint_not_mem : (diskPoint : ℂ) ∉ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, show ‖(diskPoint : ℂ)‖ = 1 by exact chart_norm]
    exact lt_irrefl 1
  have closedDiskMap_eq :
      (data.normalizedInversePlaneClosedDiskMap diskPoint : Plane) = boundaryPoint := by
    rw [data.normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball diskPoint
      diskPoint_not_mem]
    exact collapsed (complexBoundaryExponentialChart center point) chart_norm point_mem_arc
  rw [closedDiskMap_eq, sub_self]

theorem normalizedInversePlaneBoundaryValue_not_constant_on_ball
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (center : ℂ) (center_norm : ‖center‖ = 1) {arcRadius : ℝ}
    (arcRadius_pos : 0 < arcRadius) (boundaryPoint : Plane) :
    ¬(∀ (target : ℂ) (target_norm : ‖target‖ = 1),
      target ∈ Metric.ball center arcRadius →
        (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) =
          boundaryPoint) := by
  intro collapsed
  have chart_eventually :=
    eventually_complexBoundaryExponentialChart_mem_ball center arcRadius_pos
  obtain ⟨parameterRadius, parameterRadius_pos, chart_local⟩ :=
    Metric.mem_nhds_iff.mp chart_eventually
  let chartedDifference : ℂ → ℂ :=
    data.chartedClosedDiskBoundaryDifference center center_norm boundaryPoint
  have charted_continuous : ContinuousOn chartedDifference
      (Metric.ball (0 : ℂ) parameterRadius ∩ {point : ℂ | 0 ≤ point.im}) :=
    (data.chartedClosedDiskBoundaryDifference_continuousOn_upper center center_norm
      boundaryPoint).mono inter_subset_right
  have charted_differentiable : DifferentiableOn ℂ chartedDifference
      (Metric.ball (0 : ℂ) parameterRadius ∩ {point : ℂ | 0 < point.im}) :=
    (data.chartedClosedDiskBoundaryDifference_differentiableOn_upper center center_norm
      boundaryPoint).mono inter_subset_right
  have charted_zero (point : ℂ) (point_mem : point ∈ Metric.ball (0 : ℂ) parameterRadius)
      (point_im_zero : point.im = 0) : chartedDifference point = 0 := by
    exact data.chartedClosedDiskBoundaryDifference_eq_zero_of_real center center_norm
      boundaryPoint collapsed point_im_zero (chart_local point_mem)
  have zeroExtension_differentiable : DifferentiableOn ℂ
      (upperHalfZeroExtension chartedDifference) (Metric.ball (0 : ℂ) parameterRadius) :=
    upperHalfZeroExtension_differentiableOn_ball charted_continuous charted_differentiable
      charted_zero
  have zeroExtension_analytic : AnalyticOnNhd ℂ (upperHalfZeroExtension chartedDifference)
      (Metric.ball (0 : ℂ) parameterRadius) :=
    zeroExtension_differentiable.analyticOnNhd isOpen_ball
  let lowerPoint : ℂ := -((parameterRadius / 2 : ℝ) : ℂ) * Complex.I
  have lowerPoint_im : lowerPoint.im < 0 := by
    dsimp [lowerPoint]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      neg_zero, Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero]
    linarith
  have lowerPoint_mem : lowerPoint ∈ Metric.ball (0 : ℂ) parameterRadius := by
    rw [mem_ball, dist_zero_right]
    dsimp [lowerPoint]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos (half_pos parameterRadius_pos)]
    linarith
  have zero_eventually : upperHalfZeroExtension chartedDifference =ᶠ[𝓝 lowerPoint] 0 := by
    have lowerOpen : IsOpen {point : ℂ | point.im < 0} :=
      isOpen_lt Complex.continuous_im continuous_const
    filter_upwards [lowerOpen.mem_nhds lowerPoint_im] with point point_im
    simpa using upperHalfZeroExtension_eq_zero_of_im_nonpos (f := chartedDifference)
      point_im.le
  have zero_on_parameterBall : Set.EqOn (upperHalfZeroExtension chartedDifference) 0
      (Metric.ball (0 : ℂ) parameterRadius) :=
    zeroExtension_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) parameterRadius).isPreconnected lowerPoint_mem zero_eventually
  let upperPoint : ℂ := ((parameterRadius / 2 : ℝ) : ℂ) * Complex.I
  have upperPoint_im : 0 < upperPoint.im := by
    dsimp [upperPoint]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.I_re, mul_one, zero_mul, add_zero]
    exact half_pos parameterRadius_pos
  have upperPoint_mem : upperPoint ∈ Metric.ball (0 : ℂ) parameterRadius := by
    rw [mem_ball, dist_zero_right]
    dsimp [upperPoint]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos (half_pos parameterRadius_pos)]
    linarith
  have chartedDifference_upper_eq_zero : chartedDifference upperPoint = 0 := by
    have := zero_on_parameterBall upperPoint_mem
    simpa [upperHalfZeroExtension, upperPoint_im] using this
  have inverse_eq_boundary :
      data.complexInverseMap (complexBoundaryExponentialChart center upperPoint) =
        planeComplexHomeomorph boundaryPoint := by
    have difference_eq :=
      data.chartedClosedDiskBoundaryDifference_eq_inverseMap center center_norm boundaryPoint
        upperPoint_im
    change chartedDifference upperPoint =
      data.complexInverseMap (complexBoundaryExponentialChart center upperPoint) -
        planeComplexHomeomorph boundaryPoint at difference_eq
    rw [chartedDifference_upper_eq_zero] at difference_eq
    exact sub_eq_zero.mp difference_eq.symm
  have boundaryPoint_curve : boundaryPoint ∈ Set.range r := by
    rw [← collapsed center center_norm (mem_ball_self arcRadius_pos)]
    exact data.normalizedInversePlaneBoundaryValue_mem_curve center_norm
  have chart_mem_unitBall : complexBoundaryExponentialChart center upperPoint ∈
      Metric.ball (0 : ℂ) 1 :=
    (complexBoundaryExponentialChart_mem_unitBall_iff center_norm upperPoint).mpr upperPoint_im
  have inversePlaneValue_eq_boundary : data.normalizedInversePlaneValue
      (complexBoundaryExponentialChart center upperPoint) = boundaryPoint := by
    rw [normalizedInversePlaneValue, inverse_eq_boundary,
      planeComplexHomeomorph.symm_apply_apply]
  have boundaryPoint_inside : boundaryPoint ∈ domains.inside := by
    rw [← inversePlaneValue_eq_boundary]
    exact data.normalizedInversePlaneValue_mem_originalInside chart_mem_unitBall
  exact (Set.disjoint_left.mp domains.curve_disjoint_inside boundaryPoint_curve
    boundaryPoint_inside).elim

theorem normalizedInverseArcEndpoints_ne
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two ≠
      data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two := by
  intro endpoints_eq
  let boundaryPoint := data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius
    radius_pos radius_lt_two
  rcases data.normalizedInverseArcEndpoint_collision_collapses_boundary_arc center center_norm
      radius radius_pos radius_lt_two energy_lt_top endpoints_eq with
    cap_collapsed | remainder_collapsed
  · exact data.normalizedInversePlaneBoundaryValue_not_constant_on_ball center center_norm
      radius_pos boundaryPoint cap_collapsed
  · have antipode_norm : ‖-center‖ = 1 := by rw [norm_neg, center_norm]
    have antipodeRadius_pos : 0 < (2 - radius) / 2 := by linarith
    apply data.normalizedInversePlaneBoundaryValue_not_constant_on_ball (-center) antipode_norm
      antipodeRadius_pos boundaryPoint
    intro target target_norm target_mem
    apply remainder_collapsed target target_norm
    intro target_closed
    have target_antipode_dist : dist (-center) target < (2 - radius) / 2 := by
      simpa only [mem_ball, dist_comm] using target_mem
    have target_center_dist : dist target center ≤ radius := by
      simpa only [mem_closedBall] using target_closed
    have triangle := dist_triangle (-center) target center
    rw [antipode_dist_center center_norm] at triangle
    linarith

end JordanInsideRiemannData

end

end Submission
