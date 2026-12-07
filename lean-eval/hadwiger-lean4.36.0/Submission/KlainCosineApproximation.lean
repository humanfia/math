import Submission.KlainCenteredBodies

open LeanEval.ConvexGeometry
open Filter MeasureTheory
open scoped Classical NNReal Pointwise Topology

namespace Submission

@[simp] theorem convexBodyDualSupport_zero {n : ℕ}
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (0 : ConvexBody (E n)) functional = 0 := by
  have hpoint := convexBodySupportPoint_mem (0 : ConvexBody (E n)) functional
  change convexBodySupportPoint (0 : ConvexBody (E n)) functional ∈
    ({0} : Set (E n)) at hpoint
  rw [Set.mem_singleton_iff] at hpoint
  simp only [convexBodyDualSupport, hpoint, map_zero]

theorem convexBodyDualSupport_translateBody {n : ℕ}
    (body : ConvexBody (E n)) (translation : E n)
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (translateBody body translation) functional =
      convexBodyDualSupport body functional + functional translation := by
  apply le_antisymm
  · have hpoint := convexBodySupportPoint_mem
      (translateBody body translation) functional
    change convexBodySupportPoint (translateBody body translation) functional ∈
      (fun point => point + translation) '' (body : Set (E n)) at hpoint
    obtain ⟨point, hpoint, htranslate⟩ := hpoint
    rw [convexBodyDualSupport, ← htranslate, map_add]
    exact add_le_add
      (le_convexBodyDualSupport body functional hpoint) le_rfl
  · have hpoint : convexBodySupportPoint body functional + translation ∈
        translateBody body translation := by
      exact ⟨convexBodySupportPoint body functional,
        convexBodySupportPoint_mem body functional, rfl⟩
    calc
      convexBodyDualSupport body functional + functional translation =
          functional (convexBodySupportPoint body functional + translation) := by
        simp only [convexBodyDualSupport, map_add]
      _ ≤ convexBodyDualSupport (translateBody body translation) functional :=
        le_convexBodyDualSupport _ _ hpoint

theorem convexBodyDualSupport_segmentBody {n : ℕ} (segment : E n)
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (segmentBody segment) functional =
      max 0 (functional segment) := by
  apply le_antisymm
  · have hpoint := convexBodySupportPoint_mem (segmentBody segment) functional
    change convexBodySupportPoint (segmentBody segment) functional ∈
      (fun t : ℝ => t • segment) '' Set.Icc 0 1 at hpoint
    obtain ⟨coefficient, hcoefficient, hpoint⟩ := hpoint
    rw [convexBodyDualSupport, ← hpoint, map_smul, smul_eq_mul]
    by_cases hfunctional : 0 ≤ functional segment
    · rw [max_eq_right hfunctional]
      exact mul_le_of_le_one_left hfunctional hcoefficient.2
    · rw [max_eq_left (le_of_not_ge hfunctional)]
      exact mul_nonpos_of_nonneg_of_nonpos hcoefficient.1 (le_of_not_ge hfunctional)
  · apply max_le
    · simpa only [map_zero] using
        (le_convexBodyDualSupport (segmentBody segment) functional
          (zero_mem_segmentBody segment))
    · exact le_convexBodyDualSupport (segmentBody segment) functional
        (segment_mem_segmentBody segment)

theorem convexBodyDualSupport_segmentSweep {n : ℕ}
    (body : ConvexBody (E n)) (segment : E n)
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (segmentSweep body segment) functional =
      convexBodyDualSupport body functional + max 0 (functional segment) := by
  rw [segmentSweep, convexBodyDualSupport_add,
    convexBodyDualSupport_segmentBody]

theorem convexBodyDualSupport_addSegments {n : ℕ}
    (body : ConvexBody (E n)) (segments : List (E n))
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (addSegments body segments) functional =
      convexBodyDualSupport body functional +
        (segments.map fun segment => max 0 (functional segment)).sum := by
  induction segments with
  | nil => simp
  | cons segment segments ih =>
      rw [addSegments_cons, convexBodyDualSupport_segmentSweep, ih]
      simp only [List.map_cons, List.sum_cons]
      ring

theorem convexBodyDualSupport_zonotopeBody {n : ℕ}
    (segments : List (E n)) (translation : E n)
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (zonotopeBody segments translation) functional =
      (segments.map fun segment => max 0 (functional segment)).sum +
        functional translation := by
  rw [zonotopeBody, convexBodyDualSupport_translateBody,
    convexBodyDualSupport_addSegments, convexBodyDualSupport_zero]
  simp only [zero_add]

noncomputable def simpleCosineZonotope {n : ℕ}
    (simple : SimpleFunc (UnitSphere n) (E n))
    (measure : Measure (UnitSphere n)) :
    ConvexBody (E n) :=
  let weightedPoint := fun point : E n =>
    measure.real (simple ⁻¹' {point}) • point
  zonotopeBody
    (simple.range.toList.map fun point => (2 : ℝ) • weightedPoint point)
    (-∑ point ∈ simple.range, weightedPoint point)

theorem simpleCosineZonotope_isZonotopeBody {n : ℕ}
    (simple : SimpleFunc (UnitSphere n) (E n))
    (measure : Measure (UnitSphere n)) :
    IsZonotopeBody (simpleCosineZonotope simple measure) := by
  unfold simpleCosineZonotope
  exact ⟨_, _, rfl⟩

theorem max_two_mul_sub_eq_abs (weight value : ℝ) (hweight : 0 ≤ weight) :
    max 0 (2 * weight * value) - weight * value = weight * |value| := by
  by_cases hvalue : 0 ≤ value
  · rw [abs_of_nonneg hvalue, max_eq_right]
    · ring
    · positivity
  · rw [abs_of_neg (lt_of_not_ge hvalue), max_eq_left]
    · ring
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hweight)
        (le_of_not_ge hvalue)

theorem convexBodyDualSupport_simpleCosineZonotope {n : ℕ}
    (simple : SimpleFunc (UnitSphere n) (E n))
    (measure : Measure (UnitSphere n))
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (simpleCosineZonotope simple measure) functional =
      ∑ point ∈ simple.range,
        measure.real (simple ⁻¹' {point}) * |functional point| := by
  classical
  rw [simpleCosineZonotope, convexBodyDualSupport_zonotopeBody]
  simp only [List.map_map, Function.comp_apply, Finset.sum_map_toList,
    map_smul, smul_eq_mul, map_neg, map_sum]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro point hpoint
  have hweight : 0 ≤ measure.real (simple ⁻¹' {point}) := measureReal_nonneg
  simpa only [mul_assoc] using
    max_two_mul_sub_eq_abs (measure.real (simple ⁻¹' {point}))
      (functional point) hweight

theorem convexBodyDualSupport_simpleCosineZonotope_eq_integral {n : ℕ}
    (simple : SimpleFunc (UnitSphere n) (E n))
    (measure : Measure (UnitSphere n))
    [IsFiniteMeasure measure] (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (simpleCosineZonotope simple measure) functional =
      ∫ direction, |functional (simple direction)| ∂measure := by
  let absoluteFunctional : E n → ℝ := fun point => |functional point|
  have hzero : absoluteFunctional 0 = 0 := by simp [absoluteFunctional]
  have hintegrable : Integrable simple measure :=
    SimpleFunc.integrable_of_isFiniteMeasure simple
  calc
    convexBodyDualSupport (simpleCosineZonotope simple measure) functional =
        ∑ point ∈ simple.range,
          measure.real (simple ⁻¹' {point}) • absoluteFunctional point := by
      simpa only [absoluteFunctional, smul_eq_mul] using
        convexBodyDualSupport_simpleCosineZonotope simple measure functional
    _ = (simple.map absoluteFunctional).integral measure := by
      exact (SimpleFunc.map_integral simple absoluteFunctional hintegrable hzero).symm
    _ = ∫ direction, |functional (simple direction)| ∂measure := by
      rw [SimpleFunc.integral_eq_integral]
      · rfl
      · exact SimpleFunc.integrable_of_isFiniteMeasure _

noncomputable def cosineDensityMeasure {n : ℕ}
    (density : C(UnitSphere n, ℝ)) : Measure (UnitSphere n) :=
  (sphereSurfaceMeasure n).withDensity
    (fun direction => ENNReal.ofReal (density direction))

theorem integrable_sphereDensity {n : ℕ}
    (density : C(UnitSphere n, ℝ)) :
    Integrable density (sphereSurfaceMeasure n) := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure n) := by
    unfold sphereSurfaceMeasure
    infer_instance
  have hintegrable := density.continuous.continuousOn.integrableOn_compact
    (μ := sphereSurfaceMeasure n) isCompact_univ
  exact integrableOn_univ.mp hintegrable

theorem cosineDensityMeasure_isFinite {n : ℕ}
    (density : C(UnitSphere n, ℝ)) :
    IsFiniteMeasure (cosineDensityMeasure density) := by
  unfold cosineDensityMeasure
  exact isFiniteMeasure_withDensity_ofReal (integrable_sphereDensity density).2

theorem sphereCosineTransform_eq_integral_cosineDensityMeasure {n : ℕ}
    (density : C(UnitSphere n, ℝ))
    (hnonnegative : ∀ direction, 0 ≤ density direction)
    (functional : StrongDual ℝ (E n)) :
    sphereCosineTransform density functional =
      ∫ direction, |functional direction.1| ∂cosineDensityMeasure density := by
  rw [cosineDensityMeasure,
    integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (hnonnegative _)]
    apply integral_congr_ae
    filter_upwards with direction
    simp only [smul_eq_mul, mul_comm]
  · exact density.continuous.measurable.ennreal_ofReal
  · filter_upwards with direction
    exact ENNReal.ofReal_lt_top

noncomputable def sphereSimpleApproximation {n : ℕ}
    (index : ℕ) : SimpleFunc (UnitSphere n) (E n) :=
  SimpleFunc.approxOn (fun direction : UnitSphere n => direction.1)
    continuous_subtype_val.measurable
    (Set.range (fun direction : UnitSphere n => direction.1) ∪ {0}) 0
    (by simp) index

theorem integrable_unitSphere_inclusion {n : ℕ}
    (measure : Measure (UnitSphere n)) [IsFiniteMeasure measure] :
    Integrable (fun direction : UnitSphere n => direction.1) measure := by
  have hcontinuous : Continuous (fun direction : UnitSphere n => direction.1) :=
    continuous_subtype_val
  have hintegrable := hcontinuous.continuousOn.integrableOn_compact
    (μ := measure) isCompact_univ
  exact integrableOn_univ.mp hintegrable

theorem tendsto_sphereSimpleApproximation_error {n : ℕ}
    (measure : Measure (UnitSphere n)) [IsFiniteMeasure measure] :
    Tendsto
      (fun index => ∫ direction,
        ‖sphereSimpleApproximation index direction - direction.1‖ ∂measure)
      atTop (𝓝 0) := by
  simpa only [sphereSimpleApproximation] using
    tendsto_integral_norm_approxOn_sub
      continuous_subtype_val.measurable
      (integrable_unitSphere_inclusion measure)

theorem abs_integral_abs_functional_sub_le {n : ℕ}
    (measure : Measure (UnitSphere n)) [IsFiniteMeasure measure]
    (simple : SimpleFunc (UnitSphere n) (E n))
    (functional : StrongDual ℝ (E n)) :
    |(∫ direction, |functional (simple direction)| ∂measure) -
        ∫ direction, |functional direction.1| ∂measure| ≤
      ‖functional‖ *
        ∫ direction, ‖simple direction - direction.1‖ ∂measure := by
  have hsimpleFunctional : Integrable
      (fun direction => |functional (simple direction)|) measure :=
    (functional.integrable_comp
      (SimpleFunc.integrable_of_isFiniteMeasure simple)).abs
  have hinclusionFunctional : Integrable
      (fun direction : UnitSphere n => |functional direction.1|) measure :=
    (functional.integrable_comp (integrable_unitSphere_inclusion measure)).abs
  rw [← integral_sub hsimpleFunctional hinclusionFunctional]
  calc
    |∫ direction,
        (|functional (simple direction)| - |functional direction.1|) ∂measure| ≤
        ∫ direction,
          abs (abs (functional (simple direction)) -
            abs (functional direction.1)) ∂measure :=
      abs_integral_le_integral_abs
    _ ≤ ∫ direction,
        ‖functional‖ * ‖simple direction - direction.1‖ ∂measure := by
      apply integral_mono_ae
      · exact (hsimpleFunctional.sub hinclusionFunctional).abs
      · exact (((SimpleFunc.integrable_of_isFiniteMeasure simple).sub
            (integrable_unitSphere_inclusion measure)).norm).const_mul ‖functional‖
      · filter_upwards with direction
        calc
          abs (abs (functional (simple direction)) -
              abs (functional direction.1)) ≤
              |functional (simple direction) - functional direction.1| :=
            abs_abs_sub_abs_le_abs_sub _ _
          _ = |functional (simple direction - direction.1)| := by
            rw [map_sub]
          _ ≤ ‖functional‖ * ‖simple direction - direction.1‖ :=
            functional.le_opNorm _
    _ = ‖functional‖ *
        ∫ direction, ‖simple direction - direction.1‖ ∂measure := by
      rw [integral_const_mul]

theorem tendsto_simpleCosineZonotope_support {n : ℕ}
    (density : C(UnitSphere n, ℝ))
    (hnonnegative : ∀ direction, 0 ≤ density direction)
    (functional : StrongDual ℝ (E n)) :
    Tendsto
      (fun index => convexBodyDualSupport
        (simpleCosineZonotope (sphereSimpleApproximation index)
          (cosineDensityMeasure density)) functional)
      atTop (𝓝 (sphereCosineTransform density functional)) := by
  letI : IsFiniteMeasure (cosineDensityMeasure density) :=
    cosineDensityMeasure_isFinite density
  have herror := tendsto_sphereSimpleApproximation_error
    (cosineDensityMeasure density)
  have hbound : ∀ index,
      |convexBodyDualSupport
          (simpleCosineZonotope (sphereSimpleApproximation index)
            (cosineDensityMeasure density)) functional -
        sphereCosineTransform density functional| ≤
      ‖functional‖ *
        ∫ direction,
          ‖sphereSimpleApproximation index direction - direction.1‖
            ∂cosineDensityMeasure density := by
    intro index
    rw [convexBodyDualSupport_simpleCosineZonotope_eq_integral,
      sphereCosineTransform_eq_integral_cosineDensityMeasure density
        hnonnegative]
    exact abs_integral_abs_functional_sub_le
      (cosineDensityMeasure density) (sphereSimpleApproximation index) functional
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hscaled : Tendsto
      (fun index => ‖functional‖ *
        ∫ direction,
          ‖sphereSimpleApproximation index direction - direction.1‖
            ∂cosineDensityMeasure density)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using herror.const_mul ‖functional‖
  obtain ⟨start, hstart⟩ := (Metric.tendsto_atTop.1 hscaled) ε hε
  refine ⟨start, fun index hindex => lt_of_le_of_lt (hbound index) ?_⟩
  have hnonnegative : 0 ≤ ‖functional‖ *
      ∫ direction,
        ‖sphereSimpleApproximation index direction - direction.1‖
          ∂cosineDensityMeasure density :=
    mul_nonneg (norm_nonneg functional) (integral_nonneg fun _ => norm_nonneg _)
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonnegative] using
    (hstart index hindex)

theorem convexBodyDualSupport_unitBall {n : ℕ}
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (Helpers.unitBall n) functional = ‖functional‖ := by
  apply le_antisymm
  · have hpoint := convexBodySupportPoint_mem (Helpers.unitBall n) functional
    change convexBodySupportPoint (Helpers.unitBall n) functional ∈
      Metric.closedBall (0 : E n) 1 at hpoint
    rw [Metric.mem_closedBall, dist_zero_right] at hpoint
    calc
      convexBodyDualSupport (Helpers.unitBall n) functional =
          functional (convexBodySupportPoint (Helpers.unitBall n) functional) := rfl
      _ ≤ |functional (convexBodySupportPoint (Helpers.unitBall n) functional)| :=
        le_abs_self _
      _ ≤ ‖functional‖ *
          ‖convexBodySupportPoint (Helpers.unitBall n) functional‖ :=
        functional.le_opNorm _
      _ ≤ ‖functional‖ := by
        nlinarith [norm_nonneg functional]
  · by_cases hzero : functional = 0
    · subst functional
      rw [norm_zero]
      exact le_convexBodyDualSupport (Helpers.unitBall n)
        (0 : StrongDual ℝ (E n)) (Helpers.zero_mem_unitBall n)
    · let vector : E n := (InnerProductSpace.toDual ℝ (E n)).symm functional
      have hvector : vector ≠ 0 := by
        intro hvectorZero
        apply hzero
        calc
          functional = (InnerProductSpace.toDual ℝ (E n)) vector := by
            exact ((InnerProductSpace.toDual ℝ (E n)).apply_symm_apply functional).symm
          _ = 0 := by rw [hvectorZero]; simp
      let direction : E n := ‖vector‖⁻¹ • vector
      have hdirectionNorm : ‖direction‖ = 1 := by
        simp only [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvector)
      have hdirection : direction ∈ Helpers.unitBall n := by
        change direction ∈ Metric.closedBall (0 : E n) 1
        rw [Metric.mem_closedBall, dist_zero_right, hdirectionNorm]
      calc
        ‖functional‖ = ‖vector‖ := by
          exact ((InnerProductSpace.toDual ℝ (E n)).symm.norm_map functional).symm
        _ = functional direction := by
          rw [← (InnerProductSpace.toDual ℝ (E n)).apply_symm_apply functional]
          change ‖vector‖ = @inner ℝ (E n) _ vector (‖vector‖⁻¹ • vector)
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp
        _ ≤ convexBodyDualSupport (Helpers.unitBall n) functional :=
          le_convexBodyDualSupport _ _ hdirection

theorem convexBodyDualSupport_scaledUnitBall {n : ℕ} (scale : ℝ≥0)
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (scale • Helpers.unitBall n) functional =
      (scale : ℝ) * ‖functional‖ := by
  apply le_antisymm
  · have hpoint := convexBodySupportPoint_mem
      (scale • Helpers.unitBall n) functional
    change convexBodySupportPoint (scale • Helpers.unitBall n) functional ∈
      scale • (Metric.closedBall (0 : E n) 1 : Set (E n)) at hpoint
    obtain ⟨point, hpoint, hscaled⟩ := Set.mem_smul_set.mp hpoint
    rw [convexBodyDualSupport, ← hscaled]
    change functional ((scale : ℝ) • point) ≤ _
    rw [map_smul, smul_eq_mul]
    have hpointNorm : ‖point‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hpoint
    calc
      (scale : ℝ) * functional point ≤
          (scale : ℝ) * |functional point| := by
        gcongr
        exact le_abs_self _
      _ ≤ (scale : ℝ) * (‖functional‖ * ‖point‖) := by
        gcongr
        exact functional.le_opNorm point
      _ ≤ (scale : ℝ) * ‖functional‖ := by
        calc
          (scale : ℝ) * (‖functional‖ * ‖point‖) =
              ((scale : ℝ) * ‖functional‖) * ‖point‖ := by ring
          _ ≤ ((scale : ℝ) * ‖functional‖) * 1 :=
            mul_le_mul_of_nonneg_left hpointNorm
              (mul_nonneg scale.coe_nonneg (norm_nonneg functional))
          _ = (scale : ℝ) * ‖functional‖ := by ring
  · have hpoint : (scale : ℝ) •
        convexBodySupportPoint (Helpers.unitBall n) functional ∈
        scale • Helpers.unitBall n := by
      change (scale : ℝ) • convexBodySupportPoint (Helpers.unitBall n) functional ∈
        scale • (Metric.closedBall (0 : E n) 1 : Set (E n))
      exact Set.smul_mem_smul_set
        (convexBodySupportPoint_mem (Helpers.unitBall n) functional)
    calc
      (scale : ℝ) * ‖functional‖ =
          (scale : ℝ) *
            convexBodyDualSupport (Helpers.unitBall n) functional := by
        rw [convexBodyDualSupport_unitBall]
      _ = functional ((scale : ℝ) •
          convexBodySupportPoint (Helpers.unitBall n) functional) := by
        simp only [convexBodyDualSupport, map_smul, smul_eq_mul]
      _ ≤ convexBodyDualSupport (scale • Helpers.unitBall n) functional :=
        le_convexBodyDualSupport _ _ hpoint

theorem dist_convexBody_le_of_dualSupport_le {n : ℕ}
    (first second : ConvexBody (E n)) (bound : ℝ) (hbound : 0 ≤ bound)
    (hfirst : ∀ functional : StrongDual ℝ (E n),
      convexBodyDualSupport first functional ≤
        convexBodyDualSupport second functional + ‖functional‖ * bound)
    (hsecond : ∀ functional : StrongDual ℝ (E n),
      convexBodyDualSupport second functional ≤
        convexBodyDualSupport first functional + ‖functional‖ * bound) :
    dist first second ≤ bound := by
  let radius : ℝ≥0 := ⟨bound, hbound⟩
  have hinclusion (left right : ConvexBody (E n))
      (hsupport : ∀ functional : StrongDual ℝ (E n),
        convexBodyDualSupport left functional ≤
          convexBodyDualSupport right functional + ‖functional‖ * bound) :
      ∀ point ∈ left, Metric.infDist point (right : Set (E n)) ≤ bound := by
    intro point hpoint
    have hmem : point ∈ right + radius • Helpers.unitBall n := by
      by_contra hnot
      obtain ⟨functional, level, hparallel, hpointLevel⟩ :=
        geometric_hahn_banach_closed_point
          (right + radius • Helpers.unitBall n).convex
          (right + radius • Helpers.unitBall n).isClosed hnot
      have hparallelSupport :
          convexBodyDualSupport (right + radius • Helpers.unitBall n) functional <
            level :=
        hparallel _ (convexBodySupportPoint_mem _ functional)
      rw [convexBodyDualSupport_add, convexBodyDualSupport_scaledUnitBall] at hparallelSupport
      have hpointSupport := le_convexBodyDualSupport left functional hpoint
      have := hsupport functional
      have hradius : (radius : ℝ) = bound := rfl
      rw [hradius] at hparallelSupport
      nlinarith
    change point ∈
      (right : Set (E n)) +
        (radius • Helpers.unitBall n : ConvexBody (E n)) at hmem
    obtain ⟨rightPoint, hrightPoint, error, herror, hsum⟩ := hmem
    have herrorNorm : ‖error‖ ≤ bound := by
      change error ∈ radius •
        (Metric.closedBall (0 : E n) 1 : Set (E n)) at herror
      obtain ⟨unitPoint, hunitPoint, hscaled⟩ := Set.mem_smul_set.mp herror
      have hscaledReal : error = (radius : ℝ) • unitPoint := by
        simpa only [NNReal.smul_def] using hscaled.symm
      rw [hscaledReal, norm_smul, Real.norm_of_nonneg radius.coe_nonneg]
      have hunitNorm : ‖unitPoint‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hunitPoint
      have hradius : (radius : ℝ) = bound := rfl
      rw [hradius]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hunitNorm hbound
    calc
      Metric.infDist point (right : Set (E n)) ≤ dist point rightPoint :=
        Metric.infDist_le_dist_of_mem hrightPoint
      _ = ‖error‖ := by
        rw [← hsum, dist_eq_norm]
        simp
      _ ≤ bound := herrorNorm
  change Metric.hausdorffDist (first : Set (E n)) (second : Set (E n)) ≤ bound
  exact Metric.hausdorffDist_le_of_infDist hbound
    (hinclusion first second hfirst) (hinclusion second first hsecond)

noncomputable def cosineApproximationError {n : ℕ}
    (density : C(UnitSphere n, ℝ)) (index : ℕ) : ℝ :=
  ∫ direction,
    ‖sphereSimpleApproximation index direction - direction.1‖
      ∂cosineDensityMeasure density

theorem cosineApproximationError_nonnegative {n : ℕ}
    (density : C(UnitSphere n, ℝ)) (index : ℕ) :
    0 ≤ cosineApproximationError density index :=
  integral_nonneg fun _ => norm_nonneg _

theorem tendsto_cosineApproximationError {n : ℕ}
    (density : C(UnitSphere n, ℝ)) :
    Tendsto (cosineApproximationError density) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (cosineDensityMeasure density) :=
    cosineDensityMeasure_isFinite density
  exact tendsto_sphereSimpleApproximation_error (cosineDensityMeasure density)

theorem abs_simpleCosineZonotope_support_sub_transform_le {n : ℕ}
    (density : C(UnitSphere n, ℝ))
    (hnonnegative : ∀ direction, 0 ≤ density direction)
    (index : ℕ) (functional : StrongDual ℝ (E n)) :
    |convexBodyDualSupport
        (simpleCosineZonotope (sphereSimpleApproximation index)
          (cosineDensityMeasure density)) functional -
      sphereCosineTransform density functional| ≤
      ‖functional‖ * cosineApproximationError density index := by
  letI : IsFiniteMeasure (cosineDensityMeasure density) :=
    cosineDensityMeasure_isFinite density
  rw [convexBodyDualSupport_simpleCosineZonotope_eq_integral,
    sphereCosineTransform_eq_integral_cosineDensityMeasure density hnonnegative]
  exact abs_integral_abs_functional_sub_le
    (cosineDensityMeasure density) (sphereSimpleApproximation index) functional

theorem dist_simpleCosineZonotope_le_error_add {n : ℕ}
    (density : C(UnitSphere n, ℝ))
    (hnonnegative : ∀ direction, 0 ≤ density direction)
    (firstIndex secondIndex : ℕ) :
    dist
      (simpleCosineZonotope (sphereSimpleApproximation firstIndex)
        (cosineDensityMeasure density))
      (simpleCosineZonotope (sphereSimpleApproximation secondIndex)
        (cosineDensityMeasure density)) ≤
      cosineApproximationError density firstIndex +
        cosineApproximationError density secondIndex := by
  let first := simpleCosineZonotope (sphereSimpleApproximation firstIndex)
    (cosineDensityMeasure density)
  let second := simpleCosineZonotope (sphereSimpleApproximation secondIndex)
    (cosineDensityMeasure density)
  apply dist_convexBody_le_of_dualSupport_le first second
  · exact add_nonneg (cosineApproximationError_nonnegative density firstIndex)
      (cosineApproximationError_nonnegative density secondIndex)
  · intro functional
    have hfirst :=
      abs_simpleCosineZonotope_support_sub_transform_le
        density hnonnegative firstIndex functional
    have hsecond :=
      abs_simpleCosineZonotope_support_sub_transform_le
        density hnonnegative secondIndex functional
    have hfirstUpper := (abs_le.mp hfirst).2
    have hsecondLower := (abs_le.mp hsecond).1
    dsimp only [first, second]
    nlinarith [norm_nonneg functional]
  · intro functional
    have hfirst :=
      abs_simpleCosineZonotope_support_sub_transform_le
        density hnonnegative firstIndex functional
    have hsecond :=
      abs_simpleCosineZonotope_support_sub_transform_le
        density hnonnegative secondIndex functional
    have hfirstLower := (abs_le.mp hfirst).1
    have hsecondUpper := (abs_le.mp hsecond).2
    dsimp only [first, second]
    nlinarith [norm_nonneg functional]

theorem cauchySeq_simpleCosineZonotope {n : ℕ}
    (density : C(UnitSphere n, ℝ))
    (hnonnegative : ∀ direction, 0 ≤ density direction) :
    CauchySeq (fun index =>
      simpleCosineZonotope (sphereSimpleApproximation index)
        (cosineDensityMeasure density)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have herror := tendsto_cosineApproximationError density
  obtain ⟨start, hstart⟩ :=
    (Metric.tendsto_atTop.1 herror) (ε / 2) (half_pos hε)
  refine ⟨start, fun firstIndex hfirstIndex secondIndex hsecondIndex => ?_⟩
  apply lt_of_le_of_lt
    (dist_simpleCosineZonotope_le_error_add density hnonnegative
      firstIndex secondIndex)
  have hfirst := hstart firstIndex hfirstIndex
  have hsecond := hstart secondIndex hsecondIndex
  have hfirstNonnegative := cosineApproximationError_nonnegative density firstIndex
  have hsecondNonnegative := cosineApproximationError_nonnegative density secondIndex
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg hfirstNonnegative] at hfirst
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg hsecondNonnegative] at hsecond
  linarith

abbrev NonemptyCompactBody (n : ℕ) :=
  TopologicalSpace.NonemptyCompacts (E n)

noncomputable def convexBodyNonemptyCompacts {n : ℕ}
    (body : ConvexBody (E n)) : NonemptyCompactBody n where
  carrier := body
  isCompact' := body.isCompact
  nonempty' := body.nonempty

@[simp] theorem dist_convexBodyNonemptyCompacts {n : ℕ}
    (first second : ConvexBody (E n)) :
    dist (convexBodyNonemptyCompacts first) (convexBodyNonemptyCompacts second) =
      dist first second :=
  rfl

theorem isometry_convexBodyNonemptyCompacts (n : ℕ) :
    Isometry (@convexBodyNonemptyCompacts n) :=
  Isometry.of_dist_eq fun first second => dist_convexBodyNonemptyCompacts first second

noncomputable def nonemptyCompactsClosestPoint {n : ℕ}
    (body : NonemptyCompactBody n) (point : E n) : E n :=
  Classical.choose (body.isCompact.exists_infDist_eq_dist body.nonempty point)

theorem nonemptyCompactsClosestPoint_mem {n : ℕ}
    (body : NonemptyCompactBody n) (point : E n) :
    nonemptyCompactsClosestPoint body point ∈ body :=
  (Classical.choose_spec
    (body.isCompact.exists_infDist_eq_dist body.nonempty point)).1

theorem infDist_eq_dist_nonemptyCompactsClosestPoint {n : ℕ}
    (body : NonemptyCompactBody n) (point : E n) :
    Metric.infDist point (body : Set (E n)) =
      dist point (nonemptyCompactsClosestPoint body point) :=
  (Classical.choose_spec
    (body.isCompact.exists_infDist_eq_dist body.nonempty point)).2

noncomputable def nonemptyCompactsSupportPoint {n : ℕ}
    (body : NonemptyCompactBody n) (functional : StrongDual ℝ (E n)) : E n :=
  Classical.choose
    (body.isCompact.exists_isMaxOn body.nonempty
      functional.continuous.continuousOn)

theorem nonemptyCompactsSupportPoint_mem {n : ℕ}
    (body : NonemptyCompactBody n) (functional : StrongDual ℝ (E n)) :
    nonemptyCompactsSupportPoint body functional ∈ body :=
  (Classical.choose_spec
    (body.isCompact.exists_isMaxOn body.nonempty
      functional.continuous.continuousOn)).1

noncomputable def nonemptyCompactsDualSupport {n : ℕ}
    (body : NonemptyCompactBody n) (functional : StrongDual ℝ (E n)) : ℝ :=
  functional (nonemptyCompactsSupportPoint body functional)

theorem le_nonemptyCompactsDualSupport {n : ℕ}
    (body : NonemptyCompactBody n) (functional : StrongDual ℝ (E n))
    {point : E n} (hpoint : point ∈ body) :
    functional point ≤ nonemptyCompactsDualSupport body functional :=
  (Classical.choose_spec
    (body.isCompact.exists_isMaxOn body.nonempty
      functional.continuous.continuousOn)).2 hpoint

noncomputable def closedConvexHullBody {n : ℕ}
    (body : NonemptyCompactBody n) : ConvexBody (E n) where
  carrier := closure (convexHull ℝ (body : Set (E n)))
  convex' := (convex_convexHull ℝ (body : Set (E n))).closure
  isCompact' := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure,
      (isBounded_convexHull.mpr body.isCompact.isBounded).closure⟩
  nonempty' := body.nonempty.mono
    (subset_trans (subset_convexHull ℝ _) subset_closure)

theorem convexBodyDualSupport_closedConvexHullBody {n : ℕ}
    (body : NonemptyCompactBody n) (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (closedConvexHullBody body) functional =
      nonemptyCompactsDualSupport body functional := by
  apply le_antisymm
  · change functional (convexBodySupportPoint (closedConvexHullBody body) functional) ≤
      nonemptyCompactsDualSupport body functional
    have hhalfspace : closure (convexHull ℝ (body : Set (E n))) ⊆
        {point | functional point ≤ nonemptyCompactsDualSupport body functional} := by
      apply closure_minimal
      · apply convexHull_min
        · intro point hpoint
          exact le_nonemptyCompactsDualSupport body functional hpoint
        · exact convex_halfSpace_le functional.toLinearMap.isLinear _
      · exact isClosed_le functional.continuous continuous_const
    have hpoint := convexBodySupportPoint_mem (closedConvexHullBody body) functional
    change convexBodySupportPoint (closedConvexHullBody body) functional ∈
      closure (convexHull ℝ (body : Set (E n))) at hpoint
    exact hhalfspace hpoint
  · apply le_convexBodyDualSupport
    change nonemptyCompactsSupportPoint body functional ∈
      closure (convexHull ℝ (body : Set (E n)))
    exact subset_closure (subset_convexHull ℝ _
      (nonemptyCompactsSupportPoint_mem body functional))

theorem dist_closedConvexHullBody_le {n : ℕ}
    (body : ConvexBody (E n)) (compact : NonemptyCompactBody n) :
    dist body (closedConvexHullBody compact) ≤
      dist (convexBodyNonemptyCompacts body) compact := by
  let bound := dist (convexBodyNonemptyCompacts body) compact
  have hbound : 0 ≤ bound := dist_nonneg
  have hfiniteForward : Metric.hausdorffEDist (body : Set (E n))
      (compact : Set (E n)) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      body.nonempty compact.nonempty body.isBounded compact.isCompact.isBounded
  have hfiniteReverse : Metric.hausdorffEDist (compact : Set (E n))
      (body : Set (E n)) ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm]
    exact hfiniteForward
  apply dist_convexBody_le_of_dualSupport_le body (closedConvexHullBody compact)
    bound hbound
  · intro functional
    let point := convexBodySupportPoint body functional
    let compactPoint := nonemptyCompactsClosestPoint compact point
    have hcompactPoint : compactPoint ∈ compact :=
      nonemptyCompactsClosestPoint_mem compact point
    have hdistance : dist point compactPoint ≤ bound := by
      rw [← infDist_eq_dist_nonemptyCompactsClosestPoint compact point]
      exact Metric.infDist_le_hausdorffDist_of_mem
        (convexBodySupportPoint_mem body functional) hfiniteForward
    rw [convexBodyDualSupport_closedConvexHullBody]
    calc
      convexBodyDualSupport body functional = functional point := rfl
      _ ≤ functional compactPoint + |functional point - functional compactPoint| := by
        linarith [le_abs_self (functional point - functional compactPoint)]
      _ ≤ nonemptyCompactsDualSupport compact functional +
          |functional (point - compactPoint)| := by
        rw [map_sub]
        gcongr
        exact le_nonemptyCompactsDualSupport compact functional hcompactPoint
      _ ≤ nonemptyCompactsDualSupport compact functional +
          ‖functional‖ * ‖point - compactPoint‖ := by
        gcongr
        exact functional.le_opNorm _
      _ ≤ nonemptyCompactsDualSupport compact functional + ‖functional‖ * bound := by
        gcongr
        simpa only [dist_eq_norm] using hdistance
  · intro functional
    let compactPoint := nonemptyCompactsSupportPoint compact functional
    let point := nonemptyCompactsClosestPoint (convexBodyNonemptyCompacts body) compactPoint
    have hpoint : point ∈ body :=
      nonemptyCompactsClosestPoint_mem (convexBodyNonemptyCompacts body) compactPoint
    have hdistance : dist compactPoint point ≤ bound := by
      rw [← infDist_eq_dist_nonemptyCompactsClosestPoint
        (convexBodyNonemptyCompacts body) compactPoint]
      have hle := Metric.infDist_le_hausdorffDist_of_mem
        (nonemptyCompactsSupportPoint_mem compact functional) hfiniteReverse
      rw [Metric.hausdorffDist_comm] at hle
      exact hle
    rw [convexBodyDualSupport_closedConvexHullBody]
    calc
      nonemptyCompactsDualSupport compact functional = functional compactPoint := rfl
      _ ≤ functional point + |functional compactPoint - functional point| := by
        linarith [le_abs_self (functional compactPoint - functional point)]
      _ ≤ convexBodyDualSupport body functional +
          |functional (compactPoint - point)| := by
        rw [map_sub]
        gcongr
        exact le_convexBodyDualSupport body functional hpoint
      _ ≤ convexBodyDualSupport body functional +
          ‖functional‖ * ‖compactPoint - point‖ := by
        gcongr
        exact functional.le_opNorm _
      _ ≤ convexBodyDualSupport body functional + ‖functional‖ * bound := by
        gcongr
        simpa only [dist_eq_norm] using hdistance

theorem exists_convexBody_tendsto_of_cauchySeq {n : ℕ}
    (bodies : ℕ → ConvexBody (E n)) (hbodies : CauchySeq bodies) :
    ∃ body : ConvexBody (E n), Tendsto bodies atTop (𝓝 body) := by
  have hcauchy : CauchySeq
      (fun index => convexBodyNonemptyCompacts (bodies index)) :=
    hbodies.map (isometry_convexBodyNonemptyCompacts n).uniformContinuous
  obtain ⟨limit, hlimit⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨closedConvexHullBody limit, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun index => dist_closedConvexHullBody_le (bodies index) limit)
  have hdist := tendsto_iff_dist_tendsto_zero.mp hlimit
  simpa only [dist_comm] using hdist

theorem abs_convexBodyDualSupport_sub_le_dist {n : ℕ}
    (first second : ConvexBody (E n)) (functional : StrongDual ℝ (E n)) :
    |convexBodyDualSupport first functional -
        convexBodyDualSupport second functional| ≤
      ‖functional‖ * dist first second := by
  have hfiniteForward : Metric.hausdorffEDist (first : Set (E n))
      (second : Set (E n)) ≠ ⊤ := ConvexBody.hausdorffEDist_ne_top
  have hfiniteReverse : Metric.hausdorffEDist (second : Set (E n))
      (first : Set (E n)) ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm]
    exact hfiniteForward
  apply abs_le.mpr
  constructor
  · let point := convexBodySupportPoint second functional
    let firstPoint := nonemptyCompactsClosestPoint
      (convexBodyNonemptyCompacts first) point
    have hfirstPoint : firstPoint ∈ first :=
      nonemptyCompactsClosestPoint_mem (convexBodyNonemptyCompacts first) point
    have hdistance : dist point firstPoint ≤ dist first second := by
      rw [← infDist_eq_dist_nonemptyCompactsClosestPoint
        (convexBodyNonemptyCompacts first) point]
      have hle := Metric.infDist_le_hausdorffDist_of_mem
        (convexBodySupportPoint_mem second functional) hfiniteReverse
      rw [Metric.hausdorffDist_comm] at hle
      exact hle
    have hpointLe := le_convexBodyDualSupport first functional hfirstPoint
    have hdifference :
        convexBodyDualSupport second functional -
            convexBodyDualSupport first functional ≤
          ‖functional‖ * dist first second := by
      calc
        convexBodyDualSupport second functional -
            convexBodyDualSupport first functional =
          functional point - convexBodyDualSupport first functional := by rfl
        _ ≤ functional point - functional firstPoint := by linarith
        _ ≤ |functional point - functional firstPoint| := le_abs_self _
        _ = |functional (point - firstPoint)| := by rw [map_sub]
        _ ≤ ‖functional‖ * ‖point - firstPoint‖ := functional.le_opNorm _
        _ ≤ ‖functional‖ * dist first second := by
          gcongr
          simpa only [dist_eq_norm] using hdistance
    linarith
  · let point := convexBodySupportPoint first functional
    let secondPoint := nonemptyCompactsClosestPoint
      (convexBodyNonemptyCompacts second) point
    have hsecondPoint : secondPoint ∈ second :=
      nonemptyCompactsClosestPoint_mem (convexBodyNonemptyCompacts second) point
    have hdistance : dist point secondPoint ≤ dist first second := by
      rw [← infDist_eq_dist_nonemptyCompactsClosestPoint
        (convexBodyNonemptyCompacts second) point]
      exact Metric.infDist_le_hausdorffDist_of_mem
        (convexBodySupportPoint_mem first functional) hfiniteForward
    have hpointLe := le_convexBodyDualSupport second functional hsecondPoint
    calc
      convexBodyDualSupport first functional - convexBodyDualSupport second functional =
          functional point - convexBodyDualSupport second functional := by rfl
      _ ≤ functional point - functional secondPoint := by linarith
      _ ≤ |functional point - functional secondPoint| := le_abs_self _
      _ = |functional (point - secondPoint)| := by rw [map_sub]
      _ ≤ ‖functional‖ * ‖point - secondPoint‖ := functional.le_opNorm _
      _ ≤ ‖functional‖ * dist first second := by
        gcongr
        simpa only [dist_eq_norm] using hdistance

theorem tendsto_convexBodyDualSupport {n : ℕ}
    {bodies : ℕ → ConvexBody (E n)} {body : ConvexBody (E n)}
    (hbodies : Tendsto bodies atTop (𝓝 body))
    (functional : StrongDual ℝ (E n)) :
    Tendsto (fun index => convexBodyDualSupport (bodies index) functional)
      atTop (𝓝 (convexBodyDualSupport body functional)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have hdist : Tendsto (fun index => dist (bodies index) body) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hbodies
  have hscaled : Tendsto
      (fun index => ‖functional‖ * dist (bodies index) body) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdist.const_mul ‖functional‖
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun index => ?_) hscaled
  simpa only [Real.dist_eq] using
    abs_convexBodyDualSupport_sub_le_dist (bodies index) body functional

theorem exists_cosineZonoidApproximation {n : ℕ}
    (density : C(UnitSphere n, ℝ))
    (hnonnegative : ∀ direction, 0 ≤ density direction) :
    Nonempty (CosineZonoidApproximation density) := by
  let approximants := fun index =>
    simpleCosineZonotope (sphereSimpleApproximation index)
      (cosineDensityMeasure density)
  have hcauchy : CauchySeq approximants :=
    cauchySeq_simpleCosineZonotope density hnonnegative
  obtain ⟨body, hbody⟩ := exists_convexBody_tendsto_of_cauchySeq approximants hcauchy
  refine ⟨{
    nonnegative := hnonnegative
    body := body
    approximants := approximants
    approximants_zonotope := fun index =>
      simpleCosineZonotope_isZonotopeBody _ _
    approximants_tendsto := hbody
    support_eq := ?_ }⟩
  intro functional
  have hlimitBody := tendsto_convexBodyDualSupport hbody functional
  have hlimitTransform := tendsto_simpleCosineZonotope_support
    density hnonnegative functional
  exact tendsto_nhds_unique hlimitBody hlimitTransform

theorem exists_smoothCenteredCosineCertificate_of_density {n : ℕ}
    (body : ConvexBody (E n)) (density : C(UnitSphere n, ℝ)) (offset : ℝ)
    (hoffset : 0 ≤ offset)
    (hshifted : ∀ direction, 0 ≤ offset + density direction)
    (hsupport : ∀ functional : StrongDual ℝ (E n),
      convexBodyDualSupport body functional =
        sphereCosineTransform density functional) :
    Nonempty (SmoothCenteredCosineCertificate body) := by
  let constant := constantSphereDensity n offset
  let shifted := shiftedSphereDensity density offset
  have hconstant : ∀ direction, 0 ≤ constant direction := by
    intro direction
    exact hoffset
  have hshifted' : ∀ direction, 0 ≤ shifted direction := by
    intro direction
    exact hshifted direction
  refine ⟨{
    density := density
    offset := offset
    offset_nonnegative := hoffset
    shifted_nonnegative := hshifted
    support_eq := hsupport
    constant_approximation := (exists_cosineZonoidApproximation constant hconstant).some
    shifted_approximation := (exists_cosineZonoidApproximation shifted hshifted').some }⟩

theorem isSmoothCenteredCosineBody_of_density {n : ℕ}
    (body : ConvexBody (E n)) (density : C(UnitSphere n, ℝ)) (offset : ℝ)
    (hoffset : 0 ≤ offset)
    (hshifted : ∀ direction, 0 ≤ offset + density direction)
    (hsupport : ∀ functional : StrongDual ℝ (E n),
      convexBodyDualSupport body functional =
        sphereCosineTransform density functional) :
    IsSmoothCenteredCosineBody body :=
  ⟨density, offset, hoffset, hshifted, hsupport⟩

theorem IsSmoothCenteredCosineBody.exists_certificate {n : ℕ}
    {body : ConvexBody (E n)} (hbody : IsSmoothCenteredCosineBody body) :
    Nonempty (SmoothCenteredCosineCertificate body) := by
  obtain ⟨density, offset, hoffset, hshifted, hsupport⟩ := hbody
  exact exists_smoothCenteredCosineCertificate_of_density
    body density offset hoffset hshifted hsupport

theorem IsSmoothCenteredCosineBody.exists_zonoid_difference {n : ℕ}
    {body : ConvexBody (E n)} (hbody : IsSmoothCenteredCosineBody body) :
    ∃ first second : ConvexBody (E n),
      IsZonoidBody first ∧ IsZonoidBody second ∧ body + first = second :=
  hbody.exists_certificate.some.exists_zonoid_difference

theorem normalizeSimpleValuation_smoothCenteredCosine_eq_zero {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (body : ConvexBody (E (n + 1)))
    (hbody : IsSmoothCenteredCosineBody body) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body = 0 := by
  obtain ⟨first, second, hfirst, hsecond, hadd⟩ :=
    hbody.exists_zonoid_difference
  calc
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body =
        (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
          (body + first) := by
      exact (normalizeSimpleValuation_add_zonoid_eq
        hlower f hsimple body first hfirst).symm
    _ = (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) second := by
      rw [hadd]
    _ = 0 := normalizeSimpleValuation_zonoid_eq_zero
      hlower f hsimple second hsecond

theorem normalizeSimpleValuation_smoothCenteredCosineApproximable_eq_zero
    {n : ℕ} (hlower : NormalizedSimpleClassification n)
    (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (body : ConvexBody (E (n + 1)))
    (hbody : IsSmoothCenteredCosineApproximable body) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body = 0 := by
  obtain ⟨approximants, hsmooth, happroximants⟩ := hbody
  have hvalues : Tendsto
      (fun index =>
        (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
          (approximants index))
      atTop
      (𝓝 ((normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body)) :=
    (normalizeSimpleValuation f).2.1.continuousAt.tendsto.comp happroximants
  have hzero :
      (fun index =>
        (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
          (approximants index)) = (fun _ => 0) := by
    funext index
    exact normalizeSimpleValuation_smoothCenteredCosine_eq_zero
      hlower f hsimple (approximants index) (hsmooth index)
  rw [hzero] at hvalues
  exact tendsto_nhds_unique hvalues tendsto_const_nhds

end Submission
