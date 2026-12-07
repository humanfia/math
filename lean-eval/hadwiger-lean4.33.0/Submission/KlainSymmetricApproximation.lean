import Submission.KlainCosineApproximation
import Submission.PolytopeApproximation
import Submission.SupportReconstruction

open LeanEval.ConvexGeometry
open Filter MeasureTheory
open scoped Classical NNReal Pointwise Topology

namespace Submission

theorem exists_dualSupport_lipschitz {n : ℕ}
    (body : ConvexBody (E n)) :
    ∃ constant : ℝ≥0, LipschitzWith constant (convexBodyDualSupport body) := by
  obtain ⟨bound, hbound⟩ := body.isCompact.isBounded.exists_norm_le
  obtain ⟨point, hpoint⟩ := body.nonempty
  have hbound_nonnegative : 0 ≤ bound :=
    (norm_nonneg point).trans (hbound point hpoint)
  let constant : ℝ≥0 := ⟨bound, hbound_nonnegative⟩
  refine ⟨constant, LipschitzWith.of_dist_le_mul fun first second => ?_⟩
  rw [Real.dist_eq]
  apply (abs_le.mpr ?_)
  constructor
  · have hsupport := le_convexBodyDualSupport body first
      (convexBodySupportPoint_mem body second)
    have heval :
        (second - first) (convexBodySupportPoint body second) ≤
          ‖second - first‖ *
            ‖convexBodySupportPoint body second‖ := by
      exact le_trans (le_abs_self _)
        ((second - first).le_opNorm _)
    have hopposite :
        convexBodyDualSupport body second -
            convexBodyDualSupport body first ≤
          (constant : ℝ) * dist first second := by
      calc
        convexBodyDualSupport body second -
            convexBodyDualSupport body first
      _ ≤ second (convexBodySupportPoint body second) -
          first (convexBodySupportPoint body second) := by
        exact sub_le_sub_left hsupport _
      _ = (second - first) (convexBodySupportPoint body second) := by simp
      _ ≤ ‖second - first‖ *
          ‖convexBodySupportPoint body second‖ := heval
      _ ≤ ‖second - first‖ * bound :=
        mul_le_mul_of_nonneg_left
          (hbound _ (convexBodySupportPoint_mem body second)) (norm_nonneg _)
      _ = (constant : ℝ) * dist first second := by
        change ‖second - first‖ * bound = bound * dist first second
        rw [dist_eq_norm]
        simp only [norm_sub_rev]
        ring
    linarith
  · have hsupport := le_convexBodyDualSupport body second
      (convexBodySupportPoint_mem body first)
    have heval :
        (first - second) (convexBodySupportPoint body first) ≤
          ‖first - second‖ *
            ‖convexBodySupportPoint body first‖ := by
      exact le_trans (le_abs_self _)
        ((first - second).le_opNorm _)
    calc
      convexBodyDualSupport body first - convexBodyDualSupport body second ≤
          first (convexBodySupportPoint body first) -
            second (convexBodySupportPoint body first) := by
        exact sub_le_sub_left hsupport _
      _ = (first - second) (convexBodySupportPoint body first) := by simp
      _ ≤ ‖first - second‖ *
          ‖convexBodySupportPoint body first‖ := heval
      _ ≤ ‖first - second‖ * bound :=
        mul_le_mul_of_nonneg_left
          (hbound _ (convexBodySupportPoint_mem body first)) (norm_nonneg _)
      _ = (constant : ℝ) * dist first second := by
        change ‖first - second‖ * bound = bound * dist first second
        rw [dist_eq_norm]
        ring

theorem continuous_convexBodyDualSupport_functional {n : ℕ}
    (body : ConvexBody (E n)) :
    Continuous (convexBodyDualSupport body) :=
  (exists_dualSupport_lipschitz body).choose_spec.continuous

noncomputable def convexBodySphereSupport {n : ℕ}
    (body : ConvexBody (E n)) : C(UnitSphere n, ℝ) where
  toFun direction := convexBodyDualSupport body
    ((InnerProductSpace.toDual ℝ (E n)) direction.1)
  continuous_toFun :=
    (continuous_convexBodyDualSupport_functional body).comp
      ((InnerProductSpace.toDual ℝ (E n)).continuous.comp continuous_subtype_val)

@[simp] theorem convexBodySphereSupport_apply {n : ℕ}
    (body : ConvexBody (E n)) (direction : UnitSphere n) :
    convexBodySphereSupport body direction =
      convexBodyDualSupport body
        ((InnerProductSpace.toDual ℝ (E n)) direction.1) :=
  rfl

noncomputable def unitSphereNeg {n : ℕ} (direction : UnitSphere n) :
    UnitSphere n :=
  ⟨-direction.1, by
    apply mem_sphere_zero_iff_norm.mpr
    simpa only [norm_neg] using mem_sphere_zero_iff_norm.mp direction.2⟩

@[simp] theorem unitSphereNeg_coe {n : ℕ} (direction : UnitSphere n) :
    (unitSphereNeg direction : E n) = -direction.1 :=
  rfl

theorem convexBodySphereSupport_neg {n : ℕ}
    (body : ConvexBody (E n)) (hbody : negBody body = body)
    (direction : UnitSphere n) :
    convexBodySphereSupport body (unitSphereNeg direction) =
      convexBodySphereSupport body direction := by
  rw [convexBodySphereSupport_apply, convexBodySphereSupport_apply,
    unitSphereNeg_coe, map_neg, ← convexBodyDualSupport_negBody, hbody]

noncomputable def sphereTent {n : ℕ} (center : UnitSphere n)
    (radius : ℝ) : C(UnitSphere n, ℝ) where
  toFun direction := max 0 (radius - dist direction center)
  continuous_toFun := by fun_prop

@[simp] theorem sphereTent_apply {n : ℕ} (center : UnitSphere n)
    (radius : ℝ) (direction : UnitSphere n) :
    sphereTent center radius direction =
      max 0 (radius - dist direction center) :=
  rfl

theorem sphereTent_nonnegative {n : ℕ} (center : UnitSphere n)
    (radius : ℝ) (direction : UnitSphere n) :
    0 ≤ sphereTent center radius direction :=
  le_max_left _ _

theorem sphereTent_integrable {n : ℕ} (center : UnitSphere n)
    (radius : ℝ) :
    Integrable (sphereTent center radius) (sphereSurfaceMeasure n) := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure n) := by
    unfold sphereSurfaceMeasure
    infer_instance
  exact integrableOn_univ.mp
    ((sphereTent center radius).continuous.continuousOn.integrableOn_compact
      (μ := sphereSurfaceMeasure n) isCompact_univ)

noncomputable def sphereTentMass {n : ℕ} (center : UnitSphere n)
    (radius : ℝ) : ℝ :=
  ∫ direction, sphereTent center radius direction ∂sphereSurfaceMeasure n

theorem sphereTentMass_pos {n : ℕ} (center : UnitSphere (n + 1))
    {radius : ℝ} (hradius : 0 < radius) :
    0 < sphereTentMass center radius := by
  letI : (sphereSurfaceMeasure (n + 1)).IsOpenPosMeasure := by
    unfold sphereSurfaceMeasure
    infer_instance
  apply integral_pos_of_integrable_nonneg_nonzero
    (sphereTent center radius).continuous
    (sphereTent_integrable center radius)
    (fun direction => sphereTent_nonnegative center radius direction)
  rw [sphereTent_apply, dist_self, sub_zero, max_eq_right hradius.le]
  exact hradius.ne'

noncomputable def sphereApproximationRadius (index : ℕ) : ℝ :=
  1 / ((index : ℝ) + 1)

theorem sphereApproximationRadius_pos (index : ℕ) :
    0 < sphereApproximationRadius index := by
  unfold sphereApproximationRadius
  positivity

theorem tendsto_sphereApproximationRadius :
    Tendsto sphereApproximationRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def unitDirection {n : ℕ} (vector : E (n + 1))
    (hvector : vector ≠ 0) : UnitSphere (n + 1) :=
  ⟨‖vector‖⁻¹ • vector, by
    apply mem_sphere_zero_iff_norm.mpr
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvector)⟩

theorem norm_smul_unitDirection {n : ℕ} (vector : E (n + 1))
    (hvector : vector ≠ 0) :
    ‖vector‖ • (unitDirection vector hvector : E (n + 1)) = vector := by
  change ‖vector‖ • (‖vector‖⁻¹ • vector) = vector
  rw [← mul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hvector), one_smul]

noncomputable def spherePointDensity {n : ℕ} (vector : E (n + 1))
    (hvector : vector ≠ 0) (index : ℕ) : C(UnitSphere (n + 1), ℝ) :=
  (‖vector‖ / sphereTentMass (unitDirection vector hvector)
    (sphereApproximationRadius index)) •
      sphereTent (unitDirection vector hvector) (sphereApproximationRadius index)

theorem spherePointDensity_nonnegative {n : ℕ} (vector : E (n + 1))
    (hvector : vector ≠ 0) (index : ℕ) (direction : UnitSphere (n + 1)) :
    0 ≤ spherePointDensity vector hvector index direction := by
  apply mul_nonneg
  · exact div_nonneg (norm_nonneg vector)
      (sphereTentMass_pos _ (sphereApproximationRadius_pos index)).le
  · exact sphereTent_nonnegative _ _ _

theorem integral_spherePointDensity {n : ℕ} (vector : E (n + 1))
    (hvector : vector ≠ 0) (index : ℕ) :
    ∫ direction, spherePointDensity vector hvector index direction
        ∂sphereSurfaceMeasure (n + 1) = ‖vector‖ := by
  rw [spherePointDensity]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul,
    sphereTentMass]
  exact div_mul_cancel₀ _
    (sphereTentMass_pos _ (sphereApproximationRadius_pos index)).ne'

noncomputable def centeredSegmentBody {n : ℕ} (vector : E n) :
    ConvexBody (E n) :=
  segmentBody vector + segmentBody (-vector)

theorem convexBodyDualSupport_centeredSegmentBody {n : ℕ}
    (vector : E n) (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (centeredSegmentBody vector) functional =
      |functional vector| := by
  rw [centeredSegmentBody, convexBodyDualSupport_add,
    convexBodyDualSupport_segmentBody, convexBodyDualSupport_segmentBody,
    map_neg]
  rcases le_total 0 (functional vector) with hnonnegative | hnonpositive
  · rw [max_eq_right hnonnegative, max_eq_left (neg_nonpos.mpr hnonnegative),
      abs_of_nonneg hnonnegative, add_zero]
  · rw [max_eq_left hnonpositive, max_eq_right (neg_nonneg.mpr hnonpositive),
      abs_of_nonpos hnonpositive, zero_add]

theorem abs_sphereCosineTransform_spherePointDensity_sub {n : ℕ}
    (vector : E (n + 1)) (hvector : vector ≠ 0) (index : ℕ)
    (functional : StrongDual ℝ (E (n + 1))) :
    abs (sphereCosineTransform (spherePointDensity vector hvector index) functional -
        |functional vector|) ≤
      ‖functional‖ * ‖vector‖ * sphereApproximationRadius index := by
  let center := unitDirection vector hvector
  let radius := sphereApproximationRadius index
  let tent := sphereTent center radius
  let mass := sphereTentMass center radius
  let scale := ‖vector‖ / mass
  have hradius : 0 < radius := sphereApproximationRadius_pos index
  have hmass : 0 < mass := sphereTentMass_pos center hradius
  have hmass_ne : mass ≠ 0 := hmass.ne'
  have hscale : 0 ≤ scale := div_nonneg (norm_nonneg vector) hmass.le
  have hfirst : Integrable
      (fun direction : UnitSphere (n + 1) =>
        |functional direction.1| * tent direction)
      (sphereSurfaceMeasure (n + 1)) :=
    sphereCosineIntegrable tent functional
  have hsecond : Integrable
      (fun direction : UnitSphere (n + 1) =>
        |functional center.1| * tent direction)
      (sphereSurfaceMeasure (n + 1)) :=
    (sphereTent_integrable center radius).const_mul _
  have hdominating : Integrable
      (fun direction : UnitSphere (n + 1) =>
        ‖functional‖ * radius * tent direction)
      (sphereSurfaceMeasure (n + 1)) :=
    (sphereTent_integrable center radius).const_mul _
  have hpointwise : ∀ direction : UnitSphere (n + 1),
      ‖(|functional direction.1| - |functional center.1|) * tent direction‖ ≤
        ‖functional‖ * radius * tent direction := by
    intro direction
    by_cases hnear : dist direction center < radius
    · have habs :
          abs (|functional direction.1| - |functional center.1|) ≤
            ‖functional‖ * radius := by
        calc
          abs (|functional direction.1| - |functional center.1|) ≤
              |functional direction.1 - functional center.1| :=
            abs_abs_sub_abs_le_abs_sub _ _
          _ = |functional (direction.1 - center.1)| := by rw [map_sub]
          _ ≤ ‖functional‖ * ‖direction.1 - center.1‖ :=
            functional.le_opNorm _
          _ = ‖functional‖ * dist direction center := by
            congr 1
          _ ≤ ‖functional‖ * radius :=
            mul_le_mul_of_nonneg_left hnear.le (norm_nonneg functional)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sphereTent_nonnegative _ _ _)]
      exact mul_le_mul_of_nonneg_right habs (sphereTent_nonnegative _ _ _)
    · have hzero : tent direction = 0 := by
        change max 0 (radius - dist direction center) = 0
        rw [max_eq_left]
        exact sub_nonpos.mpr (le_of_not_gt hnear)
      simp [hzero]
  have hintegralBound :
      ‖∫ direction,
          (|functional direction.1| - |functional center.1|) * tent direction
            ∂sphereSurfaceMeasure (n + 1)‖ ≤
        ∫ direction, ‖functional‖ * radius * tent direction
          ∂sphereSurfaceMeasure (n + 1) :=
    norm_integral_le_of_norm_le hdominating (Eventually.of_forall hpointwise)
  have htarget :
      |functional vector| =
        scale *
          ∫ direction, |functional center.1| * tent direction
            ∂sphereSurfaceMeasure (n + 1) := by
    have hvectorEval :
        functional vector = ‖vector‖ * functional center.1 := by
      calc
        functional vector =
            functional (‖vector‖ • (unitDirection vector hvector : E (n + 1))) := by
          rw [norm_smul_unitDirection]
        _ = ‖vector‖ * functional center.1 := by
          rw [map_smul, smul_eq_mul]
    rw [hvectorEval, abs_mul, abs_norm, integral_const_mul]
    change ‖vector‖ * |functional center.1| =
      scale * (|functional center.1| * mass)
    change ‖vector‖ * |functional center.1| =
      (‖vector‖ / mass) * (|functional center.1| * mass)
    field_simp
  change abs ((∫ direction,
      |functional direction.1| *
        spherePointDensity vector hvector index direction
        ∂sphereSurfaceMeasure (n + 1)) - |functional vector|) ≤ _
  change abs ((∫ direction,
      |functional direction.1| * (scale * tent direction)
        ∂sphereSurfaceMeasure (n + 1)) - |functional vector|) ≤ _
  have hintegralScale :
      (∫ direction,
        |functional direction.1| * (scale * tent direction)
          ∂sphereSurfaceMeasure (n + 1)) =
        scale *
          ∫ direction, |functional direction.1| * tent direction
            ∂sphereSurfaceMeasure (n + 1) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with direction
    ring
  rw [hintegralScale, htarget, ← mul_sub, ← integral_sub hfirst hsecond]
  calc
    abs (scale *
        ∫ direction,
          (|functional direction.1| * tent direction -
            |functional center.1| * tent direction)
            ∂sphereSurfaceMeasure (n + 1)) =
        scale *
          ‖∫ direction,
            (|functional direction.1| - |functional center.1|) * tent direction
              ∂sphereSurfaceMeasure (n + 1)‖ := by
      rw [abs_mul, abs_of_nonneg hscale, Real.norm_eq_abs]
      congr 2
      apply integral_congr_ae
      filter_upwards with direction
      ring
    _ ≤ scale *
        ∫ direction, ‖functional‖ * radius * tent direction
          ∂sphereSurfaceMeasure (n + 1) :=
      mul_le_mul_of_nonneg_left hintegralBound hscale
    _ = ‖functional‖ * ‖vector‖ * sphereApproximationRadius index := by
      rw [integral_const_mul]
      change scale * (‖functional‖ * radius * mass) =
        ‖functional‖ * ‖vector‖ * radius
      change (‖vector‖ / mass) * (‖functional‖ * radius * mass) =
        ‖functional‖ * ‖vector‖ * radius
      field_simp

noncomputable def spherePointCosineApproximation {n : ℕ}
    (vector : E (n + 1)) (hvector : vector ≠ 0) (index : ℕ) :
    CosineZonoidApproximation (spherePointDensity vector hvector index) :=
  (exists_cosineZonoidApproximation (spherePointDensity vector hvector index)
    (spherePointDensity_nonnegative vector hvector index)).some

noncomputable def smoothCenteredSegmentApproximation {n : ℕ}
    (vector : E (n + 1)) (hvector : vector ≠ 0) (index : ℕ) :
    ConvexBody (E (n + 1)) :=
  (spherePointCosineApproximation vector hvector index).body

theorem smoothCenteredSegmentApproximation_isSmooth {n : ℕ}
    (vector : E (n + 1)) (hvector : vector ≠ 0) (index : ℕ) :
    IsSmoothCenteredCosineBody
      (smoothCenteredSegmentApproximation vector hvector index) := by
  apply isSmoothCenteredCosineBody_of_density
    (smoothCenteredSegmentApproximation vector hvector index)
    (spherePointDensity vector hvector index) 0 le_rfl
  · intro direction
    simpa only [zero_add] using
      spherePointDensity_nonnegative vector hvector index direction
  · exact (spherePointCosineApproximation vector hvector index).support_eq

theorem dist_smoothCenteredSegmentApproximation_le {n : ℕ}
    (vector : E (n + 1)) (hvector : vector ≠ 0) (index : ℕ) :
    dist (smoothCenteredSegmentApproximation vector hvector index)
      (centeredSegmentBody vector) ≤
        ‖vector‖ * sphereApproximationRadius index := by
  apply dist_convexBody_le_of_dualSupport_le _ _
    (‖vector‖ * sphereApproximationRadius index)
    (mul_nonneg (norm_nonneg vector) (sphereApproximationRadius_pos index).le)
  · intro functional
    have herror := abs_sphereCosineTransform_spherePointDensity_sub
      vector hvector index functional
    rw [smoothCenteredSegmentApproximation,
      (spherePointCosineApproximation vector hvector index).support_eq,
      convexBodyDualSupport_centeredSegmentBody]
    rw [abs_le] at herror
    nlinarith [norm_nonneg functional]
  · intro functional
    have herror := abs_sphereCosineTransform_spherePointDensity_sub
      vector hvector index functional
    rw [smoothCenteredSegmentApproximation,
      (spherePointCosineApproximation vector hvector index).support_eq,
      convexBodyDualSupport_centeredSegmentBody]
    rw [abs_le] at herror
    nlinarith [norm_nonneg functional]

theorem centeredSegmentBody_isSmoothCenteredCosineApproximable {n : ℕ}
    (vector : E (n + 1)) :
    IsSmoothCenteredCosineApproximable (centeredSegmentBody vector) := by
  by_cases hvector : vector = 0
  · subst vector
    apply IsSmoothCenteredCosineBody.isApproximable
    apply isSmoothCenteredCosineBody_of_density
      (centeredSegmentBody (0 : E (n + 1)))
      (0 : C(UnitSphere (n + 1), ℝ)) 0 le_rfl
    · intro direction
      simp
    · intro functional
      rw [convexBodyDualSupport_centeredSegmentBody]
      simp [sphereCosineTransform]
  · refine ⟨smoothCenteredSegmentApproximation vector hvector,
      smoothCenteredSegmentApproximation_isSmooth vector hvector, ?_⟩
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
      (dist_smoothCenteredSegmentApproximation_le vector hvector)
    simpa only [mul_zero] using
      tendsto_sphereApproximationRadius.const_mul ‖vector‖

theorem isSmoothCenteredCosineBody_zero (n : ℕ) :
    IsSmoothCenteredCosineBody (0 : ConvexBody (E n)) := by
  apply isSmoothCenteredCosineBody_of_density
    (0 : ConvexBody (E n)) (0 : C(UnitSphere n, ℝ)) 0 le_rfl
  · intro direction
    simp
  · intro functional
    simp [sphereCosineTransform]

theorem IsSmoothCenteredCosineBody.add {n : ℕ}
    {first second : ConvexBody (E n)}
    (hfirst : IsSmoothCenteredCosineBody first)
    (hsecond : IsSmoothCenteredCosineBody second) :
    IsSmoothCenteredCosineBody (first + second) := by
  obtain ⟨firstDensity, firstOffset, hfirstOffset,
    hfirstNonnegative, hfirstSupport⟩ := hfirst
  obtain ⟨secondDensity, secondOffset, hsecondOffset,
    hsecondNonnegative, hsecondSupport⟩ := hsecond
  refine ⟨firstDensity + secondDensity, firstOffset + secondOffset,
    add_nonneg hfirstOffset hsecondOffset, ?_, ?_⟩
  · intro direction
    simp only [ContinuousMap.add_apply]
    nlinarith [hfirstNonnegative direction, hsecondNonnegative direction]
  · intro functional
    rw [convexBodyDualSupport_add, hfirstSupport, hsecondSupport,
      sphereCosineTransform_add]

theorem dist_add_convexBody_le_add {n : ℕ}
    (first second first' second' : ConvexBody (E n)) :
    dist (first + second) (first' + second') ≤
      dist first first' + dist second second' := by
  calc
    dist (first + second) (first' + second') ≤
        dist (first + second) (first' + second) +
          dist (first' + second) (first' + second') :=
      dist_triangle _ _ _
    _ ≤ dist first first' + dist second second' := by
      apply add_le_add
      · simpa only [add_comm] using
          dist_const_add_convexBody_le second first first'
      · exact dist_const_add_convexBody_le first' second second'

theorem IsSmoothCenteredCosineApproximable.add {n : ℕ}
    {first second : ConvexBody (E n)}
    (hfirst : IsSmoothCenteredCosineApproximable first)
    (hsecond : IsSmoothCenteredCosineApproximable second) :
    IsSmoothCenteredCosineApproximable (first + second) := by
  obtain ⟨firstApproximants, hfirstSmooth, hfirstTendsto⟩ := hfirst
  obtain ⟨secondApproximants, hsecondSmooth, hsecondTendsto⟩ := hsecond
  refine ⟨fun index => firstApproximants index + secondApproximants index,
    fun index => (hfirstSmooth index).add (hsecondSmooth index), ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hfirstDist : Tendsto (fun index => dist (firstApproximants index) first)
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hfirstTendsto
  have hsecondDist : Tendsto (fun index => dist (secondApproximants index) second)
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hsecondTendsto
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun index => dist_add_convexBody_le_add
      (firstApproximants index) (secondApproximants index) first second)
  simpa only [zero_add] using hfirstDist.add hsecondDist

noncomputable def addCenteredSegments {n : ℕ} :
    List (E (n + 1)) → ConvexBody (E (n + 1))
  | [] => 0
  | vector :: vectors => centeredSegmentBody vector + addCenteredSegments vectors

@[simp] theorem addCenteredSegments_nil {n : ℕ} :
    addCenteredSegments ([] : List (E (n + 1))) = 0 :=
  rfl

@[simp] theorem addCenteredSegments_cons {n : ℕ}
    (vector : E (n + 1)) (vectors : List (E (n + 1))) :
    addCenteredSegments (vector :: vectors) =
      centeredSegmentBody vector + addCenteredSegments vectors :=
  rfl

theorem addCenteredSegments_isSmoothCenteredCosineApproximable {n : ℕ}
    (vectors : List (E (n + 1))) :
    IsSmoothCenteredCosineApproximable (addCenteredSegments vectors) := by
  induction vectors with
  | nil =>
      exact (isSmoothCenteredCosineBody_zero (n + 1)).isApproximable
  | cons vector vectors ih =>
      exact (centeredSegmentBody_isSmoothCenteredCosineApproximable vector).add ih

noncomputable def symmetrizedVertices {n : ℕ}
    (vertices : Finset (E n)) : Finset (E n) :=
  vertices ∪ -vertices

theorem symmetrizedVertices_nonempty {n : ℕ} {vertices : Finset (E n)}
    (hvertices : vertices.Nonempty) :
    (symmetrizedVertices vertices).Nonempty :=
  hvertices.mono Finset.subset_union_left

noncomputable def symmetrizedPolytopeBody {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) :
    ConvexBody (E n) :=
  polytopeBody (symmetrizedVertices vertices)
    (symmetrizedVertices_nonempty hvertices)

@[simp] theorem coe_symmetrizedPolytopeBody {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) :
    (symmetrizedPolytopeBody vertices hvertices : Set (E n)) =
      convexHull ℝ (symmetrizedVertices vertices : Set (E n)) :=
  rfl

theorem polytopeBody_subset_symmetrizedPolytopeBody {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) :
    polytopeBody vertices hvertices ≤
      symmetrizedPolytopeBody vertices hvertices := by
  change convexHull ℝ (vertices : Set (E n)) ⊆
    convexHull ℝ (symmetrizedVertices vertices : Set (E n))
  exact convexHull_mono (by
    intro point hpoint
    exact Finset.subset_union_left hpoint)

theorem neg_symmetrizedVertices {n : ℕ} (vertices : Finset (E n)) :
    -symmetrizedVertices vertices = symmetrizedVertices vertices := by
  ext point
  constructor
  · intro hpoint
    rw [Finset.mem_neg] at hpoint
    obtain ⟨original, horiginal, hneg⟩ := hpoint
    rw [symmetrizedVertices, Finset.mem_union] at horiginal ⊢
    rcases horiginal with horiginal | horiginal
    · right
      rw [Finset.mem_neg]
      exact ⟨original, horiginal, hneg⟩
    · rw [Finset.mem_neg] at horiginal
      obtain ⟨source, hsource, hsourceEq⟩ := horiginal
      left
      rw [← hneg, ← hsourceEq, neg_neg]
      exact hsource
  · intro hpoint
    rw [symmetrizedVertices, Finset.mem_union] at hpoint
    rw [Finset.mem_neg]
    refine ⟨-point, ?_, by simp⟩
    rw [symmetrizedVertices, Finset.mem_union]
    rcases hpoint with hpoint | hpoint
    · right
      exact Finset.neg_mem_neg hpoint
    · rw [Finset.mem_neg] at hpoint
      obtain ⟨source, hsource, hsourceEq⟩ := hpoint
      left
      rw [← hsourceEq, neg_neg]
      exact hsource

theorem negBody_symmetrizedPolytopeBody {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) :
    negBody (symmetrizedPolytopeBody vertices hvertices) =
      symmetrizedPolytopeBody vertices hvertices := by
  apply ConvexBody.ext
  rw [coe_negBody, coe_symmetrizedPolytopeBody,
    ← convexHull_neg, ← Finset.coe_neg, neg_symmetrizedVertices]

noncomputable def symmetrizedVertexSupport {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (functional : StrongDual ℝ (E n)) : ℝ :=
  vertices.sup' hvertices (fun vertex => |functional vertex|)

theorem abs_functional_le_symmetrizedVertexSupport {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (functional : StrongDual ℝ (E n)) {vertex : E n}
    (hvertex : vertex ∈ vertices) :
    |functional vertex| ≤
      symmetrizedVertexSupport vertices hvertices functional :=
  Finset.le_sup' (fun point => |functional point|) hvertex

theorem convexBodyDualSupport_symmetrizedPolytopeBody {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (functional : StrongDual ℝ (E n)) :
    convexBodyDualSupport (symmetrizedPolytopeBody vertices hvertices) functional =
      symmetrizedVertexSupport vertices hvertices functional := by
  apply le_antisymm
  · have hverticesLe : (symmetrizedVertices vertices : Set (E n)) ⊆
        {point | functional point ≤
          symmetrizedVertexSupport vertices hvertices functional} := by
      intro point hpoint
      change point ∈ symmetrizedVertices vertices at hpoint
      rw [symmetrizedVertices, Finset.mem_union] at hpoint
      rcases hpoint with hpoint | hpoint
      · exact (le_abs_self _).trans
          (abs_functional_le_symmetrizedVertexSupport
            vertices hvertices functional hpoint)
      · rw [Finset.mem_neg] at hpoint
        obtain ⟨original, horiginal, rfl⟩ := hpoint
        change functional (-original) ≤
          symmetrizedVertexSupport vertices hvertices functional
        rw [map_neg]
        exact (neg_le_abs _).trans
          (abs_functional_le_symmetrizedVertexSupport
            vertices hvertices functional horiginal)
    have hhalfspace : Convex ℝ
        {point : E n | functional point ≤
          symmetrizedVertexSupport vertices hvertices functional} := by
      exact (convex_Iic
        (symmetrizedVertexSupport vertices hvertices functional)).linear_preimage
          functional.toLinearMap
    have hsupportPoint :
        convexBodySupportPoint (symmetrizedPolytopeBody vertices hvertices) functional ∈
          {point : E n | functional point ≤
            symmetrizedVertexSupport vertices hvertices functional} := by
      apply convexHull_min hverticesLe hhalfspace
      change convexBodySupportPoint
          (symmetrizedPolytopeBody vertices hvertices) functional ∈
        (symmetrizedPolytopeBody vertices hvertices : Set (E n))
      exact convexBodySupportPoint_mem _ _
    exact hsupportPoint
  · apply (Finset.sup'_le_iff hvertices
      (fun vertex => |functional vertex|)).mpr
    intro vertex hvertex
    apply abs_le.mpr
    constructor
    · have hnegative : -vertex ∈
          symmetrizedPolytopeBody vertices hvertices := by
        apply vertex_mem_polytopeBody (symmetrizedVertices_nonempty hvertices)
        rw [symmetrizedVertices, Finset.mem_union]
        exact Or.inr (Finset.neg_mem_neg hvertex)
      have hle := le_convexBodyDualSupport
        (symmetrizedPolytopeBody vertices hvertices) functional hnegative
      rw [map_neg] at hle
      linarith
    · have hpositive : vertex ∈
          symmetrizedPolytopeBody vertices hvertices := by
        apply vertex_mem_polytopeBody (symmetrizedVertices_nonempty hvertices)
        exact Finset.subset_union_left hvertex
      exact le_convexBodyDualSupport
        (symmetrizedPolytopeBody vertices hvertices) functional hpositive


noncomputable def finiteLpCardFactor {n : ℕ} (vertices : Finset (E n))
    (index : ℕ) : ℝ :=
  (((vertices.card : ℝ≥0) ^ (1 / finiteLpExponent index).toReal : ℝ≥0) : ℝ)

theorem symmetrizedVertexSupport_le_finiteLp {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (index : ℕ) (functional : StrongDual ℝ (E n)) :
    symmetrizedVertexSupport vertices hvertices functional ≤
      ‖finiteLpEvaluation vertices index functional‖ := by
  apply (Finset.sup'_le_iff hvertices (fun vertex => |functional vertex|)).mpr
  intro vertex hvertex
  let vertex' : vertices := ⟨vertex, hvertex⟩
  have hle := PiLp.norm_apply_le
    (finiteLpEvaluation vertices index functional) vertex'
  simpa only [finiteLpEvaluation_apply, Real.norm_eq_abs, vertex'] using hle

theorem finiteLp_le_cardFactor_mul_symmetrizedVertexSupport {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (index : ℕ) (functional : StrongDual ℝ (E n)) :
    ‖finiteLpEvaluation vertices index functional‖ ≤
      finiteLpCardFactor vertices index *
        symmetrizedVertexSupport vertices hvertices functional := by
  let values : vertices → ℝ := fun vertex => functional vertex.1
  have hmaxNonnegative : 0 ≤ symmetrizedVertexSupport vertices hvertices functional := by
    let vertex := hvertices.choose
    have hvertex := hvertices.choose_spec
    exact (abs_nonneg (functional vertex)).trans
      (abs_functional_le_symmetrizedVertexSupport vertices hvertices functional hvertex)
  have hvalues : ‖values‖ ≤ symmetrizedVertexSupport vertices hvertices functional := by
    apply (pi_norm_le_iff_of_nonneg hmaxNonnegative).mpr
    intro vertex
    simpa only [values, Real.norm_eq_abs] using
      abs_functional_le_symmetrizedVertexSupport vertices hvertices functional vertex.2
  have hlipschitz := (PiLp.lipschitzWith_toLp
    (p := finiteLpExponent index) (β := fun _ : vertices => ℝ)).norm_sub_le values 0
  have hlipschitz' : ‖finiteLpEvaluation vertices index functional‖ ≤
      finiteLpCardFactor vertices index * ‖values‖ := by
    have hzero : WithLp.toLp (finiteLpExponent index)
        (0 : vertices → ℝ) = 0 := rfl
    rw [hzero, sub_zero] at hlipschitz
    change ‖WithLp.toLp (finiteLpExponent index) values‖ ≤
      finiteLpCardFactor vertices index * ‖values‖
    simpa [finiteLpCardFactor] using hlipschitz
  have hfactor : 0 ≤ finiteLpCardFactor vertices index := by
    unfold finiteLpCardFactor
    positivity
  exact hlipschitz'.trans
    (mul_le_mul_of_nonneg_left hvalues hfactor)


theorem tendsto_finiteLpCardFactor_one {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) :
    Tendsto (finiteLpCardFactor vertices) atTop (𝓝 1) := by
  have hexponent : Tendsto
      (fun index : ℕ => (1 / finiteLpExponent index).toReal)
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun index : ℕ => 1 / ((index : ℝ) + 1))
        atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hscaled : Tendsto
        (fun index : ℕ => (1 / 2 : ℝ) * (1 / ((index : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds.mul hbase : Tendsto
          (fun index : ℕ => (1 / 2 : ℝ) * (1 / ((index : ℝ) + 1)))
          atTop (𝓝 ((1 / 2 : ℝ) * 0)))
    convert hscaled using 1
    · funext index
      have hexponentValue : (finiteLpExponent index).toReal =
          (2 * (index + 1) : ℕ) := by
        exact ENNReal.toReal_natCast _
      rw [ENNReal.toReal_div]
      rw [ENNReal.toReal_one, hexponentValue]
      norm_num
      ring
  have hcardPositive : (0 : ℝ) < vertices.card := by
    exact_mod_cast hvertices.card_pos
  have hrpow := tendsto_const_nhds.rpow hexponent
    (Or.inl (ne_of_gt hcardPositive))
  have hfunctions : finiteLpCardFactor vertices =
      (fun index => (vertices.card : ℝ) ^
        (1 / finiteLpExponent index).toReal) := by
    funext index
    unfold finiteLpCardFactor
    rw [NNReal.coe_rpow]
    norm_cast
  rw [hfunctions]
  simpa only [Real.rpow_zero] using hrpow



noncomputable def symmetrizedVertexRadius {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) : ℝ :=
  vertices.sup' hvertices norm

theorem norm_le_symmetrizedVertexRadius {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    {vertex : E n} (hvertex : vertex ∈ vertices) :
    ‖vertex‖ ≤ symmetrizedVertexRadius vertices hvertices :=
  Finset.le_sup' norm hvertex

theorem symmetrizedVertexRadius_nonnegative {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) :
    0 ≤ symmetrizedVertexRadius vertices hvertices := by
  let vertex := hvertices.choose
  exact (norm_nonneg vertex).trans
    (norm_le_symmetrizedVertexRadius vertices hvertices hvertices.choose_spec)

theorem symmetrizedVertexSupport_le_norm_mul_radius {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (functional : StrongDual ℝ (E n)) :
    symmetrizedVertexSupport vertices hvertices functional ≤
      ‖functional‖ * symmetrizedVertexRadius vertices hvertices := by
  apply (Finset.sup'_le_iff hvertices (fun vertex => |functional vertex|)).mpr
  intro vertex hvertex
  calc
    |functional vertex| ≤ ‖functional‖ * ‖vertex‖ :=
      functional.le_opNorm vertex
    _ ≤ ‖functional‖ * symmetrizedVertexRadius vertices hvertices :=
      mul_le_mul_of_nonneg_left
        (norm_le_symmetrizedVertexRadius vertices hvertices hvertex)
        (norm_nonneg functional)

noncomputable def finiteLpPolytopeError {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (index : ℕ) : ℝ :=
  (finiteLpCardFactor vertices index - 1) *
    symmetrizedVertexRadius vertices hvertices

theorem one_le_finiteLpCardFactor {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (index : ℕ) :
    1 ≤ finiteLpCardFactor vertices index := by
  unfold finiteLpCardFactor
  norm_cast
  apply NNReal.one_le_rpow
  · exact_mod_cast hvertices.card_pos
  · positivity

theorem finiteLpPolytopeError_nonnegative {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (index : ℕ) :
    0 ≤ finiteLpPolytopeError vertices hvertices index :=
  mul_nonneg (sub_nonneg.mpr (one_le_finiteLpCardFactor vertices hvertices index))
    (symmetrizedVertexRadius_nonnegative vertices hvertices)

theorem dist_finiteLpBody_symmetrizedPolytopeBody_le {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (index : ℕ) :
    dist (finiteLpBody vertices index)
      (symmetrizedPolytopeBody vertices hvertices) ≤
        finiteLpPolytopeError vertices hvertices index := by
  apply dist_convexBody_le_of_dualSupport_le _ _ _
    (finiteLpPolytopeError_nonnegative vertices hvertices index)
  · intro functional
    rw [convexBodyDualSupport_finiteLpBody,
      convexBodyDualSupport_symmetrizedPolytopeBody]
    have hlp := finiteLp_le_cardFactor_mul_symmetrizedVertexSupport
      vertices hvertices index functional
    have hsupport := symmetrizedVertexSupport_le_norm_mul_radius
      vertices hvertices functional
    have hfactor := sub_nonneg.mpr
      (one_le_finiteLpCardFactor vertices hvertices index)
    calc
      ‖finiteLpEvaluation vertices index functional‖ ≤
          finiteLpCardFactor vertices index *
            symmetrizedVertexSupport vertices hvertices functional := hlp
      _ = symmetrizedVertexSupport vertices hvertices functional +
          (finiteLpCardFactor vertices index - 1) *
            symmetrizedVertexSupport vertices hvertices functional := by ring
      _ ≤ symmetrizedVertexSupport vertices hvertices functional +
          (finiteLpCardFactor vertices index - 1) *
            (‖functional‖ * symmetrizedVertexRadius vertices hvertices) := by
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hsupport hfactor)
      _ = symmetrizedVertexSupport vertices hvertices functional +
          ‖functional‖ * finiteLpPolytopeError vertices hvertices index := by
        unfold finiteLpPolytopeError
        ring
  · intro functional
    rw [convexBodyDualSupport_finiteLpBody,
      convexBodyDualSupport_symmetrizedPolytopeBody]
    exact (symmetrizedVertexSupport_le_finiteLp
      vertices hvertices index functional).trans
        (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _)
          (finiteLpPolytopeError_nonnegative vertices hvertices index)))

theorem tendsto_finiteLpPolytopeError_zero {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) :
    Tendsto (finiteLpPolytopeError vertices hvertices) atTop (𝓝 0) := by
  have hfactor : Tendsto
      (fun index => finiteLpCardFactor vertices index - 1)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_finiteLpCardFactor_one vertices hvertices).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hmul := hfactor.mul
    (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => symmetrizedVertexRadius vertices hvertices) atTop
      (𝓝 (symmetrizedVertexRadius vertices hvertices)))
  change Tendsto
    (fun index => (finiteLpCardFactor vertices index - 1) *
      symmetrizedVertexRadius vertices hvertices) atTop (𝓝 0)
  simpa only [zero_mul] using hmul

theorem tendsto_finiteLpBody_symmetrizedPolytopeBody {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) :
    Tendsto (finiteLpBody vertices) atTop
      (𝓝 (symmetrizedPolytopeBody vertices hvertices)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (dist_finiteLpBody_symmetrizedPolytopeBody_le vertices hvertices)
  exact tendsto_finiteLpPolytopeError_zero vertices hvertices

theorem dist_mono_of_convexBody_subset {n : ℕ}
    {inner middle outer : ConvexBody (E n)}
    (hinner : inner ≤ middle) (hmiddle : middle ≤ outer) :
    dist middle outer ≤ dist inner outer := by
  change Metric.hausdorffDist (middle : Set (E n)) (outer : Set (E n)) ≤
    Metric.hausdorffDist (inner : Set (E n)) (outer : Set (E n))
  apply Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg
  · intro point hpoint
    exact ⟨point, hmiddle hpoint, by simp⟩
  · intro point hpoint
    obtain ⟨nearest, hnearest, hdist⟩ :=
      inner.isCompact.exists_infDist_eq_dist inner.nonempty point
    refine ⟨nearest, hinner hnearest, ?_⟩
    rw [← hdist, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hpoint
      ConvexBody.hausdorffEDist_ne_top

theorem symmetrizedPolytopeBody_subset_of_symmetric {n : ℕ}
    {body : ConvexBody (E n)} (hbody : negBody body = body)
    {vertices : Finset (E n)} (hvertices : vertices.Nonempty)
    (hsubset : polytopeBody vertices hvertices ≤ body) :
    symmetrizedPolytopeBody vertices hvertices ≤ body := by
  change convexHull ℝ (symmetrizedVertices vertices : Set (E n)) ⊆ body
  apply convexHull_min
  · intro point hpoint
    change point ∈ symmetrizedVertices vertices at hpoint
    rw [symmetrizedVertices, Finset.mem_union] at hpoint
    rcases hpoint with hpoint | hpoint
    · exact hsubset (vertex_mem_polytopeBody hvertices hpoint)
    · rw [Finset.mem_neg] at hpoint
      obtain ⟨original, horiginal, rfl⟩ := hpoint
      have horiginalBody : original ∈ body :=
        hsubset (vertex_mem_polytopeBody hvertices horiginal)
      have hnegative : -original ∈ negBody body := by
        change -original ∈ -(body : Set (E n))
        rw [Set.mem_neg, neg_neg]
        exact horiginalBody
      rwa [hbody] at hnegative
  · exact body.convex

def IsOriginSymmetricPolytopeBody {n : ℕ}
    (body : ConvexBody (E n)) : Prop :=
  IsPolytopeBody body ∧ negBody body = body

theorem IsSmoothCenteredCosineApproximable.tendsto {n : ℕ}
    {bodies : ℕ → ConvexBody (E n)} {body : ConvexBody (E n)}
    (hsmooth : ∀ index, IsSmoothCenteredCosineApproximable (bodies index))
    (hbodies : Tendsto bodies atTop (𝓝 body)) :
    IsSmoothCenteredCosineApproximable body := by
  have hexists : ∀ index : ℕ, ∃ approximant : ConvexBody (E n),
      IsSmoothCenteredCosineBody approximant ∧
        dist approximant (bodies index) < 1 / ((index : ℝ) + 1) := by
    intro index
    obtain ⟨approximants, hsmoothApproximants, happroximants⟩ := hsmooth index
    have hpositive : 0 < 1 / ((index : ℝ) + 1) := by positivity
    have heventually : ∀ᶠ innerIndex : ℕ in atTop,
        dist (approximants innerIndex) (bodies index) <
          1 / ((index : ℝ) + 1) :=
      (tendsto_iff_dist_tendsto_zero.mp happroximants).eventually
        (Iio_mem_nhds hpositive)
    obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp heventually
    exact ⟨approximants threshold, hsmoothApproximants threshold,
      hthreshold threshold le_rfl⟩
  choose approximants hsmoothApproximants hdist using hexists
  refine ⟨approximants, hsmoothApproximants, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbodyDist : Tendsto (fun index => dist (bodies index) body)
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hbodies
  have herror : Tendsto (fun index : ℕ => 1 / ((index : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound : ∀ index,
      dist (approximants index) body ≤
        1 / ((index : ℝ) + 1) + dist (bodies index) body := by
    intro index
    exact (dist_triangle _ (bodies index) body).trans
      (add_le_add (hdist index).le le_rfl)
  apply squeeze_zero (fun _ => dist_nonneg) hbound
  simpa only [zero_add] using herror.add hbodyDist

theorem exists_originSymmetricPolytopeBody_tendsto {n : ℕ}
    (body : ConvexBody (E n)) (hbody : negBody body = body) :
    ∃ approximants : ℕ → ConvexBody (E n),
      (∀ index, IsOriginSymmetricPolytopeBody (approximants index)) ∧
        Tendsto approximants atTop (𝓝 body) := by
  have hexists : ∀ index : ℕ, ∃ polytope : ConvexBody (E n),
      IsPolytopeBody polytope ∧ polytope ≤ body ∧
        dist polytope body < 1 / ((index : ℝ) + 1) := by
    intro index
    exact exists_isPolytopeBody_dist_lt body (by positivity)
  choose polytopes hpolytopes hsubset hdist using hexists
  choose vertices hvertices hpolytope using hpolytopes
  let approximants := fun index =>
    symmetrizedPolytopeBody (vertices index) (hvertices index)
  refine ⟨approximants, ?_, ?_⟩
  · intro index
    constructor
    · exact ⟨symmetrizedVertices (vertices index),
        symmetrizedVertices_nonempty (hvertices index), rfl⟩
    · exact negBody_symmetrizedPolytopeBody _ _
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have hdist : Tendsto (fun index => dist (polytopes index) body)
        atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => dist_nonneg) (fun index => (hdist index).le)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    apply squeeze_zero (fun _ => dist_nonneg) (fun index => ?_) hdist
    change dist (symmetrizedPolytopeBody (vertices index) (hvertices index)) body ≤
      dist (polytopes index) body
    rw [hpolytope index]
    exact dist_mono_of_convexBody_subset
      (polytopeBody_subset_symmetrizedPolytopeBody
        (vertices index) (hvertices index))
      (symmetrizedPolytopeBody_subset_of_symmetric hbody
        (hvertices index) (by simpa only [← hpolytope index] using hsubset index))

theorem exists_finiteLpBody_tendsto {n : ℕ}
    (body : ConvexBody (E n)) (hbody : negBody body = body) :
  ∃ (vertices : ℕ → Finset (E n))
        (indices : ℕ → ℕ),
      (∀ index, (vertices index).Nonempty) ∧
        Tendsto (fun index => finiteLpBody (vertices index) (indices index))
          atTop (𝓝 body) := by
  obtain ⟨polytopes, hpolytopes, hpolytopesTendsto⟩ :=
    exists_originSymmetricPolytopeBody_tendsto body hbody
  have hrepresentations : ∀ index : ℕ,
      ∃ vertices : Finset (E n), ∃ hvertices : vertices.Nonempty,
        polytopeBody vertices hvertices = polytopes index := by
    intro index
    obtain ⟨vertices, hvertices, heq⟩ := (hpolytopes index).1
    exact ⟨vertices, hvertices, heq.symm⟩
  choose vertices hvertices hpolytope using hrepresentations
  have hsymmetrized : ∀ index,
      symmetrizedPolytopeBody (vertices index) (hvertices index) =
        polytopes index := by
    intro index
    rw [← hpolytope index]
    apply le_antisymm
    · exact symmetrizedPolytopeBody_subset_of_symmetric
        (by simpa only [hpolytope index] using (hpolytopes index).2)
        (hvertices index) le_rfl
    · exact polytopeBody_subset_symmetrizedPolytopeBody
        (vertices index) (hvertices index)
  have hfiniteTendsto : ∀ index,
      Tendsto (finiteLpBody (vertices index)) atTop
        (𝓝 (polytopes index)) := by
    intro index
    simpa only [hsymmetrized index] using
      tendsto_finiteLpBody_symmetrizedPolytopeBody
        (vertices index) (hvertices index)
  have hexists : ∀ index : ℕ, ∃ lpIndex : ℕ,
      dist (finiteLpBody (vertices index) lpIndex) (polytopes index) <
        1 / ((index : ℝ) + 1) := by
    intro index
    have hpositive : 0 < 1 / ((index : ℝ) + 1) := by positivity
    have heventually : ∀ᶠ lpIndex : ℕ in atTop,
        dist (finiteLpBody (vertices index) lpIndex) (polytopes index) <
          1 / ((index : ℝ) + 1) :=
      (tendsto_iff_dist_tendsto_zero.mp (hfiniteTendsto index)).eventually
        (Iio_mem_nhds hpositive)
    obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp heventually
    exact ⟨threshold, hthreshold threshold le_rfl⟩
  choose indices hindices using hexists
  refine ⟨vertices, indices, hvertices, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hpolytopeDist : Tendsto (fun index => dist (polytopes index) body)
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hpolytopesTendsto
  have herror : Tendsto (fun index : ℕ => 1 / ((index : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htotal : Tendsto
      (fun index : ℕ => 1 / ((index : ℝ) + 1) + dist (polytopes index) body)
      atTop (𝓝 0) := by
    simpa only [zero_add] using herror.add hpolytopeDist
  apply squeeze_zero (fun _ => dist_nonneg) (fun index => ?_)
    htotal
  exact (dist_triangle _ (polytopes index) body).trans
    (add_le_add (hindices index).le le_rfl)

end Submission
