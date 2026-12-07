import Submission.CaratheodoryNormalizedDisplacement
import Mathlib.Topology.MetricSpace.Holder

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def normalizedArcHolderConstant
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) : ℝ≥0 :=
  ((ENNReal.ofReal (radius ^ 2) *
    normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius) ^ (1 / 2 : ℝ)).toNNReal

namespace JordanInsideRiemannData

theorem normalizedArcHolderConstant_coe
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) {radius : ℝ}
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    (normalizedArcHolderConstant data center radius : ℝ≥0∞) =
      (ENNReal.ofReal (radius ^ 2) *
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius) ^ (1 / 2 : ℝ) := by
  apply ENNReal.coe_toNNReal
  apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt energy_lt_top)

theorem complexInverseMap_comp_diskCircleArc_holderOnWith
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    HolderOnWith (normalizedArcHolderConstant data center radius) (1 / 2 : ℝ≥0)
      (data.complexInverseMap ∘ diskCircleArc center radius)
      (Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius)) := by
  intro left left_mem right right_mem
  rcases le_total left right with left_le_right | right_le_left
  · have bound := data.enorm_sub_comp_diskCircleArc_le_normalizedAngularCircleEnergy
      center_norm radius_pos radius_lt_two left_mem.1 right_mem.2 left_le_right
    rw [edist_eq_enorm_sub, ← enorm_neg, neg_sub]
    rw [data.normalizedArcHolderConstant_coe center energy_lt_top]
    rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr left_le_right)]
    rw [neg_sub]
    norm_num
    exact bound
  · have bound := data.enorm_sub_comp_diskCircleArc_le_normalizedAngularCircleEnergy
      center_norm radius_pos radius_lt_two right_mem.1 left_mem.2 right_le_left
    rw [edist_eq_enorm_sub]
    rw [data.normalizedArcHolderConstant_coe center energy_lt_top]
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr right_le_left)]
    norm_num
    exact bound

end JordanInsideRiemannData

end Submission

namespace Submission

namespace JordanInsideRiemannData

theorem complexInverseMap_mem_complexInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {point : ℂ}
    (point_mem : point ∈ Metric.ball (0 : ℂ) 1) :
    data.complexInverseMap point ∈ planeComplexHomeomorph '' domains.inside := by
  let planePoint : Metric.ball (0 : Plane) 1 :=
    planeUnitBallComplexHomeomorph.symm ⟨point, point_mem⟩
  let insidePoint : domains.inside := data.homeomorph.symm planePoint
  have homeomorph_eq : data.homeomorph insidePoint = planePoint :=
    data.homeomorph.apply_symm_apply planePoint
  have complexMap_eq :
      data.complexMap (planeComplexHomeomorph (insidePoint : Plane)) = point := by
    rw [← data.complexMap_agrees insidePoint, homeomorph_eq]
    change (planeUnitBallComplexHomeomorph planePoint : ℂ) = point
    exact congrArg Subtype.val
      (planeUnitBallComplexHomeomorph.apply_symm_apply ⟨point, point_mem⟩)
  have insidePoint_mem :
      planeComplexHomeomorph (insidePoint : Plane) ∈
        planeComplexHomeomorph '' domains.inside :=
    ⟨insidePoint, insidePoint.property, rfl⟩
  have inverse_eq := data.complexInverseMap_map ⟨_, insidePoint_mem⟩
  rw [complexMap_eq] at inverse_eq
  exact ⟨insidePoint, insidePoint.property, inverse_eq.symm⟩

end JordanInsideRiemannData

end Submission

namespace Submission

noncomputable def normalizedArcAngleSet (radius : ℝ) : Set ℝ :=
  Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius)

noncomputable def complexJordanInside {r : UnitSphere → Plane}
    (domains : JordanDomainData r) : Set ℂ :=
  planeComplexHomeomorph '' domains.inside

namespace JordanInsideRiemannData

noncomputable def normalizedInverseArcMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    normalizedArcAngleSet radius → complexJordanInside domains :=
  fun angle ↦ ⟨data.complexInverseMap (diskCircleArc center radius angle), by
    apply data.complexInverseMap_mem_complexInside
    apply diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two
    exact angle.property⟩

@[simp]
theorem normalizedInverseArcMap_coe
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (angle : normalizedArcAngleSet radius) :
    (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two angle : ℂ) =
      data.complexInverseMap (diskCircleArc center radius angle) := rfl

theorem normalizedInverseArcMap_uniformContinuous
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    UniformContinuous
      (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two) := by
  apply UniformContinuous.subtype_mk
  change UniformContinuous
    (Set.restrict (normalizedArcAngleSet radius)
      (data.complexInverseMap ∘ diskCircleArc center radius))
  apply UniformContinuousOn.restrict
  exact (data.complexInverseMap_comp_diskCircleArc_holderOnWith center_norm radius_pos
    radius_lt_two energy_lt_top).uniformContinuousOn (by norm_num)

noncomputable def normalizedInverseArcExtension
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    closure (normalizedArcAngleSet radius) → closure (complexJordanInside domains) :=
  uniformClosureExtension
    (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two)

theorem normalizedInverseArcExtension_uniformContinuous
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    UniformContinuous
      (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two) := by
  apply uniformClosureExtension_uniformContinuous
  exact data.normalizedInverseArcMap_uniformContinuous center_norm radius_pos radius_lt_two
    energy_lt_top

theorem normalizedInverseArcExtension_interior
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (angle : normalizedArcAngleSet radius) :
    data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (closureInclusion (normalizedArcAngleSet radius) angle) =
      closureInclusion (complexJordanInside domains)
        (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two angle) := by
  exact uniformClosureExtension_inclusion _
    (data.normalizedInverseArcMap_uniformContinuous center_norm radius_pos radius_lt_two
      energy_lt_top) angle

end JordanInsideRiemannData

end Submission

namespace Submission

theorem diskCircleHalfAngle_pos {radius : ℝ} (radius_lt_two : radius < 2) :
    0 < diskCircleHalfAngle radius := by
  rw [diskCircleHalfAngle, Real.arccos_pos]
  linarith

theorem closure_normalizedArcAngleSet {radius : ℝ} (radius_lt_two : radius < 2) :
    closure (normalizedArcAngleSet radius) =
      Set.Icc (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius) := by
  apply closure_Ioo
  exact ne_of_lt (by linarith [diskCircleHalfAngle_pos radius_lt_two])

noncomputable def normalizedArcLeftEndpointAngle (radius : ℝ) (radius_lt_two : radius < 2) :
    closure (normalizedArcAngleSet radius) :=
  ⟨-diskCircleHalfAngle radius, by
    rw [closure_normalizedArcAngleSet radius_lt_two]
    exact ⟨le_rfl, by linarith [diskCircleHalfAngle_pos radius_lt_two]⟩⟩

noncomputable def normalizedArcRightEndpointAngle (radius : ℝ) (radius_lt_two : radius < 2) :
    closure (normalizedArcAngleSet radius) :=
  ⟨diskCircleHalfAngle radius, by
    rw [closure_normalizedArcAngleSet radius_lt_two]
    exact ⟨by linarith [diskCircleHalfAngle_pos radius_lt_two], le_rfl⟩⟩

namespace JordanInsideRiemannData

noncomputable def normalizedInverseArcLeftEndpoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    closure (complexJordanInside domains) :=
  data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
    (normalizedArcLeftEndpointAngle radius radius_lt_two)

noncomputable def normalizedInverseArcRightEndpoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    closure (complexJordanInside domains) :=
  data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
    (normalizedArcRightEndpointAngle radius radius_lt_two)

theorem normalizedInverseArcExtension_continuous
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Continuous
      (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two) :=
  (data.normalizedInverseArcExtension_uniformContinuous center_norm radius_pos radius_lt_two
    energy_lt_top).continuous

theorem coe_normalizedInverseArcExtension_interior
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (angle : normalizedArcAngleSet radius) :
    (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (closureInclusion (normalizedArcAngleSet radius) angle) : ℂ) =
      data.complexInverseMap (diskCircleArc center radius angle) := by
  have equality := data.normalizedInverseArcExtension_interior center_norm radius_pos
    radius_lt_two energy_lt_top angle
  exact congrArg Subtype.val equality

theorem normalizedInverseArcLeftEndpoint_mem_closure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) ∈
      closure (complexJordanInside domains) :=
  (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two).property

theorem normalizedInverseArcRightEndpoint_mem_closure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) ∈
      closure (complexJordanInside domains) :=
  (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two).property

end JordanInsideRiemannData

end Submission

namespace Submission

namespace JordanInsideRiemannData

theorem ediam_image_complexInverseMap_comp_diskCircleArc_le
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Metric.ediam
      ((data.complexInverseMap ∘ diskCircleArc center radius) ''
        normalizedArcAngleSet radius) ≤
      (ENNReal.ofReal (radius ^ 2) *
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal Real.pi ^ (1 / 2 : ℝ) := by
  have half_lt : diskCircleHalfAngle radius < Real.pi / 2 := by
    rw [diskCircleHalfAngle, Real.arccos_lt_pi_div_two]
    linarith
  have angle_ediam : Metric.ediam (normalizedArcAngleSet radius) ≤
      ENNReal.ofReal Real.pi := by
    apply Metric.ediam_le
    intro left left_mem right right_mem
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, abs_le]
    change left ∈ Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius) at left_mem
    change right ∈ Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius) at right_mem
    rcases left_mem with ⟨left_lower, left_upper⟩
    rcases right_mem with ⟨right_lower, right_upper⟩
    constructor <;> linarith
  have bound :=
    (data.complexInverseMap_comp_diskCircleArc_holderOnWith center_norm radius_pos
      radius_lt_two energy_lt_top).ediam_image_le_of_le angle_ediam
  rw [data.normalizedArcHolderConstant_coe center energy_lt_top] at bound
  norm_num at bound
  exact bound

end JordanInsideRiemannData

end Submission

namespace Submission

namespace JordanInsideRiemannData

theorem diam_image_complexInverseMap_comp_diskCircleArc_le
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Metric.diam
      ((data.complexInverseMap ∘ diskCircleArc center radius) ''
        normalizedArcAngleSet radius) ≤
      Real.sqrt (radius ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius).toReal) *
        Real.sqrt Real.pi := by
  have en_bound := data.ediam_image_complexInverseMap_comp_diskCircleArc_le center_norm
    radius_pos radius_lt_two energy_lt_top
  have energy_ne_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius ≠ ∞ :=
    ne_of_lt energy_lt_top
  have rhs_ne_top :
      (ENNReal.ofReal (radius ^ 2) *
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal Real.pi ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top energy_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have real_bound := ENNReal.toReal_mono rhs_ne_top en_bound
  rw [Metric.diam]
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sq_nonneg radius),
    ENNReal.toReal_ofReal Real.pi_pos.le, Real.sqrt_eq_rpow] using real_bound

theorem diam_image_complexInverseMap_comp_diskCircleArc_tendsto_zero_of_scaled_energy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} (radii_mem : ∀ n, radii n ∈ shrinkingAnnulus n)
    (radii_tendsto : Tendsto radii atTop (𝓝 0))
    (energy_lt_top : ∀ᶠ n in atTop,
      normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞)
    (scaled_energy_tendsto : Tendsto
      (fun n ↦ (radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
      atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ Metric.diam
        ((data.complexInverseMap ∘ diskCircleArc center (radii n)) ''
          normalizedArcAngleSet (radii n)))
      atTop (𝓝 0) := by
  have eventually_radius_lt_two : ∀ᶠ n in atTop, radii n < 2 :=
    radii_tendsto.eventually_lt_const (by norm_num)
  have sqrt_energy_tendsto : Tendsto
      (fun n ↦ Real.sqrt ((radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal))
      atTop (𝓝 0) := by
    simpa using scaled_energy_tendsto.sqrt
  have bound_tendsto : Tendsto
      (fun n ↦ Real.sqrt ((radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal) *
        Real.sqrt Real.pi) atTop (𝓝 0) := by
    simpa using sqrt_energy_tendsto.mul_const (Real.sqrt Real.pi)
  apply squeeze_zero' (Eventually.of_forall fun n ↦ Metric.diam_nonneg)
    _ bound_tendsto
  filter_upwards [energy_lt_top, eventually_radius_lt_two] with n hn_energy hn_radius_lt
  exact data.diam_image_complexInverseMap_comp_diskCircleArc_le center_norm
    (shrinkingAnnulus_subset_Ioi n (radii_mem n)) hn_radius_lt hn_energy

theorem exists_normalized_shrinking_radii_arc_diam_tendsto_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1) :
    ∃ radii : ℕ → ℝ,
      (∀ n, radii n ∈ shrinkingAnnulus n) ∧
      Tendsto radii atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞) ∧
      Tendsto
        (fun n ↦ (radii n) ^ 2 *
          (normalizedAngularCircleEnergy
            (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n ↦ Metric.diam
          ((data.complexInverseMap ∘ diskCircleArc center (radii n)) ''
            normalizedArcAngleSet (radii n)))
        atTop (𝓝 0) := by
  obtain ⟨radii, radii_mem, radii_tendsto, energy_lt_top, scaled_energy_tendsto⟩ :=
    data.exists_normalized_shrinking_radii_real_angular_energy_tendsto_zero center_norm
  refine ⟨radii, radii_mem, radii_tendsto, energy_lt_top, scaled_energy_tendsto, ?_⟩
  exact data.diam_image_complexInverseMap_comp_diskCircleArc_tendsto_zero_of_scaled_energy
    center_norm radii_mem radii_tendsto energy_lt_top scaled_energy_tendsto

end JordanInsideRiemannData

end Submission
