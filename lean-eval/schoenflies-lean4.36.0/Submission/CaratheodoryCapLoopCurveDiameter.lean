import Submission.CaratheodoryCapLoopDiameter
import Submission.CaratheodoryArcLoopRange

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem normalizedInverseArcExtension_complex_range_eq_closure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Set.range (fun angle : closure (normalizedArcAngleSet radius) ↦
      (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        angle : ℂ)) =
      closure ((data.complexInverseMap ∘ diskCircleArc center radius) ''
        normalizedArcAngleSet radius) := by
  let extensionComplex : closure (normalizedArcAngleSet radius) → ℂ := fun angle ↦
    data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two angle
  have extensionComplex_continuous : Continuous extensionComplex :=
    continuous_subtype_val.comp
      (data.normalizedInverseArcExtension_continuous center_norm radius_pos radius_lt_two
        energy_lt_top)
  have inclusion_image_eq : extensionComplex ''
      Set.range (closureInclusion (normalizedArcAngleSet radius)) =
      (data.complexInverseMap ∘ diskCircleArc center radius) ''
        normalizedArcAngleSet radius := by
    ext value
    constructor
    · rintro ⟨_, ⟨angle, rfl⟩, rfl⟩
      refine ⟨angle, angle.property, ?_⟩
      exact data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
        energy_lt_top angle |>.symm
    · rintro ⟨angle, angle_mem, rfl⟩
      let angleSubtype : normalizedArcAngleSet radius := ⟨angle, angle_mem⟩
      refine ⟨closureInclusion (normalizedArcAngleSet radius) angleSubtype,
        ⟨angleSubtype, rfl⟩, ?_⟩
      exact data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
        energy_lt_top angleSubtype
  apply Set.Subset.antisymm
  · have dense_inclusion : Dense
        (Set.range (closureInclusion (normalizedArcAngleSet radius))) :=
      closureInclusion_denseRange (normalizedArcAngleSet radius)
    simpa [extensionComplex, inclusion_image_eq] using
      extensionComplex_continuous.range_subset_closure_image_dense dense_inclusion
  · have domain_isCompact : IsCompact (closure (normalizedArcAngleSet radius)) := by
      rw [closure_normalizedArcAngleSet radius_lt_two]
      exact isCompact_Icc
    letI : CompactSpace (closure (normalizedArcAngleSet radius)) :=
      isCompact_iff_compactSpace.mp domain_isCompact
    have extension_range_isClosed : IsClosed (Set.range extensionComplex) :=
      (isCompact_range extensionComplex_continuous).isClosed
    apply closure_minimal _ extension_range_isClosed
    rintro _ ⟨angle, angle_mem, rfl⟩
    let angleSubtype : normalizedArcAngleSet radius := ⟨angle, angle_mem⟩
    refine ⟨closureInclusion (normalizedArcAngleSet radius) angleSubtype, ?_⟩
    exact data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
      energy_lt_top angleSubtype

theorem diam_normalizedInverseArcExtension_complex_range_le
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Metric.diam (Set.range (fun angle : closure (normalizedArcAngleSet radius) ↦
      (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        angle : ℂ))) ≤
      Real.sqrt (radius ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius).toReal) *
        Real.sqrt Real.pi := by
  rw [data.normalizedInverseArcExtension_complex_range_eq_closure center_norm radius_pos
    radius_lt_two energy_lt_top, Metric.diam_closure]
  exact data.diam_image_complexInverseMap_comp_diskCircleArc_le center_norm radius_pos
    radius_lt_two energy_lt_top

theorem normalizedInverseArcPlaneLoopMap_range_diam_le
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Metric.diam (Set.range
      (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos radius_lt_two
        endpoints_eq)) ≤
      Real.sqrt (radius ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius).toReal) *
        Real.sqrt Real.pi := by
  let planeLoopRange := Set.range
    (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos radius_lt_two
      endpoints_eq)
  calc
    Metric.diam planeLoopRange =
        Metric.diam (planeComplexHomeomorph '' planeLoopRange) := by
      exact (planeComplexLinearIsometry.diam_image planeLoopRange).symm
    _ = Metric.diam (((↑) : closure (complexJordanInside domains) → ℂ) ''
        Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
          radius_lt_two)) := by
      rw [data.normalizedInverseArcPlaneLoopMap_complex_range center center_norm radius
        radius_pos radius_lt_two endpoints_eq]
    _ = Metric.diam (Set.range (fun angle : closure (normalizedArcAngleSet radius) ↦
        (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
          angle : ℂ))) := by
      rw [← Set.range_comp]
      rfl
    _ ≤ _ := data.diam_normalizedInverseArcExtension_complex_range_le center_norm radius_pos
      radius_lt_two energy_lt_top

theorem normalizedInverseArcPlaneLoopInside_diam_le
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Metric.diam
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).inside ≤
      2 * (Real.sqrt (radius ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius).toReal) *
        Real.sqrt Real.pi) := by
  let loopMap := data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
    radius_lt_two endpoints_eq
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  calc
    Metric.diam loopDomains.inside ≤ 2 * Metric.diam (Set.range loopMap) :=
      loopDomains.diam_inside_le_two_mul_diam_curve
    _ ≤ 2 * (Real.sqrt (radius ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius).toReal) *
        Real.sqrt Real.pi) :=
      mul_le_mul_of_nonneg_left
        (data.normalizedInverseArcPlaneLoopMap_range_diam_le center center_norm radius
          radius_pos radius_lt_two energy_lt_top endpoints_eq) (by norm_num)

end

end JordanInsideRiemannData

end Submission
