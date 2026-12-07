import Submission.CaratheodoryArcStandardLoop

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable def normalizedInverseArcPlaneLoopMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    UnitSphere → Plane :=
  planeComplexHomeomorph.symm ∘
    ((↑) : closure (complexJordanInside domains) → ℂ) ∘
      data.normalizedInverseArcStandardLoopMap center center_norm radius radius_pos radius_lt_two
        endpoints_eq ∘
        JordanCurveExt.Transport.sphereEquiv

@[simp]
theorem planeComplexHomeomorph_normalizedInverseArcPlaneLoopMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)
    (point : UnitSphere) :
    planeComplexHomeomorph
        (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos radius_lt_two
          endpoints_eq point) =
      data.normalizedInverseArcStandardLoopMap center center_norm radius radius_pos radius_lt_two
        endpoints_eq (JordanCurveExt.Transport.sphereEquiv point) := by
  exact planeComplexHomeomorph.apply_symm_apply _

theorem normalizedInverseArcPlaneLoopMap_isClosedEmbedding
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Topology.IsClosedEmbedding
      (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos radius_lt_two
        endpoints_eq) := by
  have standardLoopEmbedding :=
    data.normalizedInverseArcStandardLoopMap_isClosedEmbedding center_norm radius_pos radius_lt_two
      energy_lt_top endpoints_eq
  have closureEmbedding : Topology.IsClosedEmbedding
      ((↑) : closure (complexJordanInside domains) → ℂ) :=
    isClosed_closure.isClosedEmbedding_subtypeVal
  simpa only [normalizedInverseArcPlaneLoopMap] using
    planeComplexHomeomorph.symm.isClosedEmbedding.comp
      (closureEmbedding.comp
        (standardLoopEmbedding.comp
          JordanCurveExt.Transport.sphereEquiv.isClosedEmbedding))

theorem normalizedInverseArcPlaneLoopMap_range_transport
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    planeComplexHomeomorph '' Set.range
        (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos radius_lt_two
          endpoints_eq) =
      ((↑) : closure (complexJordanInside domains) → ℂ) '' Set.range
        (data.normalizedInverseArcStandardLoopMap center center_norm radius radius_pos radius_lt_two
          endpoints_eq) := by
  ext point
  constructor
  · rintro ⟨_, ⟨spherePoint, rfl⟩, rfl⟩
    exact ⟨data.normalizedInverseArcStandardLoopMap center center_norm radius radius_pos
      radius_lt_two endpoints_eq (JordanCurveExt.Transport.sphereEquiv spherePoint),
      ⟨JordanCurveExt.Transport.sphereEquiv spherePoint, rfl⟩,
      (data.planeComplexHomeomorph_normalizedInverseArcPlaneLoopMap center center_norm radius
        radius_pos radius_lt_two endpoints_eq spherePoint).symm⟩
  · rintro ⟨_, ⟨circlePoint, rfl⟩, rfl⟩
    let spherePoint := JordanCurveExt.Transport.sphereEquiv.symm circlePoint
    refine ⟨data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
      radius_lt_two endpoints_eq spherePoint, ⟨spherePoint, rfl⟩, ?_⟩
    rw [data.planeComplexHomeomorph_normalizedInverseArcPlaneLoopMap]
    simp [spherePoint]

theorem normalizedInverseArcPlaneLoopMap_range_isCompact
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    IsCompact (Set.range
      (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos radius_lt_two
        endpoints_eq)) := by
  letI : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  rw [← Set.image_univ]
  exact isCompact_univ.image
    (data.normalizedInverseArcPlaneLoopMap_isClosedEmbedding center_norm radius_pos radius_lt_two
      energy_lt_top endpoints_eq).continuous

theorem normalizedInverseArcPlaneLoopMap_range_isClosed
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    IsClosed (Set.range
      (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos radius_lt_two
        endpoints_eq)) :=
  (data.normalizedInverseArcPlaneLoopMap_range_isCompact center_norm radius_pos radius_lt_two
    energy_lt_top endpoints_eq).isClosed

noncomputable def normalizedInverseArcPlaneLoopJordanDomainData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    JordanDomainData
      (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos radius_lt_two
        endpoints_eq) :=
  jordanDomainData _
    (data.normalizedInverseArcPlaneLoopMap_isClosedEmbedding center_norm radius_pos radius_lt_two
      energy_lt_top endpoints_eq)
    (data.normalizedInverseArcPlaneLoopMap_range_isCompact center_norm radius_pos radius_lt_two
      energy_lt_top endpoints_eq)
    (data.normalizedInverseArcPlaneLoopMap_range_isClosed center_norm radius_pos radius_lt_two
      energy_lt_top endpoints_eq)

end JordanInsideRiemannData

end Submission
