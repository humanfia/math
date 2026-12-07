import Submission.CaratheodoryBoundaryInjective
import Submission.CaratheodoryBoundarySurjective

open Set Metric Function Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

noncomputable section

noncomputable def planeClosedUnitDiskComplexHomeomorph :
    ClosedUnitDisk ≃ₜ ComplexClosedUnitDisk :=
  planeComplexHomeomorph.sets (by
    change Metric.closedBall (0 : Plane) 1 =
      planeComplexLinearIsometry ⁻¹' Metric.closedBall (0 : ℂ) 1
    rw [planeComplexLinearIsometry.preimage_closedBall]
    simp)

noncomputable def planeUnitSphereComplexHomeomorph :
    UnitSphere ≃ₜ Metric.sphere (0 : ℂ) 1 :=
  planeComplexHomeomorph.sets (by
    change Metric.sphere (0 : Plane) 1 =
      planeComplexLinearIsometry ⁻¹' Metric.sphere (0 : ℂ) 1
    rw [planeComplexLinearIsometry.preimage_sphere]
    simp)

namespace JordanInsideRiemannData

theorem normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball_eq_boundaryMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ComplexClosedUnitDisk)
    (point_not_mem : (point : ℂ) ∉ Metric.ball 0 1) :
    data.normalizedInversePlaneClosedDiskMap point =
      data.normalizedInversePlaneBoundaryMap (complexClosedUnitDiskBoundaryPoint point) := by
  rw [data.normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball point point_not_mem]
  apply Subtype.ext
  have point_norm := complexClosedUnitDisk_norm_eq_one_of_not_mem_ball point point_not_mem
  simp only [normalizedInversePlaneBoundaryMap,
    coe_complexClosedUnitDiskBoundaryPoint_of_norm_eq_one point point_norm]

theorem normalizedInversePlaneClosedDiskMap_mem_originalInside_of_mem_ball
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ComplexClosedUnitDisk)
    (point_mem : (point : ℂ) ∈ Metric.ball 0 1) :
    (data.normalizedInversePlaneClosedDiskMap point : Plane) ∈ domains.inside := by
  rw [data.normalizedInversePlaneClosedDiskMap_apply_of_mem_ball point point_mem]
  exact data.normalizedInversePlaneValue_mem_originalInside point_mem

theorem normalizedInversePlaneClosedDiskMap_mem_curve_of_not_mem_ball
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ComplexClosedUnitDisk)
    (point_not_mem : (point : ℂ) ∉ Metric.ball 0 1) :
    (data.normalizedInversePlaneClosedDiskMap point : Plane) ∈ Set.range r := by
  rw [data.normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball point point_not_mem]
  exact data.normalizedInversePlaneBoundaryValue_mem_curve
    (complexClosedUnitDisk_norm_eq_one_of_not_mem_ball point point_not_mem)

theorem normalizedInversePlaneClosedDiskMap_injective_of_mem_ball
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : ComplexClosedUnitDisk}
    (left_mem : (left : ℂ) ∈ Metric.ball 0 1)
    (right_mem : (right : ℂ) ∈ Metric.ball 0 1)
    (maps_eq : data.normalizedInversePlaneClosedDiskMap left =
      data.normalizedInversePlaneClosedDiskMap right) :
    left = right := by
  have plane_values_eq := congrArg Subtype.val maps_eq
  rw [data.normalizedInversePlaneClosedDiskMap_apply_of_mem_ball left left_mem,
    data.normalizedInversePlaneClosedDiskMap_apply_of_mem_ball right right_mem] at plane_values_eq
  change planeComplexHomeomorph.symm (data.complexInverseMap left) =
    planeComplexHomeomorph.symm (data.complexInverseMap right) at plane_values_eq
  apply Subtype.ext
  exact data.complexInverseMap_injOn_unitBall left_mem right_mem
    (planeComplexHomeomorph.symm.injective plane_values_eq)

theorem normalizedInversePlaneClosedDiskMap_injective_of_not_mem_ball
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : ComplexClosedUnitDisk}
    (left_not_mem : (left : ℂ) ∉ Metric.ball 0 1)
    (right_not_mem : (right : ℂ) ∉ Metric.ball 0 1)
    (maps_eq : data.normalizedInversePlaneClosedDiskMap left =
      data.normalizedInversePlaneClosedDiskMap right) :
    left = right := by
  have boundary_maps_eq :
      data.normalizedInversePlaneBoundaryMap (complexClosedUnitDiskBoundaryPoint left) =
        data.normalizedInversePlaneBoundaryMap (complexClosedUnitDiskBoundaryPoint right) := by
    rw [← data.normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball_eq_boundaryMap left
      left_not_mem,
      ← data.normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball_eq_boundaryMap right
        right_not_mem]
    exact maps_eq
  have boundary_points_eq := data.normalizedInversePlaneBoundaryMap_injective boundary_maps_eq
  apply Subtype.ext
  have left_norm := complexClosedUnitDisk_norm_eq_one_of_not_mem_ball left left_not_mem
  have right_norm := complexClosedUnitDisk_norm_eq_one_of_not_mem_ball right right_not_mem
  simpa only [coe_complexClosedUnitDiskBoundaryPoint_of_norm_eq_one left left_norm,
    coe_complexClosedUnitDiskBoundaryPoint_of_norm_eq_one right right_norm] using
      congrArg Subtype.val boundary_points_eq

theorem normalizedInversePlaneClosedDiskMap_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Function.Injective data.normalizedInversePlaneClosedDiskMap := by
  intro left right maps_eq
  by_cases left_mem : (left : ℂ) ∈ Metric.ball 0 1
  · by_cases right_mem : (right : ℂ) ∈ Metric.ball 0 1
    · exact data.normalizedInversePlaneClosedDiskMap_injective_of_mem_ball left_mem right_mem
        maps_eq
    · have left_inside :=
        data.normalizedInversePlaneClosedDiskMap_mem_originalInside_of_mem_ball left left_mem
      have right_curve :=
        data.normalizedInversePlaneClosedDiskMap_mem_curve_of_not_mem_ball right right_mem
      have plane_values_eq := congrArg Subtype.val maps_eq
      exact (Set.disjoint_left.mp domains.curve_disjoint_inside right_curve
        (plane_values_eq ▸ left_inside)).elim
  · by_cases right_mem : (right : ℂ) ∈ Metric.ball 0 1
    · have left_curve :=
        data.normalizedInversePlaneClosedDiskMap_mem_curve_of_not_mem_ball left left_mem
      have right_inside :=
        data.normalizedInversePlaneClosedDiskMap_mem_originalInside_of_mem_ball right right_mem
      have plane_values_eq := congrArg Subtype.val maps_eq
      exact (Set.disjoint_left.mp domains.curve_disjoint_inside
        (plane_values_eq ▸ left_curve) right_inside).elim
    · exact data.normalizedInversePlaneClosedDiskMap_injective_of_not_mem_ball left_mem right_mem
        maps_eq

theorem normalizedInversePlaneClosedDiskMap_surjective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Function.Surjective data.normalizedInversePlaneClosedDiskMap := by
  intro target
  have target_mem : (target : Plane) ∈ closure domains.inside := target.property
  rw [domains.closure_inside_eq] at target_mem
  rcases target_mem with target_inside | target_curve
  · let insidePoint : domains.inside := ⟨target, target_inside⟩
    let diskPoint : Metric.ball (0 : ℂ) 1 :=
      data.originalInsideComplexDiskHomeomorph insidePoint
    let closedDiskPoint : ComplexClosedUnitDisk :=
      ⟨diskPoint, Metric.ball_subset_closedBall diskPoint.property⟩
    refine ⟨closedDiskPoint, ?_⟩
    rw [data.normalizedInversePlaneClosedDiskMap_apply_of_mem_ball closedDiskPoint
      diskPoint.property]
    apply Subtype.ext
    change data.normalizedInversePlaneValue diskPoint = (target : Plane)
    rw [← data.originalInsideComplexDiskHomeomorph_symm_coe diskPoint]
    exact congrArg Subtype.val
      (data.originalInsideComplexDiskHomeomorph.symm_apply_apply insidePoint)
  · obtain ⟨center, center_eq⟩ :=
      data.curve_subset_normalizedInversePlaneBoundaryMap_range target_curve
    let closedDiskPoint : ComplexClosedUnitDisk :=
      ⟨(center : ℂ), Metric.sphere_subset_closedBall center.property⟩
    have closedDiskPoint_not_mem : (closedDiskPoint : ℂ) ∉ Metric.ball 0 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      change ¬‖(center : ℂ)‖ < 1
      rw [complexUnitSphere_norm center]
      exact lt_irrefl 1
    refine ⟨closedDiskPoint, ?_⟩
    rw [data.normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball closedDiskPoint
      closedDiskPoint_not_mem]
    apply Subtype.ext
    simpa only [closedDiskPoint, normalizedInversePlaneBoundaryMap] using center_eq

noncomputable def normalizedInversePlaneComplexClosedDiskHomeomorph
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    ComplexClosedUnitDisk ≃ₜ InsideClosure domains := by
  letI : CompactSpace ComplexClosedUnitDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact (data.normalizedInversePlaneClosedDiskMap_continuous.isClosedEmbedding
    data.normalizedInversePlaneClosedDiskMap_injective).toIsEmbedding.toHomeomorphOfSurjective
      data.normalizedInversePlaneClosedDiskMap_surjective

@[simp]
theorem normalizedInversePlaneComplexClosedDiskHomeomorph_apply
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ComplexClosedUnitDisk) :
    data.normalizedInversePlaneComplexClosedDiskHomeomorph point =
      data.normalizedInversePlaneClosedDiskMap point :=
  rfl

noncomputable def normalizedInversePlaneClosedDiskHomeomorph
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    ClosedUnitDisk ≃ₜ InsideClosure domains :=
  planeClosedUnitDiskComplexHomeomorph.trans
    data.normalizedInversePlaneComplexClosedDiskHomeomorph

theorem insideBoundaryMap_normalizedInversePlaneClosedDiskHomeomorph_apply
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : UnitSphere) :
    insideBoundaryMap domains data.normalizedInversePlaneClosedDiskHomeomorph point =
      (data.normalizedInversePlaneBoundaryMap
        (planeUnitSphereComplexHomeomorph point) : Plane) := by
  let complexCenter := planeUnitSphereComplexHomeomorph point
  let complexDiskPoint :=
    planeClosedUnitDiskComplexHomeomorph (unitSphereToClosedUnitDisk point)
  have complexCenter_norm : ‖(complexCenter : ℂ)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp complexCenter.property
  have complexDiskPoint_norm : ‖(complexDiskPoint : ℂ)‖ = 1 := by
    exact complexCenter_norm
  have complexDiskPoint_not_mem : (complexDiskPoint : ℂ) ∉ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right, complexDiskPoint_norm]
    exact lt_irrefl 1
  have map_eq :=
    data.normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball_eq_boundaryMap
      complexDiskPoint complexDiskPoint_not_mem
  have boundaryPoint_eq : complexClosedUnitDiskBoundaryPoint complexDiskPoint = complexCenter := by
    apply Subtype.ext
    rw [coe_complexClosedUnitDiskBoundaryPoint_of_norm_eq_one complexDiskPoint
      complexDiskPoint_norm]
    rfl
  change (data.normalizedInversePlaneClosedDiskMap complexDiskPoint : Plane) =
    (data.normalizedInversePlaneBoundaryMap complexCenter : Plane)
  rw [congrArg Subtype.val map_eq, boundaryPoint_eq]

theorem insideBoundaryMap_normalizedInversePlaneClosedDiskHomeomorph_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Set.range (insideBoundaryMap domains data.normalizedInversePlaneClosedDiskHomeomorph) =
      Set.range r := by
  rw [← data.normalizedInversePlaneBoundaryMap_range]
  apply Set.Subset.antisymm
  · rintro target ⟨point, rfl⟩
    refine ⟨planeUnitSphereComplexHomeomorph point, ?_⟩
    exact data.insideBoundaryMap_normalizedInversePlaneClosedDiskHomeomorph_apply point |>.symm
  · rintro target ⟨center, rfl⟩
    refine ⟨planeUnitSphereComplexHomeomorph.symm center, ?_⟩
    simpa using data.insideBoundaryMap_normalizedInversePlaneClosedDiskHomeomorph_apply
      (planeUnitSphereComplexHomeomorph.symm center)

noncomputable def jordanInsideHomeomorphData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    JordanInsideHomeomorphData domains where
  homeomorph := data.normalizedInversePlaneClosedDiskHomeomorph
  boundary_range := data.insideBoundaryMap_normalizedInversePlaneClosedDiskHomeomorph_range

end JordanInsideRiemannData

end

end Submission
