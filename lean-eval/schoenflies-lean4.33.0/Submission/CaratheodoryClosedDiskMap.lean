import Submission.CaratheodoryBoundaryMap

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable section

abbrev ComplexClosedUnitDisk := (Metric.closedBall (0 : ℂ) 1 : Set ℂ)

theorem complexClosedUnitDisk_norm_eq_one_of_not_mem_ball
    (point : ComplexClosedUnitDisk) (point_not_mem : (point : ℂ) ∉ Metric.ball 0 1) :
    ‖(point : ℂ)‖ = 1 := by
  have norm_le : ‖(point : ℂ)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using point.property
  have one_le_norm : 1 ≤ ‖(point : ℂ)‖ := by
    rw [Metric.mem_ball, dist_zero_right] at point_not_mem
    exact le_of_not_gt point_not_mem
  exact le_antisymm norm_le one_le_norm

noncomputable def complexUnitSphereOne : Metric.sphere (0 : ℂ) 1 :=
  ⟨1, mem_sphere_zero_iff_norm.mpr (by norm_num)⟩

noncomputable def complexClosedUnitDiskBoundaryPoint (point : ComplexClosedUnitDisk) :
    Metric.sphere (0 : ℂ) 1 :=
  if point_norm : ‖(point : ℂ)‖ = 1 then
    ⟨point, mem_sphere_zero_iff_norm.mpr point_norm⟩
  else
    complexUnitSphereOne

@[simp]
theorem coe_complexClosedUnitDiskBoundaryPoint_of_norm_eq_one
    (point : ComplexClosedUnitDisk) (point_norm : ‖(point : ℂ)‖ = 1) :
    (complexClosedUnitDiskBoundaryPoint point : ℂ) = point := by
  rw [complexClosedUnitDiskBoundaryPoint, dif_pos point_norm]

namespace JordanInsideRiemannData

theorem normalizedInversePlaneValue_mem_originalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {point : ℂ}
    (point_mem : point ∈ Metric.ball (0 : ℂ) 1) :
    data.normalizedInversePlaneValue point ∈ domains.inside := by
  obtain ⟨planePoint, planePoint_mem, planePoint_eq⟩ :=
    data.complexInverseMap_mem_complexInside point_mem
  have inverse_eq : planeComplexHomeomorph.symm (data.complexInverseMap point) = planePoint := by
    rw [← planePoint_eq]
    exact planeComplexHomeomorph.symm_apply_apply planePoint
  rw [normalizedInversePlaneValue, inverse_eq]
  exact planePoint_mem

theorem normalizedInversePlaneValue_continuousAt
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {point : ℂ}
    (point_mem : point ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousAt data.normalizedInversePlaneValue point := by
  have inverse_continuous : ContinuousAt data.complexInverseMap point :=
    ((data.complexInverseMap_differentiable point point_mem).differentiableAt
      (isOpen_ball.mem_nhds point_mem)).continuousAt
  have composed := planeComplexHomeomorph.symm.continuous.continuousAt.comp inverse_continuous
  change ContinuousAt (planeComplexHomeomorph.symm ∘ data.complexInverseMap) point
  exact composed

noncomputable def normalizedInversePlaneInteriorValue
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ℂ)
    (point_mem : point ∈ Metric.ball (0 : ℂ) 1) : InsideClosure domains :=
  ⟨data.normalizedInversePlaneValue point,
    subset_closure (data.normalizedInversePlaneValue_mem_originalInside point_mem)⟩

noncomputable def normalizedInversePlaneClosedDiskInteriorBranch
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ComplexClosedUnitDisk) :
    InsideClosure domains := by
  classical
  exact if point_mem : (point : ℂ) ∈ Metric.ball 0 1 then
      data.normalizedInversePlaneInteriorValue point point_mem
    else
      ⟨data.basePoint, subset_closure data.basePoint.property⟩

noncomputable def normalizedInversePlaneClosedDiskBoundaryBranch
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ComplexClosedUnitDisk) :
    InsideClosure domains :=
  data.normalizedInversePlaneBoundaryMap (complexClosedUnitDiskBoundaryPoint point)

noncomputable def normalizedInversePlaneClosedDiskMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ComplexClosedUnitDisk) :
    InsideClosure domains := by
  classical
  exact if (point : ℂ) ∈ Metric.ball 0 1 then
      data.normalizedInversePlaneClosedDiskInteriorBranch point
    else
      data.normalizedInversePlaneClosedDiskBoundaryBranch point

theorem normalizedInversePlaneClosedDiskMap_apply_of_mem_ball
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ComplexClosedUnitDisk)
    (point_mem : (point : ℂ) ∈ Metric.ball 0 1) :
    data.normalizedInversePlaneClosedDiskMap point =
      data.normalizedInversePlaneInteriorValue point point_mem := by
  classical
  rw [normalizedInversePlaneClosedDiskMap, if_pos point_mem,
    normalizedInversePlaneClosedDiskInteriorBranch, dif_pos point_mem]

theorem normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ComplexClosedUnitDisk)
    (point_not_mem : (point : ℂ) ∉ Metric.ball 0 1) :
    data.normalizedInversePlaneClosedDiskMap point =
      data.normalizedInversePlaneBoundaryValue point
        (complexClosedUnitDisk_norm_eq_one_of_not_mem_ball point point_not_mem) := by
  classical
  have point_norm := complexClosedUnitDisk_norm_eq_one_of_not_mem_ball point point_not_mem
  apply Subtype.ext
  simp [normalizedInversePlaneClosedDiskMap, normalizedInversePlaneClosedDiskBoundaryBranch,
    normalizedInversePlaneBoundaryMap, point_not_mem, complexClosedUnitDiskBoundaryPoint,
    point_norm]

theorem normalizedInversePlaneClosedDiskMap_continuous
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Continuous data.normalizedInversePlaneClosedDiskMap := by
  classical
  rw [continuous_iff_continuousAt]
  intro point
  change Tendsto data.normalizedInversePlaneClosedDiskMap (𝓝 point)
    (𝓝 (data.normalizedInversePlaneClosedDiskMap point))
  by_cases point_mem : (point : ℂ) ∈ Metric.ball 0 1
  · rw [tendsto_subtype_rng]
    have inverse_tendsto : Tendsto
        (fun nearby : ComplexClosedUnitDisk ↦ data.normalizedInversePlaneValue nearby)
        (𝓝 point) (𝓝 (data.normalizedInversePlaneValue point)) :=
      (data.normalizedInversePlaneValue_continuousAt point_mem).comp continuousAt_subtype_val
    have eventually_inside : ∀ᶠ nearby : ComplexClosedUnitDisk in 𝓝 point,
        (nearby : ℂ) ∈ Metric.ball 0 1 :=
      continuousAt_subtype_val.eventually (isOpen_ball.mem_nhds point_mem)
    have map_eq : ∀ᶠ nearby in 𝓝 point,
        (data.normalizedInversePlaneClosedDiskMap nearby : Plane) =
          data.normalizedInversePlaneValue nearby := by
      filter_upwards [eventually_inside] with nearby nearby_mem
      rw [data.normalizedInversePlaneClosedDiskMap_apply_of_mem_ball nearby nearby_mem]
      rfl
    have extended_tendsto := inverse_tendsto.congr'
      (map_eq.mono fun _ point_eq ↦ point_eq.symm)
    simpa only [data.normalizedInversePlaneClosedDiskMap_apply_of_mem_ball point point_mem,
      normalizedInversePlaneInteriorValue] using extended_tendsto
  · have point_norm := complexClosedUnitDisk_norm_eq_one_of_not_mem_ball point point_mem
    let interiorFilter : Filter ComplexClosedUnitDisk :=
      𝓝 point ⊓ Filter.principal {nearby | (nearby : ℂ) ∈ Metric.ball 0 1}
    let boundaryFilter : Filter ComplexClosedUnitDisk :=
      𝓝 point ⊓ Filter.principal {nearby | (nearby : ℂ) ∉ Metric.ball 0 1}
    have interior_mem : ∀ᶠ nearby : ComplexClosedUnitDisk in interiorFilter,
        (nearby : ℂ) ∈ Metric.ball 0 1 := by
      apply Filter.Eventually.filter_mono inf_le_right
      simp
    have interior_points_tendsto : Tendsto
        (fun nearby : ComplexClosedUnitDisk ↦ (nearby : ℂ)) interiorFilter (𝓝 (point : ℂ)) :=
      continuousAt_subtype_val.mono_left inf_le_left
    have interior_tendsto : Tendsto data.normalizedInversePlaneClosedDiskInteriorBranch
        interiorFilter
        (𝓝 (data.normalizedInversePlaneBoundaryValue point point_norm)) := by
      rw [tendsto_subtype_rng]
      have inverse_tendsto := data.normalizedInversePlaneValue_tendsto_boundaryValue point_norm
        interior_mem interior_points_tendsto
      apply inverse_tendsto.congr'
      filter_upwards [interior_mem] with nearby nearby_mem
      simp only [normalizedInversePlaneClosedDiskInteriorBranch, dif_pos nearby_mem,
        normalizedInversePlaneInteriorValue]
    have boundary_not_mem : ∀ᶠ nearby : ComplexClosedUnitDisk in boundaryFilter,
        (nearby : ℂ) ∉ Metric.ball 0 1 := by
      apply Filter.Eventually.filter_mono inf_le_right
      simp
    let pointOnSphere : Metric.sphere (0 : ℂ) 1 :=
      ⟨point, mem_sphere_zero_iff_norm.mpr point_norm⟩
    have boundaryPoint_tendsto : Tendsto complexClosedUnitDiskBoundaryPoint boundaryFilter
        (𝓝 pointOnSphere) := by
      rw [tendsto_subtype_rng]
      have subtype_tendsto : Tendsto
          (fun nearby : ComplexClosedUnitDisk ↦ (nearby : ℂ)) boundaryFilter (𝓝 (point : ℂ)) :=
        continuousAt_subtype_val.mono_left inf_le_left
      apply subtype_tendsto.congr'
      filter_upwards [boundary_not_mem] with nearby nearby_not_mem
      exact (coe_complexClosedUnitDiskBoundaryPoint_of_norm_eq_one nearby
        (complexClosedUnitDisk_norm_eq_one_of_not_mem_ball nearby nearby_not_mem)).symm
    have boundary_tendsto : Tendsto data.normalizedInversePlaneClosedDiskBoundaryBranch
        boundaryFilter
        (𝓝 (data.normalizedInversePlaneBoundaryValue point point_norm)) := by
      have map_tendsto :=
        (data.normalizedInversePlaneBoundaryMap_continuous.tendsto pointOnSphere).comp
          boundaryPoint_tendsto
      change Tendsto
        (data.normalizedInversePlaneBoundaryMap ∘ complexClosedUnitDiskBoundaryPoint)
        boundaryFilter (𝓝 (data.normalizedInversePlaneBoundaryValue point point_norm))
      convert map_tendsto using 1
      apply congrArg nhds
      apply Subtype.ext
      rfl
    have combined := Filter.Tendsto.if interior_tendsto boundary_tendsto
    rw [data.normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball point point_mem]
    change Tendsto
      (fun nearby : ComplexClosedUnitDisk ↦ if (nearby : ℂ) ∈ Metric.ball 0 1 then
        data.normalizedInversePlaneClosedDiskInteriorBranch nearby
      else data.normalizedInversePlaneClosedDiskBoundaryBranch nearby)
      (𝓝 point) (𝓝 (data.normalizedInversePlaneBoundaryValue point _))
    convert combined using 1

end JordanInsideRiemannData

end

end Submission
