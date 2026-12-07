import Submission.CaratheodoryClosedDiskMap

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem normalizedInversePlaneBoundaryValue_not_mem_originalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1) :
    (data.normalizedInversePlaneBoundaryValue center center_norm : Plane) ∉ domains.inside := by
  intro boundary_mem_inside
  let route := data.normalizedInversePlaneBoundaryCapRoute center center_norm
  let boundaryPlane : Plane := data.normalizedInversePlaneBoundaryValue center center_norm
  let boundaryComplex : ℂ := planeComplexHomeomorph boundaryPlane
  have plane_tendsto : Tendsto route.inversePlaneRadialPoint atTop (𝓝 boundaryPlane) := by
    simpa only [normalizedInversePlaneBoundaryRadialSequence, route, boundaryPlane] using
      data.normalizedInversePlaneBoundaryRadialSequence_tendsto_boundaryValue center center_norm
  have inverse_tendsto : Tendsto
      (fun n ↦ data.complexInverseMap (route.radialSourcePoint n)) atTop
      (𝓝 boundaryComplex) := by
    have mapped_tendsto := planeComplexHomeomorph.continuous.continuousAt.tendsto.comp plane_tendsto
    convert mapped_tendsto using 1
    · funext n
      rw [Function.comp_apply,
        NormalizedInversePlaneCapDiameterRouteData.inversePlaneRadialPoint,
        planeComplexHomeomorph.apply_symm_apply]
  have boundaryComplex_mem : boundaryComplex ∈ complexJordanInside domains := by
    exact ⟨boundaryPlane, boundary_mem_inside, rfl⟩
  have complexInside_open : IsOpen (complexJordanInside domains) :=
    planeComplexHomeomorph.isOpen_image.mpr domains.inside_isOpen
  have complexMap_continuous : ContinuousAt data.complexMap boundaryComplex :=
    ((data.complexMap_differentiable boundaryComplex boundaryComplex_mem).differentiableAt
      (complexInside_open.mem_nhds boundaryComplex_mem)).continuousAt
  have mapped_inverse_tendsto : Tendsto
      (fun n ↦ data.complexMap (data.complexInverseMap (route.radialSourcePoint n))) atTop
      (𝓝 (data.complexMap boundaryComplex)) :=
    complexMap_continuous.tendsto.comp inverse_tendsto
  have mapped_inverse_eq (n : ℕ) :
      data.complexMap (data.complexInverseMap (route.radialSourcePoint n)) =
        route.radialSourcePoint n := by
    exact data.complexMap_inverse _ (route.radialSourcePoint_mem_own_cap center_norm n).2
  have mapped_inverse_tendsto_center : Tendsto
      (fun n ↦ data.complexMap (data.complexInverseMap (route.radialSourcePoint n))) atTop
      (𝓝 center) :=
    (route.radialSourcePoint_tendsto_center center_norm).congr'
      (Eventually.of_forall fun n ↦ (mapped_inverse_eq n).symm)
  have boundary_map_eq : data.complexMap boundaryComplex = center :=
    tendsto_nhds_unique mapped_inverse_tendsto mapped_inverse_tendsto_center
  let insidePoint : domains.inside := ⟨boundaryPlane, boundary_mem_inside⟩
  have boundary_map_mem_ball : data.complexMap boundaryComplex ∈ Metric.ball (0 : ℂ) 1 := by
    have homeomorph_mem : planeComplexHomeomorph (data.homeomorph insidePoint : Plane) ∈
        Metric.ball (0 : ℂ) 1 := by
      change (planeUnitBallComplexHomeomorph (data.homeomorph insidePoint) : ℂ) ∈
        Metric.ball (0 : ℂ) 1
      exact (planeUnitBallComplexHomeomorph (data.homeomorph insidePoint)).property
    change data.complexMap (planeComplexHomeomorph (insidePoint : Plane)) ∈
      Metric.ball (0 : ℂ) 1
    rw [← data.complexMap_agrees insidePoint]
    exact homeomorph_mem
  rw [boundary_map_eq, Metric.mem_ball, dist_zero_right, center_norm] at boundary_map_mem_ball
  exact (lt_irrefl 1 boundary_map_mem_ball)

theorem normalizedInversePlaneBoundaryValue_mem_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1) :
    (data.normalizedInversePlaneBoundaryValue center center_norm : Plane) ∈ Set.range r := by
  have boundary_mem := (data.normalizedInversePlaneBoundaryValue center center_norm).property
  change (data.normalizedInversePlaneBoundaryValue center center_norm : Plane) ∈
    closure domains.inside at boundary_mem
  rw [domains.closure_inside_eq] at boundary_mem
  exact boundary_mem.resolve_left
    (data.normalizedInversePlaneBoundaryValue_not_mem_originalInside center_norm)

theorem normalizedInversePlaneBoundaryMap_range_subset_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Set.range (fun center ↦ (data.normalizedInversePlaneBoundaryMap center : Plane)) ⊆
      Set.range r := by
  rintro _ ⟨center, rfl⟩
  exact data.normalizedInversePlaneBoundaryValue_mem_curve (complexUnitSphere_norm center)

end

end JordanInsideRiemannData

end Submission
