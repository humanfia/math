import Submission.CaratheodoryBoundaryLimit

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

noncomputable def normalizedInversePlaneValue
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : ℂ) : Plane :=
  planeComplexHomeomorph.symm (data.complexInverseMap point)

theorem eventually_normalizedInversePlaneValue_mem_cap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ}
    {ι : Type*} {l : Filter ι} {points : ι → ℂ}
    (points_mem_unitDisk : ∀ᶠ i in l, points i ∈ Metric.ball (0 : ℂ) 1)
    (points_tendsto : Tendsto points l (𝓝 center))
    {radius : ℝ} (radius_pos : 0 < radius) :
    ∀ᶠ i in l,
      data.normalizedInversePlaneValue (points i) ∈
        data.normalizedInversePlaneCap center radius := by
  have points_mem_centerBall : ∀ᶠ i in l, points i ∈ Metric.ball center radius :=
    points_tendsto.eventually (Metric.ball_mem_nhds center radius_pos)
  filter_upwards [points_mem_centerBall, points_mem_unitDisk] with i center_mem unit_mem
  rw [normalizedInversePlaneValue, normalizedInversePlaneCap, data.normalizedInverseCap_eq_image]
  exact ⟨data.complexInverseMap (points i),
    ⟨points i, ⟨center_mem, unit_mem⟩, rfl⟩, rfl⟩

theorem normalizedInversePlaneValue_tendsto_boundaryValue
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {ι : Type*} {l : Filter ι} {points : ι → ℂ}
    (points_mem_unitDisk : ∀ᶠ i in l, points i ∈ Metric.ball (0 : ℂ) 1)
    (points_tendsto : Tendsto points l (𝓝 center)) :
    Tendsto (fun i ↦ data.normalizedInversePlaneValue (points i)) l
      (𝓝 (data.normalizedInversePlaneBoundaryValue center center_norm : Plane)) := by
  rw [Metric.tendsto_nhds]
  intro ε ε_pos
  have half_pos : 0 < ε / 2 := half_pos ε_pos
  let route := data.normalizedInversePlaneBoundaryCapRoute center center_norm
  obtain ⟨capIndex, cap_diam_lt⟩ :=
    (route.cap_diam_tendsto.eventually_lt_const half_pos).exists
  have radial_mem : ∀ᶠ n in atTop,
      data.normalizedInversePlaneBoundaryRadialSequence center center_norm n ∈
        data.normalizedInversePlaneCap center (route.radii capIndex) := by
    simpa only [normalizedInversePlaneBoundaryRadialSequence, route] using
      route.eventually_inversePlaneRadialPoint_mem_cap center_norm (route.radii_pos capIndex)
  have radial_close : ∀ᶠ n in atTop,
      dist (data.normalizedInversePlaneBoundaryRadialSequence center center_norm n)
        (data.normalizedInversePlaneBoundaryValue center center_norm : Plane) < ε / 2 :=
    (Metric.tendsto_nhds.mp
      (data.normalizedInversePlaneBoundaryRadialSequence_tendsto_boundaryValue center center_norm))
      (ε / 2) half_pos
  obtain ⟨radialIndex, radial_mem, radial_close⟩ := (radial_mem.and radial_close).exists
  filter_upwards [data.eventually_normalizedInversePlaneValue_mem_cap points_mem_unitDisk
    points_tendsto (route.radii_pos capIndex)] with i image_mem
  calc
    dist (data.normalizedInversePlaneValue (points i))
        (data.normalizedInversePlaneBoundaryValue center center_norm : Plane) ≤
      dist (data.normalizedInversePlaneValue (points i))
          (data.normalizedInversePlaneBoundaryRadialSequence center center_norm radialIndex) +
        dist (data.normalizedInversePlaneBoundaryRadialSequence center center_norm radialIndex)
          (data.normalizedInversePlaneBoundaryValue center center_norm : Plane) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add
      ((Metric.dist_le_diam_of_mem
        (data.normalizedInversePlaneCap_isBounded center (route.radii capIndex))
        image_mem radial_mem).trans_lt cap_diam_lt) radial_close
    _ = ε := by ring

end

end JordanInsideRiemannData

end Submission
