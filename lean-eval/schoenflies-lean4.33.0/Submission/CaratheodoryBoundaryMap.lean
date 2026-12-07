import Submission.CaratheodoryBoundaryApproach

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem normalizedInversePlaneValue_mem_cap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center point : ℂ} {radius : ℝ}
    (point_mem : point ∈ normalizedDiskCap center radius) :
    data.normalizedInversePlaneValue point ∈ data.normalizedInversePlaneCap center radius := by
  rw [normalizedInversePlaneValue, normalizedInversePlaneCap, data.normalizedInverseCap_eq_image]
  exact ⟨data.complexInverseMap point, ⟨point, point_mem, rfl⟩, rfl⟩

theorem normalizedInversePlaneBoundaryValue_mem_closure_cap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center target : ℂ}
    (target_norm : ‖target‖ = 1) {radius : ℝ}
    (target_mem : target ∈ Metric.ball center radius) :
    (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) ∈
      closure (data.normalizedInversePlaneCap center radius) := by
  let route := data.normalizedInversePlaneBoundaryCapRoute target target_norm
  have radial_mem_centerBall : ∀ᶠ n in atTop,
      route.radialSourcePoint n ∈ Metric.ball center radius :=
    (route.radialSourcePoint_tendsto_center target_norm).eventually
      (isOpen_ball.mem_nhds target_mem)
  have radial_mem_unitBall : ∀ᶠ n in atTop,
      route.radialSourcePoint n ∈ Metric.ball (0 : ℂ) 1 :=
    Eventually.of_forall fun n ↦ (route.radialSourcePoint_mem_own_cap target_norm n).2
  have radial_image_mem : ∀ᶠ n in atTop,
      data.normalizedInversePlaneBoundaryRadialSequence target target_norm n ∈
        data.normalizedInversePlaneCap center radius := by
    filter_upwards [radial_mem_centerBall, radial_mem_unitBall] with n center_mem unit_mem
    apply data.normalizedInversePlaneValue_mem_cap
    exact ⟨center_mem, unit_mem⟩
  apply isClosed_closure.mem_of_tendsto
    (data.normalizedInversePlaneBoundaryRadialSequence_tendsto_boundaryValue target target_norm)
  exact radial_image_mem.mono fun _ point_mem ↦ subset_closure point_mem

theorem complexUnitSphere_norm (center : Metric.sphere (0 : ℂ) 1) :
    ‖(center : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp center.property

noncomputable def normalizedInversePlaneBoundaryMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Metric.sphere (0 : ℂ) 1 → InsideClosure domains := fun center ↦
  data.normalizedInversePlaneBoundaryValue center (complexUnitSphere_norm center)

@[simp]
theorem coe_normalizedInversePlaneBoundaryMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : Metric.sphere (0 : ℂ) 1) :
    (data.normalizedInversePlaneBoundaryMap center : Plane) =
      data.normalizedInversePlaneBoundaryValue center (complexUnitSphere_norm center) :=
  rfl

theorem normalizedInversePlaneBoundaryMap_continuous
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Continuous data.normalizedInversePlaneBoundaryMap := by
  rw [Metric.continuous_iff]
  intro center ε ε_pos
  let route := data.normalizedInversePlaneBoundaryCapRoute center (complexUnitSphere_norm center)
  obtain ⟨capIndex, cap_diam_lt⟩ :=
    (route.cap_diam_tendsto.eventually_lt_const ε_pos).exists
  have center_mem : (center : ℂ) ∈ Metric.ball (center : ℂ) (route.radii capIndex) :=
    mem_ball_self (route.radii_pos capIndex)
  have center_value_mem :
      (data.normalizedInversePlaneBoundaryMap center : Plane) ∈
        closure (data.normalizedInversePlaneCap center (route.radii capIndex)) := by
    exact data.normalizedInversePlaneBoundaryValue_mem_closure_cap
      (complexUnitSphere_norm center) center_mem
  refine ⟨route.radii capIndex, route.radii_pos capIndex, ?_⟩
  intro target target_close
  have target_mem : (target : ℂ) ∈ Metric.ball (center : ℂ) (route.radii capIndex) := by
    rw [mem_ball]
    simpa only [Subtype.dist_eq] using target_close
  have target_value_mem :
      (data.normalizedInversePlaneBoundaryMap target : Plane) ∈
        closure (data.normalizedInversePlaneCap center (route.radii capIndex)) := by
    exact data.normalizedInversePlaneBoundaryValue_mem_closure_cap
      (complexUnitSphere_norm target) target_mem
  rw [Subtype.dist_eq]
  calc
    dist (data.normalizedInversePlaneBoundaryMap target : Plane)
        (data.normalizedInversePlaneBoundaryMap center : Plane) ≤
      Metric.diam (closure (data.normalizedInversePlaneCap center (route.radii capIndex))) :=
        Metric.dist_le_diam_of_mem
          (data.normalizedInversePlaneCap_isBounded center (route.radii capIndex)).closure
          target_value_mem center_value_mem
    _ = Metric.diam (data.normalizedInversePlaneCap center (route.radii capIndex)) :=
      Metric.diam_closure _
    _ < ε := cap_diam_lt

end

end JordanInsideRiemannData

end Submission
