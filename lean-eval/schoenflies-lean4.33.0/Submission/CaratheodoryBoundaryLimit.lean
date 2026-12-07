import Submission.CaratheodoryCapDiameterRoute

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable section

noncomputable def normalizedBoundaryRadialPoint (center : ℂ) (radius : ℝ) : ℂ :=
  center * (1 - (radius / 2 : ℝ))

theorem normalizedBoundaryRadialPoint_dist_center
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ} (radius_nonneg : 0 ≤ radius) :
    dist (normalizedBoundaryRadialPoint center radius) center = radius / 2 := by
  rw [Complex.dist_eq]
  have difference : normalizedBoundaryRadialPoint center radius - center =
      center * (-(radius / 2 : ℝ)) := by
    rw [normalizedBoundaryRadialPoint]
    push_cast
    ring
  rw [difference, norm_mul, center_norm, one_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg radius_nonneg (by norm_num))]

theorem normalizedBoundaryRadialPoint_mem_normalizedDiskCap
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ} (radius_pos : 0 < radius)
    (radius_lt_two : radius < 2) :
    normalizedBoundaryRadialPoint center radius ∈ normalizedDiskCap center radius := by
  constructor
  · rw [mem_ball, normalizedBoundaryRadialPoint_dist_center center_norm radius_pos.le]
    linarith
  · rw [mem_ball, dist_zero_right, normalizedBoundaryRadialPoint, norm_mul, center_norm, one_mul,
      show (1 : ℂ) - (radius / 2 : ℝ) = ((1 - radius / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - radius / 2)]
    linarith

namespace JordanInsideRiemannData

namespace NormalizedInversePlaneCapDiameterRouteData

noncomputable def radialSourcePoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ}
    (route : NormalizedInversePlaneCapDiameterRouteData data center) (n : ℕ) : ℂ :=
  normalizedBoundaryRadialPoint center (route.radii n)

noncomputable def inversePlaneRadialPoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ}
    (route : NormalizedInversePlaneCapDiameterRouteData data center) (n : ℕ) : Plane :=
  planeComplexHomeomorph.symm (data.complexInverseMap (route.radialSourcePoint n))

theorem radialSourcePoint_mem_own_cap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} (center_norm : ‖center‖ = 1)
    (route : NormalizedInversePlaneCapDiameterRouteData data center) (n : ℕ) :
    route.radialSourcePoint n ∈ normalizedDiskCap center (route.radii n) := by
  exact normalizedBoundaryRadialPoint_mem_normalizedDiskCap center_norm (route.radii_pos n)
    ((route.radii_lt_one n).trans (by norm_num))

theorem radialSourcePoint_tendsto_center
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} (center_norm : ‖center‖ = 1)
    (route : NormalizedInversePlaneCapDiameterRouteData data center) :
    Tendsto route.radialSourcePoint atTop (𝓝 center) := by
  rw [Metric.tendsto_atTop]
  intro ε ε_pos
  have half_tendsto : Tendsto (fun n ↦ route.radii n / 2) atTop (𝓝 0) := by
    simpa using route.radii_tendsto.div_const 2
  rcases eventually_atTop.mp (half_tendsto.eventually_lt_const ε_pos) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [radialSourcePoint, normalizedBoundaryRadialPoint_dist_center center_norm
    (route.radii_pos n).le]
  exact hN n hn

theorem eventually_radialSourcePoint_mem_cap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} (center_norm : ‖center‖ = 1)
    (route : NormalizedInversePlaneCapDiameterRouteData data center)
    {radius : ℝ} (radius_pos : 0 < radius) :
    ∀ᶠ n in atTop, route.radialSourcePoint n ∈ normalizedDiskCap center radius := by
  have half_tendsto : Tendsto (fun n ↦ route.radii n / 2) atTop (𝓝 0) := by
    simpa using route.radii_tendsto.div_const 2
  filter_upwards [half_tendsto.eventually_lt_const radius_pos] with n half_lt
  refine ⟨?_, (route.radialSourcePoint_mem_own_cap center_norm n).2⟩
  rw [mem_ball, radialSourcePoint,
    normalizedBoundaryRadialPoint_dist_center center_norm (route.radii_pos n).le]
  exact half_lt

theorem inversePlaneRadialPoint_mem_cap_of_source_mem
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ}
    (route : NormalizedInversePlaneCapDiameterRouteData data center) {n : ℕ} {radius : ℝ}
    (source_mem : route.radialSourcePoint n ∈ normalizedDiskCap center radius) :
    route.inversePlaneRadialPoint n ∈ data.normalizedInversePlaneCap center radius := by
  rw [inversePlaneRadialPoint, normalizedInversePlaneCap, data.normalizedInverseCap_eq_image]
  exact ⟨data.complexInverseMap (route.radialSourcePoint n),
    ⟨route.radialSourcePoint n, source_mem, rfl⟩, rfl⟩

theorem eventually_inversePlaneRadialPoint_mem_cap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} (center_norm : ‖center‖ = 1)
    (route : NormalizedInversePlaneCapDiameterRouteData data center)
    {radius : ℝ} (radius_pos : 0 < radius) :
    ∀ᶠ n in atTop,
      route.inversePlaneRadialPoint n ∈ data.normalizedInversePlaneCap center radius := by
  filter_upwards [route.eventually_radialSourcePoint_mem_cap center_norm radius_pos] with n hn
  exact route.inversePlaneRadialPoint_mem_cap_of_source_mem hn

theorem inversePlaneRadialPoint_cauchy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} (center_norm : ‖center‖ = 1)
    (route : NormalizedInversePlaneCapDiameterRouteData data center) :
    CauchySeq route.inversePlaneRadialPoint := by
  rw [Metric.cauchySeq_iff]
  intro ε ε_pos
  obtain ⟨capIndex, cap_diam_lt⟩ :=
    (route.cap_diam_tendsto.eventually_lt_const ε_pos).exists
  rcases eventually_atTop.mp
      (route.eventually_inversePlaneRadialPoint_mem_cap center_norm
        (route.radii_pos capIndex)) with ⟨N, hN⟩
  refine ⟨N, fun first first_ge second second_ge ↦ ?_⟩
  exact (Metric.dist_le_diam_of_mem
    (data.normalizedInversePlaneCap_isBounded center (route.radii capIndex))
    (hN first first_ge) (hN second second_ge)).trans_lt cap_diam_lt

theorem inversePlaneRadialPoint_mem_originalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} (center_norm : ‖center‖ = 1)
    (route : NormalizedInversePlaneCapDiameterRouteData data center) (n : ℕ) :
    route.inversePlaneRadialPoint n ∈ domains.inside := by
  apply data.normalizedInversePlaneCap_subset_originalInside center (route.radii n)
  exact route.inversePlaneRadialPoint_mem_cap_of_source_mem
    (route.radialSourcePoint_mem_own_cap center_norm n)

end NormalizedInversePlaneCapDiameterRouteData

noncomputable def normalizedInversePlaneBoundaryCapRoute
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) :
    NormalizedInversePlaneCapDiameterRouteData data center :=
  Classical.choice (data.exists_normalizedInversePlaneCapDiameterRouteData center center_norm)

noncomputable def normalizedInversePlaneBoundaryRadialSequence
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) :
    ℕ → Plane :=
  (data.normalizedInversePlaneBoundaryCapRoute center center_norm).inversePlaneRadialPoint

theorem normalizedInversePlaneBoundaryRadialSequence_cauchy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) :
    CauchySeq (data.normalizedInversePlaneBoundaryRadialSequence center center_norm) := by
  exact NormalizedInversePlaneCapDiameterRouteData.inversePlaneRadialPoint_cauchy center_norm
    (data.normalizedInversePlaneBoundaryCapRoute center center_norm)

noncomputable def normalizedInversePlaneBoundaryLimit
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) : Plane :=
  Classical.choose (cauchySeq_tendsto_of_complete
    (data.normalizedInversePlaneBoundaryRadialSequence_cauchy center center_norm))

theorem normalizedInversePlaneBoundaryRadialSequence_tendsto
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) :
    Tendsto (data.normalizedInversePlaneBoundaryRadialSequence center center_norm) atTop
      (𝓝 (data.normalizedInversePlaneBoundaryLimit center center_norm)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete
    (data.normalizedInversePlaneBoundaryRadialSequence_cauchy center center_norm))

theorem normalizedInversePlaneBoundaryLimit_mem_closure_inside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) :
    data.normalizedInversePlaneBoundaryLimit center center_norm ∈ closure domains.inside := by
  apply isClosed_closure.mem_of_tendsto
    (data.normalizedInversePlaneBoundaryRadialSequence_tendsto center center_norm)
  exact Eventually.of_forall fun n ↦ subset_closure
    (NormalizedInversePlaneCapDiameterRouteData.inversePlaneRadialPoint_mem_originalInside
      center_norm (data.normalizedInversePlaneBoundaryCapRoute center center_norm) n)

noncomputable def normalizedInversePlaneBoundaryValue
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) :
    InsideClosure domains :=
  ⟨data.normalizedInversePlaneBoundaryLimit center center_norm,
    data.normalizedInversePlaneBoundaryLimit_mem_closure_inside center center_norm⟩

@[simp]
theorem coe_normalizedInversePlaneBoundaryValue
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) :
    (data.normalizedInversePlaneBoundaryValue center center_norm : Plane) =
      data.normalizedInversePlaneBoundaryLimit center center_norm :=
  rfl

theorem normalizedInversePlaneBoundaryRadialSequence_tendsto_boundaryValue
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) :
    Tendsto (data.normalizedInversePlaneBoundaryRadialSequence center center_norm) atTop
      (𝓝 (data.normalizedInversePlaneBoundaryValue center center_norm : Plane)) := by
  simpa using data.normalizedInversePlaneBoundaryRadialSequence_tendsto center center_norm

end JordanInsideRiemannData

end

end Submission
