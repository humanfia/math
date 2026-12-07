import Submission.CaratheodoryArcEndpoint

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def normalizedArcLeftApproachAngle (radius : ℝ) (n : ℕ) : ℝ :=
  -diskCircleHalfAngle radius + diskCircleHalfAngle radius / ((n : ℝ) + 1)

noncomputable def normalizedArcRightApproachAngle (radius : ℝ) (n : ℕ) : ℝ :=
  diskCircleHalfAngle radius - diskCircleHalfAngle radius / ((n : ℝ) + 1)

theorem normalizedArcLeftApproachAngle_mem {radius : ℝ} (radius_lt_two : radius < 2)
    (n : ℕ) : normalizedArcLeftApproachAngle radius n ∈ normalizedArcAngleSet radius := by
  have half_pos : 0 < diskCircleHalfAngle radius := diskCircleHalfAngle_pos radius_lt_two
  have denom_one_le : 1 ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have denom_pos : 0 < (n : ℝ) + 1 := lt_of_lt_of_le zero_lt_one denom_one_le
  have quotient_pos : 0 < diskCircleHalfAngle radius / ((n : ℝ) + 1) :=
    div_pos half_pos denom_pos
  have quotient_le : diskCircleHalfAngle radius / ((n : ℝ) + 1) ≤
      diskCircleHalfAngle radius := by
    exact (div_le_iff₀ denom_pos).mpr (by nlinarith)
  change normalizedArcLeftApproachAngle radius n ∈
    Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius)
  dsimp [normalizedArcLeftApproachAngle]
  constructor <;> nlinarith

theorem normalizedArcRightApproachAngle_mem {radius : ℝ} (radius_lt_two : radius < 2)
    (n : ℕ) : normalizedArcRightApproachAngle radius n ∈ normalizedArcAngleSet radius := by
  have half_pos : 0 < diskCircleHalfAngle radius := diskCircleHalfAngle_pos radius_lt_two
  have denom_one_le : 1 ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have denom_pos : 0 < (n : ℝ) + 1 := lt_of_lt_of_le zero_lt_one denom_one_le
  have quotient_pos : 0 < diskCircleHalfAngle radius / ((n : ℝ) + 1) :=
    div_pos half_pos denom_pos
  have quotient_le : diskCircleHalfAngle radius / ((n : ℝ) + 1) ≤
      diskCircleHalfAngle radius := by
    exact (div_le_iff₀ denom_pos).mpr (by nlinarith)
  change normalizedArcRightApproachAngle radius n ∈
    Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius)
  dsimp [normalizedArcRightApproachAngle]
  constructor <;> nlinarith

theorem normalizedArcLeftApproachAngle_tendsto (radius : ℝ) :
    Tendsto (normalizedArcLeftApproachAngle radius) atTop
      (𝓝 (-diskCircleHalfAngle radius)) := by
  have inverse_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have half_tendsto : Tendsto (fun _ : ℕ ↦ diskCircleHalfAngle radius) atTop
      (𝓝 (diskCircleHalfAngle radius)) := tendsto_const_nhds
  have quotient_tendsto := (half_tendsto.mul inverse_tendsto)
    |>.const_add (-diskCircleHalfAngle radius)
  change Tendsto
    (fun n : ℕ ↦ -diskCircleHalfAngle radius +
      diskCircleHalfAngle radius / ((n : ℝ) + 1)) atTop
    (𝓝 (-diskCircleHalfAngle radius))
  simpa only [div_eq_mul_inv, one_mul, mul_zero, add_zero] using quotient_tendsto

theorem normalizedArcRightApproachAngle_tendsto (radius : ℝ) :
    Tendsto (normalizedArcRightApproachAngle radius) atTop
      (𝓝 (diskCircleHalfAngle radius)) := by
  have inverse_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have half_tendsto : Tendsto (fun _ : ℕ ↦ diskCircleHalfAngle radius) atTop
      (𝓝 (diskCircleHalfAngle radius)) := tendsto_const_nhds
  have quotient_tendsto := half_tendsto.mul inverse_tendsto
  have difference_tendsto := half_tendsto.sub quotient_tendsto
  change Tendsto
    (fun n : ℕ ↦ diskCircleHalfAngle radius -
      diskCircleHalfAngle radius / ((n : ℝ) + 1)) atTop
    (𝓝 (diskCircleHalfAngle radius))
  simpa only [div_eq_mul_inv, one_mul, mul_zero, sub_zero] using difference_tendsto

end Submission

namespace Submission

noncomputable def normalizedArcLeftApproach (radius : ℝ) (radius_lt_two : radius < 2)
    (n : ℕ) : normalizedArcAngleSet radius :=
  ⟨normalizedArcLeftApproachAngle radius n,
    normalizedArcLeftApproachAngle_mem radius_lt_two n⟩

noncomputable def normalizedArcRightApproach (radius : ℝ) (radius_lt_two : radius < 2)
    (n : ℕ) : normalizedArcAngleSet radius :=
  ⟨normalizedArcRightApproachAngle radius n,
    normalizedArcRightApproachAngle_mem radius_lt_two n⟩

theorem closureInclusion_normalizedArcLeftApproach_tendsto
    (radius : ℝ) (radius_lt_two : radius < 2) :
    Tendsto
      (fun n ↦ closureInclusion (normalizedArcAngleSet radius)
        (normalizedArcLeftApproach radius radius_lt_two n))
      atTop (𝓝 (normalizedArcLeftEndpointAngle radius radius_lt_two)) := by
  rw [tendsto_subtype_rng]
  exact normalizedArcLeftApproachAngle_tendsto radius

theorem closureInclusion_normalizedArcRightApproach_tendsto
    (radius : ℝ) (radius_lt_two : radius < 2) :
    Tendsto
      (fun n ↦ closureInclusion (normalizedArcAngleSet radius)
        (normalizedArcRightApproach radius radius_lt_two n))
      atTop (𝓝 (normalizedArcRightEndpointAngle radius radius_lt_two)) := by
  rw [tendsto_subtype_rng]
  exact normalizedArcRightApproachAngle_tendsto radius

end Submission

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcLeftEndpoint_not_mem_complexInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) ∉
      complexJordanInside domains := by
  intro endpoint_mem
  let angleSequence : ℕ → closure (normalizedArcAngleSet radius) := fun n ↦
    closureInclusion (normalizedArcAngleSet radius)
      (normalizedArcLeftApproach radius radius_lt_two n)
  let valueSequence : ℕ → ℂ := fun n ↦
    (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      (angleSequence n) : ℂ)
  let endpoint : ℂ :=
    data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two
  have angle_tendsto : Tendsto angleSequence atTop
      (𝓝 (normalizedArcLeftEndpointAngle radius radius_lt_two)) :=
    closureInclusion_normalizedArcLeftApproach_tendsto radius radius_lt_two
  have extension_tendsto : Tendsto
      (fun n ↦ data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (angleSequence n)) atTop
      (𝓝 (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two)) :=
    (data.normalizedInverseArcExtension_continuous center_norm radius_pos radius_lt_two
      energy_lt_top).continuousAt.tendsto.comp angle_tendsto
  have value_tendsto : Tendsto valueSequence atTop (𝓝 endpoint) := by
    exact continuous_subtype_val.continuousAt.tendsto.comp extension_tendsto
  have complexInside_open : IsOpen (complexJordanInside domains) :=
    planeComplexHomeomorph.isOpen_image.mpr domains.inside_isOpen
  have complexMap_continuous : ContinuousAt data.complexMap endpoint :=
    (data.complexMap_differentiable endpoint endpoint_mem).differentiableAt
      (complexInside_open.mem_nhds endpoint_mem) |>.continuousAt
  have mapped_value_tendsto : Tendsto (fun n ↦ data.complexMap (valueSequence n))
      atTop (𝓝 (data.complexMap endpoint)) :=
    complexMap_continuous.tendsto.comp value_tendsto
  have mapped_value_eq (n : ℕ) :
      data.complexMap (valueSequence n) =
        diskCircleArc center radius (normalizedArcLeftApproachAngle radius n) := by
    rw [show valueSequence n =
      data.complexInverseMap
        (diskCircleArc center radius (normalizedArcLeftApproachAngle radius n)) by
      apply data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
        energy_lt_top]
    exact data.complexMap_inverse _
      (diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two
        (normalizedArcLeftApproachAngle_mem radius_lt_two n))
  have disk_value_tendsto : Tendsto
      (fun n ↦ diskCircleArc center radius (normalizedArcLeftApproachAngle radius n))
      atTop (𝓝 (diskCircleArc center radius (-diskCircleHalfAngle radius))) :=
    (continuous_diskCircleArc center radius).continuousAt.tendsto.comp
      (normalizedArcLeftApproachAngle_tendsto radius)
  have mapped_value_tendsto_endpoint : Tendsto (fun n ↦ data.complexMap (valueSequence n))
      atTop (𝓝 (diskCircleArc center radius (-diskCircleHalfAngle radius))) :=
    disk_value_tendsto.congr' (Eventually.of_forall fun n ↦ (mapped_value_eq n).symm)
  have endpoint_map_eq : data.complexMap endpoint =
      diskCircleArc center radius (-diskCircleHalfAngle radius) :=
    tendsto_nhds_unique mapped_value_tendsto mapped_value_tendsto_endpoint
  rcases endpoint_mem with ⟨insidePoint, insidePoint_mem, insidePoint_eq⟩
  let insidePointSubtype : domains.inside := ⟨insidePoint, insidePoint_mem⟩
  have map_endpoint_mem_ball : data.complexMap endpoint ∈ Metric.ball (0 : ℂ) 1 := by
    have mapped_homeomorph_mem :
        planeComplexHomeomorph (data.homeomorph insidePointSubtype : Plane) ∈
          Metric.ball (0 : ℂ) 1 := by
      change (planeUnitBallComplexHomeomorph (data.homeomorph insidePointSubtype) : ℂ) ∈
        Metric.ball (0 : ℂ) 1
      exact (planeUnitBallComplexHomeomorph (data.homeomorph insidePointSubtype)).property
    dsimp only [endpoint]
    rw [← insidePoint_eq, ← data.complexMap_agrees insidePointSubtype]
    exact mapped_homeomorph_mem
  have arc_endpoint_mem_sphere :
      diskCircleArc center radius (-diskCircleHalfAngle radius) ∈
        Metric.sphere (0 : ℂ) 1 :=
    diskCircleArc_neg_endpoint_mem_sphere center_norm radius_pos.le radius_lt_two.le
  exact (Metric.sphere_disjoint_ball.le_bot
    ⟨arc_endpoint_mem_sphere, endpoint_map_eq ▸ map_endpoint_mem_ball⟩)

end JordanInsideRiemannData

end Submission

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcRightEndpoint_not_mem_complexInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) ∉
      complexJordanInside domains := by
  intro endpoint_mem
  let angleSequence : ℕ → closure (normalizedArcAngleSet radius) := fun n ↦
    closureInclusion (normalizedArcAngleSet radius)
      (normalizedArcRightApproach radius radius_lt_two n)
  let valueSequence : ℕ → ℂ := fun n ↦
    (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      (angleSequence n) : ℂ)
  let endpoint : ℂ :=
    data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two
  have angle_tendsto : Tendsto angleSequence atTop
      (𝓝 (normalizedArcRightEndpointAngle radius radius_lt_two)) :=
    closureInclusion_normalizedArcRightApproach_tendsto radius radius_lt_two
  have extension_tendsto : Tendsto
      (fun n ↦ data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (angleSequence n)) atTop
      (𝓝 (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)) :=
    (data.normalizedInverseArcExtension_continuous center_norm radius_pos radius_lt_two
      energy_lt_top).continuousAt.tendsto.comp angle_tendsto
  have value_tendsto : Tendsto valueSequence atTop (𝓝 endpoint) := by
    exact continuous_subtype_val.continuousAt.tendsto.comp extension_tendsto
  have complexInside_open : IsOpen (complexJordanInside domains) :=
    planeComplexHomeomorph.isOpen_image.mpr domains.inside_isOpen
  have complexMap_continuous : ContinuousAt data.complexMap endpoint :=
    (data.complexMap_differentiable endpoint endpoint_mem).differentiableAt
      (complexInside_open.mem_nhds endpoint_mem) |>.continuousAt
  have mapped_value_tendsto : Tendsto (fun n ↦ data.complexMap (valueSequence n))
      atTop (𝓝 (data.complexMap endpoint)) :=
    complexMap_continuous.tendsto.comp value_tendsto
  have mapped_value_eq (n : ℕ) :
      data.complexMap (valueSequence n) =
        diskCircleArc center radius (normalizedArcRightApproachAngle radius n) := by
    rw [show valueSequence n =
      data.complexInverseMap
        (diskCircleArc center radius (normalizedArcRightApproachAngle radius n)) by
      apply data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
        energy_lt_top]
    exact data.complexMap_inverse _
      (diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two
        (normalizedArcRightApproachAngle_mem radius_lt_two n))
  have disk_value_tendsto : Tendsto
      (fun n ↦ diskCircleArc center radius (normalizedArcRightApproachAngle radius n))
      atTop (𝓝 (diskCircleArc center radius (diskCircleHalfAngle radius))) :=
    (continuous_diskCircleArc center radius).continuousAt.tendsto.comp
      (normalizedArcRightApproachAngle_tendsto radius)
  have mapped_value_tendsto_endpoint : Tendsto (fun n ↦ data.complexMap (valueSequence n))
      atTop (𝓝 (diskCircleArc center radius (diskCircleHalfAngle radius))) :=
    disk_value_tendsto.congr' (Eventually.of_forall fun n ↦ (mapped_value_eq n).symm)
  have endpoint_map_eq : data.complexMap endpoint =
      diskCircleArc center radius (diskCircleHalfAngle radius) :=
    tendsto_nhds_unique mapped_value_tendsto mapped_value_tendsto_endpoint
  rcases endpoint_mem with ⟨insidePoint, insidePoint_mem, insidePoint_eq⟩
  let insidePointSubtype : domains.inside := ⟨insidePoint, insidePoint_mem⟩
  have map_endpoint_mem_ball : data.complexMap endpoint ∈ Metric.ball (0 : ℂ) 1 := by
    have mapped_homeomorph_mem :
        planeComplexHomeomorph (data.homeomorph insidePointSubtype : Plane) ∈
          Metric.ball (0 : ℂ) 1 := by
      change (planeUnitBallComplexHomeomorph (data.homeomorph insidePointSubtype) : ℂ) ∈
        Metric.ball (0 : ℂ) 1
      exact (planeUnitBallComplexHomeomorph (data.homeomorph insidePointSubtype)).property
    dsimp only [endpoint]
    rw [← insidePoint_eq, ← data.complexMap_agrees insidePointSubtype]
    exact mapped_homeomorph_mem
  have arc_endpoint_mem_sphere :
      diskCircleArc center radius (diskCircleHalfAngle radius) ∈
        Metric.sphere (0 : ℂ) 1 :=
    diskCircleArc_endpoint_mem_sphere center_norm radius_pos.le radius_lt_two.le
  exact (Metric.sphere_disjoint_ball.le_bot
    ⟨arc_endpoint_mem_sphere, endpoint_map_eq ▸ map_endpoint_mem_ball⟩)

end JordanInsideRiemannData

end Submission

namespace Submission

theorem frontier_complexJordanInside {r : UnitSphere → Plane}
    (domains : JordanDomainData r) :
    frontier (complexJordanInside domains) =
      planeComplexHomeomorph '' Set.range r := by
  rw [complexJordanInside, ← planeComplexHomeomorph.image_frontier,
    domains.frontier_inside]

namespace JordanInsideRiemannData

theorem normalizedInverseArcLeftEndpoint_mem_complexJordanCurve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) ∈
      planeComplexHomeomorph '' Set.range r := by
  rw [← frontier_complexJordanInside domains]
  have complexInside_open : IsOpen (complexJordanInside domains) :=
    planeComplexHomeomorph.isOpen_image.mpr domains.inside_isOpen
  rw [complexInside_open.frontier_eq]
  exact ⟨data.normalizedInverseArcLeftEndpoint_mem_closure center center_norm radius radius_pos
      radius_lt_two,
    data.normalizedInverseArcLeftEndpoint_not_mem_complexInside center_norm radius_pos radius_lt_two
      energy_lt_top⟩

theorem normalizedInverseArcRightEndpoint_mem_complexJordanCurve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) ∈
      planeComplexHomeomorph '' Set.range r := by
  rw [← frontier_complexJordanInside domains]
  have complexInside_open : IsOpen (complexJordanInside domains) :=
    planeComplexHomeomorph.isOpen_image.mpr domains.inside_isOpen
  rw [complexInside_open.frontier_eq]
  exact ⟨data.normalizedInverseArcRightEndpoint_mem_closure center center_norm radius radius_pos
      radius_lt_two,
    data.normalizedInverseArcRightEndpoint_not_mem_complexInside center_norm radius_pos radius_lt_two
      energy_lt_top⟩

theorem plane_normalizedInverseArcLeftEndpoint_mem_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    planeComplexHomeomorph.symm
      (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) ∈
      Set.range r := by
  obtain ⟨point, point_mem, point_eq⟩ :=
    data.normalizedInverseArcLeftEndpoint_mem_complexJordanCurve center_norm radius_pos radius_lt_two
      energy_lt_top
  rw [← point_eq, planeComplexHomeomorph.symm_apply_apply]
  exact point_mem

theorem plane_normalizedInverseArcRightEndpoint_mem_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    planeComplexHomeomorph.symm
      (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) ∈
      Set.range r := by
  obtain ⟨point, point_mem, point_eq⟩ :=
    data.normalizedInverseArcRightEndpoint_mem_complexJordanCurve center_norm radius_pos radius_lt_two
      energy_lt_top
  rw [← point_eq, planeComplexHomeomorph.symm_apply_apply]
  exact point_mem

end JordanInsideRiemannData

end Submission
