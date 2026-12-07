import Submission.CaratheodoryArcCollision
import Submission.CaratheodoryBoundarySubarcs

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

noncomputable section

noncomputable def normalizedArcClosurePath (radius : ℝ) (radius_lt_two : radius < 2) :
    Path (normalizedArcLeftEndpointAngle radius radius_lt_two)
      (normalizedArcRightEndpointAngle radius radius_lt_two) where
  toFun := fun parameter ↦
    ⟨(1 - (parameter : ℝ)) * (-diskCircleHalfAngle radius) +
        (parameter : ℝ) * diskCircleHalfAngle radius, by
      rw [closure_normalizedArcAngleSet radius_lt_two]
      constructor <;> nlinarith [parameter.property.1, parameter.property.2,
        diskCircleHalfAngle_pos radius_lt_two]⟩
  continuous_toFun := by fun_prop
  source' := by
    apply Subtype.ext
    simp [normalizedArcLeftEndpointAngle]
  target' := by
    apply Subtype.ext
    simp [normalizedArcRightEndpointAngle]

@[simp]
theorem normalizedArcClosurePath_apply (radius : ℝ) (radius_lt_two : radius < 2)
    (parameter : unitInterval) :
    (normalizedArcClosurePath radius radius_lt_two parameter : ℝ) =
      (1 - (parameter : ℝ)) * (-diskCircleHalfAngle radius) +
        (parameter : ℝ) * diskCircleHalfAngle radius :=
  rfl

theorem normalizedArcClosurePath_injective (radius : ℝ) (radius_lt_two : radius < 2) :
    Injective (normalizedArcClosurePath radius radius_lt_two) := by
  intro first second points_eq
  apply Subtype.ext
  have values_eq := congrArg
    (fun point : closure (normalizedArcAngleSet radius) ↦ (point : ℝ)) points_eq
  simp only [normalizedArcClosurePath_apply] at values_eq
  nlinarith [diskCircleHalfAngle_pos radius_lt_two]

namespace JordanInsideRiemannData

abbrev normalizedInverseArcLeftPlaneEndpoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2) : Plane :=
  planeComplexHomeomorph.symm
    (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ)

abbrev normalizedInverseArcRightPlaneEndpoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2) : Plane :=
  planeComplexHomeomorph.symm
    (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ)

noncomputable def normalizedInverseArcPath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Path
      (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two)
      (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :=
  (normalizedArcClosurePath radius radius_lt_two).map
    (data.normalizedInverseArcExtension_continuous center_norm radius_pos radius_lt_two
      energy_lt_top)

noncomputable def normalizedInverseArcPlanePath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Path
      (data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos radius_lt_two)
      (data.normalizedInverseArcRightPlaneEndpoint center center_norm radius radius_pos
        radius_lt_two) :=
  (data.normalizedInverseArcPath center center_norm radius radius_pos radius_lt_two
      energy_lt_top).map
    (planeComplexHomeomorph.symm.continuous.comp continuous_subtype_val)

theorem normalizedInverseArcPlanePath_apply
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (parameter : unitInterval) :
    data.normalizedInverseArcPlanePath center center_norm radius radius_pos radius_lt_two
        energy_lt_top parameter =
      planeComplexHomeomorph.symm
        (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
          (normalizedArcClosurePath radius radius_lt_two parameter) : ℂ) :=
  rfl

theorem normalizedInverseArcPlanePath_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_ne :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two ≠
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Injective (data.normalizedInverseArcPlanePath center center_norm radius radius_pos radius_lt_two
      energy_lt_top) := by
  intro first second path_eq
  apply normalizedArcClosurePath_injective radius radius_lt_two
  apply (data.normalizedInverseArcExtension_injective_iff_endpoints_ne center_norm radius_pos
    radius_lt_two energy_lt_top).mpr endpoints_ne
  apply Subtype.ext
  apply planeComplexHomeomorph.symm.injective
  simpa only [normalizedInverseArcPlanePath_apply] using path_eq

theorem normalizedInverseArcPlanePath_range_inter_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Set.range (data.normalizedInverseArcPlanePath center center_norm radius radius_pos radius_lt_two
        energy_lt_top) ∩ Set.range r =
      {data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos radius_lt_two,
        data.normalizedInverseArcRightPlaneEndpoint center center_norm radius radius_pos
          radius_lt_two} := by
  apply Set.Subset.antisymm
  · rintro point ⟨⟨parameter, rfl⟩, point_mem_curve⟩
    rcases normalizedArcClosure_point_cases radius_lt_two
        (normalizedArcClosurePath radius radius_lt_two parameter) with
      left_eq | interior | right_eq
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      left
      rw [data.normalizedInverseArcPlanePath_apply, left_eq]
      rfl
    · obtain ⟨angle, angle_eq⟩ := interior
      exfalso
      have path_value_inside :
          data.normalizedInverseArcPlanePath center center_norm radius radius_pos radius_lt_two
            energy_lt_top parameter ∈ domains.inside := by
        rw [data.normalizedInverseArcPlanePath_apply, angle_eq,
          data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
            energy_lt_top]
        obtain ⟨insidePoint, insidePoint_mem, insidePoint_eq⟩ :=
          data.complexInverseMap_mem_complexInside
            (diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two angle.property)
        rw [← insidePoint_eq, planeComplexHomeomorph.symm_apply_apply]
        exact insidePoint_mem
      exact Set.disjoint_left.mp domains.curve_disjoint_inside point_mem_curve path_value_inside
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      right
      rw [data.normalizedInverseArcPlanePath_apply, right_eq]
      rfl
  · intro point point_mem
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at point_mem
    rcases point_mem with rfl | rfl
    · exact ⟨⟨0, (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top).source⟩,
        data.plane_normalizedInverseArcLeftEndpoint_mem_curve center_norm radius_pos radius_lt_two
          energy_lt_top⟩
    · exact ⟨⟨1, (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top).target⟩,
        data.plane_normalizedInverseArcRightEndpoint_mem_curve center_norm radius_pos radius_lt_two
          energy_lt_top⟩

theorem normalizedInverseArcPlanePath_range_inter_boundary
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (boundary : Path
      (data.normalizedInverseArcRightPlaneEndpoint center center_norm radius radius_pos
        radius_lt_two)
      (data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos radius_lt_two))
    (boundary_range_subset : Set.range boundary ⊆ Set.range r) :
    Set.range (data.normalizedInverseArcPlanePath center center_norm radius radius_pos radius_lt_two
        energy_lt_top) ∩ Set.range boundary =
      {data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos radius_lt_two,
        data.normalizedInverseArcRightPlaneEndpoint center center_norm radius radius_pos
          radius_lt_two} := by
  apply Set.Subset.antisymm
  · intro point point_mem
    rw [← data.normalizedInverseArcPlanePath_range_inter_curve center_norm radius_pos radius_lt_two
      energy_lt_top]
    exact ⟨point_mem.1, boundary_range_subset point_mem.2⟩
  · intro point point_mem
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at point_mem
    rcases point_mem with rfl | rfl
    · exact ⟨⟨0, (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top).source⟩, ⟨1, boundary.target⟩⟩
    · exact ⟨⟨1, (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top).target⟩, ⟨0, boundary.source⟩⟩

end JordanInsideRiemannData

structure SimpleCrosscutPathPair (left right : Plane) where
  crosscut : Path left right
  boundary : Path right left
  crosscut_injective : Injective crosscut
  boundary_injective : Injective boundary
  ranges_inter : Set.range crosscut ∩ Set.range boundary = {left, right}

namespace SimpleCrosscutPathPair

noncomputable def loopPath {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    Path left left :=
  pair.crosscut.trans pair.boundary

theorem range_loopPath {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    Set.range pair.loopPath = Set.range pair.crosscut ∪ Set.range pair.boundary :=
  Path.trans_range pair.crosscut pair.boundary

end SimpleCrosscutPathPair

namespace JordanInsideRiemannData.NormalizedInverseArcBoundaryParameters

theorem endpoints_ne
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two) :
    data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two ≠
      data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two := by
  intro endpoints_eq
  apply parameters.left_ne_right
  apply domains.embedding.injective
  rw [parameters.left_eval, parameters.right_eval, endpoints_eq]

theorem rightToLeftBoundaryPath_range_subset_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two) :
    Set.range parameters.rightToLeftBoundaryPath ⊆ Set.range r := by
  intro point point_mem
  rw [← parameters.boundaryPath_ranges_union]
  exact Or.inr point_mem

theorem leftToRightBoundaryPath_symm_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two) :
    Injective parameters.leftToRightBoundaryPath.symm := by
  intro first second path_eq
  apply unitInterval.symm_bijective.injective
  apply parameters.leftToRightBoundaryPath_injective
  change parameters.leftToRightBoundaryPath (unitInterval.symm first) =
    parameters.leftToRightBoundaryPath (unitInterval.symm second) at path_eq
  exact path_eq

theorem leftToRightBoundaryPath_symm_range_subset_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two) :
    Set.range parameters.leftToRightBoundaryPath.symm ⊆ Set.range r := by
  rw [Path.symm_range]
  intro point point_mem
  rw [← parameters.boundaryPath_ranges_union]
  exact Or.inl point_mem

noncomputable def rightBoundaryCrosscut
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    SimpleCrosscutPathPair
      (data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos radius_lt_two)
      (data.normalizedInverseArcRightPlaneEndpoint center center_norm radius radius_pos
        radius_lt_two) where
  crosscut := data.normalizedInverseArcPlanePath center center_norm radius radius_pos radius_lt_two
    energy_lt_top
  boundary := parameters.rightToLeftBoundaryPath
  crosscut_injective := data.normalizedInverseArcPlanePath_injective center_norm radius_pos
    radius_lt_two energy_lt_top parameters.endpoints_ne
  boundary_injective := parameters.rightToLeftBoundaryPath_injective
  ranges_inter := data.normalizedInverseArcPlanePath_range_inter_boundary center_norm radius_pos
    radius_lt_two energy_lt_top parameters.rightToLeftBoundaryPath
    parameters.rightToLeftBoundaryPath_range_subset_curve

noncomputable def leftBoundaryCrosscut
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    SimpleCrosscutPathPair
      (data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos radius_lt_two)
      (data.normalizedInverseArcRightPlaneEndpoint center center_norm radius radius_pos
        radius_lt_two) where
  crosscut := data.normalizedInverseArcPlanePath center center_norm radius radius_pos radius_lt_two
    energy_lt_top
  boundary := parameters.leftToRightBoundaryPath.symm
  crosscut_injective := data.normalizedInverseArcPlanePath_injective center_norm radius_pos
    radius_lt_two energy_lt_top parameters.endpoints_ne
  boundary_injective := parameters.leftToRightBoundaryPath_symm_injective
  ranges_inter := data.normalizedInverseArcPlanePath_range_inter_boundary center_norm radius_pos
    radius_lt_two energy_lt_top parameters.leftToRightBoundaryPath.symm
    parameters.leftToRightBoundaryPath_symm_range_subset_curve

end JordanInsideRiemannData.NormalizedInverseArcBoundaryParameters

end

end Submission
