import Submission.CaratheodoryBoundaryNoCollapsedArc
import Submission.CaratheodoryCrosscutLoops

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

noncomputable section

local instance collisionChordUnitPeriodPositive : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

structure SimpleClosedPathData (point : Plane) where
  path : Path point point
  path_eq_cases : ∀ {first second : unitInterval}, path first = path second →
    first = second ∨ (first = 0 ∧ second = 1) ∨ (first = 1 ∧ second = 0)

namespace SimpleClosedPathData

noncomputable def endpointIntervalMap {point : Plane}
    (data : SimpleClosedPathData point) : Set.Icc (0 : ℝ) (0 + 1) → Plane :=
  data.path ∘ endpointIntervalUnitHomeomorph

theorem endpointIntervalMap_respects_identification {point : Plane}
    (data : SimpleClosedPathData point) (first second : Set.Icc (0 : ℝ) (0 + 1))
    (identified : AddCircle.EndpointIdent (1 : ℝ) 0 first second) :
    data.endpointIntervalMap first = data.endpointIntervalMap second := by
  rcases identified with ⟨_⟩
  unfold endpointIntervalMap
  simp only [Function.comp_apply]
  have lower_eq : endpointIntervalUnitHomeomorph
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) (0 + 1)) = 0 := by
    apply Subtype.ext
    rfl
  have upper_eq : endpointIntervalUnitHomeomorph
      (⟨0 + 1, by norm_num⟩ : Set.Icc (0 : ℝ) (0 + 1)) = 1 := by
    apply Subtype.ext
    norm_num
  rw [lower_eq, upper_eq]
  exact data.path.source.trans data.path.target.symm

noncomputable def endpointQuotientMap {point : Plane}
    (data : SimpleClosedPathData point) :
    Quot (AddCircle.EndpointIdent (1 : ℝ) 0) → Plane :=
  Quot.lift data.endpointIntervalMap data.endpointIntervalMap_respects_identification

theorem endpointQuotientMap_continuous {point : Plane}
    (data : SimpleClosedPathData point) : Continuous data.endpointQuotientMap := by
  apply continuous_quot_lift
  exact data.path.continuous.comp endpointIntervalUnitHomeomorph.continuous

theorem endpointQuotientMap_injective {point : Plane}
    (data : SimpleClosedPathData point) : Injective data.endpointQuotientMap := by
  intro first second values_eq
  induction first using Quot.inductionOn with
  | _ firstPoint =>
      induction second using Quot.inductionOn with
      | _ secondPoint =>
          change data.endpointIntervalMap firstPoint =
            data.endpointIntervalMap secondPoint at values_eq
          rcases data.path_eq_cases values_eq with
            points_eq | endpoints_eq | endpoints_eq
          · have interval_points_eq : firstPoint = secondPoint :=
              endpointIntervalUnitHomeomorph.injective points_eq
            rw [interval_points_eq]
          · let lower : Set.Icc (0 : ℝ) (0 + 1) := ⟨0, by norm_num⟩
            let upper : Set.Icc (0 : ℝ) (0 + 1) := ⟨0 + 1, by norm_num⟩
            have firstPoint_eq : firstPoint = lower := by
              apply Subtype.ext
              have values := congrArg Subtype.val endpoints_eq.1
              rw [endpointIntervalUnitHomeomorph_apply] at values
              simpa [lower] using values
            have secondPoint_eq : secondPoint = upper := by
              apply Subtype.ext
              have values := congrArg Subtype.val endpoints_eq.2
              rw [endpointIntervalUnitHomeomorph_apply] at values
              simpa [upper] using values
            rw [firstPoint_eq, secondPoint_eq]
            exact Quot.sound AddCircle.EndpointIdent.mk
          · let lower : Set.Icc (0 : ℝ) (0 + 1) := ⟨0, by norm_num⟩
            let upper : Set.Icc (0 : ℝ) (0 + 1) := ⟨0 + 1, by norm_num⟩
            have firstPoint_eq : firstPoint = upper := by
              apply Subtype.ext
              have values := congrArg Subtype.val endpoints_eq.1
              rw [endpointIntervalUnitHomeomorph_apply] at values
              simpa [upper] using values
            have secondPoint_eq : secondPoint = lower := by
              apply Subtype.ext
              have values := congrArg Subtype.val endpoints_eq.2
              rw [endpointIntervalUnitHomeomorph_apply] at values
              simpa [lower] using values
            rw [firstPoint_eq, secondPoint_eq]
            exact (Quot.sound AddCircle.EndpointIdent.mk).symm

theorem range_endpointQuotientMap {point : Plane}
    (data : SimpleClosedPathData point) :
    Set.range data.endpointQuotientMap = Set.range data.path := by
  apply Set.Subset.antisymm
  · rintro value ⟨quotientPoint, rfl⟩
    induction quotientPoint using Quot.inductionOn with
    | _ intervalPoint =>
        exact ⟨endpointIntervalUnitHomeomorph intervalPoint, rfl⟩
  · rintro value ⟨parameter, rfl⟩
    let intervalPoint := endpointIntervalUnitHomeomorph.symm parameter
    refine ⟨Quot.mk _ intervalPoint, ?_⟩
    change data.path (endpointIntervalUnitHomeomorph intervalPoint) = data.path parameter
    rw [endpointIntervalUnitHomeomorph.apply_symm_apply]

noncomputable def addCircleMap {point : Plane} (data : SimpleClosedPathData point) :
    AddCircle (1 : ℝ) → Plane :=
  data.endpointQuotientMap ∘ AddCircle.homeoIccQuot (1 : ℝ) 0

theorem addCircleMap_continuous {point : Plane} (data : SimpleClosedPathData point) :
    Continuous data.addCircleMap :=
  data.endpointQuotientMap_continuous.comp
    (AddCircle.homeoIccQuot (1 : ℝ) 0).continuous

theorem addCircleMap_injective {point : Plane} (data : SimpleClosedPathData point) :
    Injective data.addCircleMap :=
  data.endpointQuotientMap_injective.comp (AddCircle.homeoIccQuot (1 : ℝ) 0).injective

noncomputable def circleMap {point : Plane} (data : SimpleClosedPathData point) :
    Circle → Plane :=
  data.addCircleMap ∘ (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm

theorem circleMap_continuous {point : Plane} (data : SimpleClosedPathData point) :
    Continuous data.circleMap :=
  data.addCircleMap_continuous.comp
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm.continuous

theorem circleMap_injective {point : Plane} (data : SimpleClosedPathData point) :
    Injective data.circleMap :=
  data.addCircleMap_injective.comp
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm.injective

noncomputable def sphereMap {point : Plane} (data : SimpleClosedPathData point) :
    UnitSphere → Plane :=
  data.circleMap ∘ JordanCurveExt.Transport.sphereEquiv

theorem sphereMap_continuous {point : Plane} (data : SimpleClosedPathData point) :
    Continuous data.sphereMap :=
  data.circleMap_continuous.comp JordanCurveExt.Transport.sphereEquiv.continuous

theorem sphereMap_injective {point : Plane} (data : SimpleClosedPathData point) :
    Injective data.sphereMap :=
  data.circleMap_injective.comp JordanCurveExt.Transport.sphereEquiv.injective

theorem range_sphereMap {point : Plane} (data : SimpleClosedPathData point) :
    Set.range data.sphereMap = Set.range data.path := by
  rw [sphereMap, JordanCurveExt.Transport.sphereEquiv.surjective.range_comp,
    circleMap,
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm.surjective.range_comp,
    addCircleMap, (AddCircle.homeoIccQuot (1 : ℝ) 0).surjective.range_comp,
    data.range_endpointQuotientMap]

theorem sphereMap_isClosedEmbedding {point : Plane}
    (data : SimpleClosedPathData point) : Topology.IsClosedEmbedding data.sphereMap := by
  letI : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
  exact data.sphereMap_continuous.isClosedEmbedding data.sphereMap_injective

theorem sphereMap_range_isCompact {point : Plane}
    (data : SimpleClosedPathData point) : IsCompact (Set.range data.sphereMap) := by
  letI : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
  exact isCompact_range data.sphereMap_continuous

theorem sphereMap_range_isClosed {point : Plane}
    (data : SimpleClosedPathData point) : IsClosed (Set.range data.sphereMap) :=
  data.sphereMap_range_isCompact.isClosed

noncomputable def jordanDomainData {point : Plane}
    (data : SimpleClosedPathData point) : JordanDomainData data.sphereMap :=
  Submission.jordanDomainData data.sphereMap data.sphereMap_isClosedEmbedding
    data.sphereMap_range_isCompact data.sphereMap_range_isClosed

end SimpleClosedPathData

def complexUnitSphereToClosedUnitDisk
    (point : Metric.sphere (0 : ℂ) 1) : ComplexClosedUnitDisk :=
  ⟨point, Metric.sphere_subset_closedBall point.property⟩

@[simp]
theorem coe_complexUnitSphereToClosedUnitDisk
    (point : Metric.sphere (0 : ℂ) 1) :
    (complexUnitSphereToClosedUnitDisk point : ℂ) = point :=
  rfl

noncomputable def complexClosedUnitDiskChord
    (left right : Metric.sphere (0 : ℂ) 1) :
    Path (complexUnitSphereToClosedUnitDisk left)
      (complexUnitSphereToClosedUnitDisk right) where
  toFun parameter :=
    ⟨Path.segment (left : ℂ) (right : ℂ) parameter,
      (convex_closedBall (0 : ℂ) 1).segment_subset
        (Metric.sphere_subset_closedBall left.property)
        (Metric.sphere_subset_closedBall right.property)
        (by rw [← Path.range_segment]; exact Set.mem_range_self parameter)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (Path.segment (left : ℂ) (right : ℂ)).continuous
  source' := by
    apply Subtype.ext
    exact (Path.segment (left : ℂ) (right : ℂ)).source
  target' := by
    apply Subtype.ext
    exact (Path.segment (left : ℂ) (right : ℂ)).target

@[simp]
theorem coe_complexClosedUnitDiskChord
    (left right : Metric.sphere (0 : ℂ) 1) (parameter : unitInterval) :
    (complexClosedUnitDiskChord left right parameter : ℂ) =
      Path.segment (left : ℂ) (right : ℂ) parameter :=
  rfl

theorem complexClosedUnitDiskChord_injective
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right) :
    Function.Injective (complexClosedUnitDiskChord left right) := by
  intro first second chord_eq
  apply Path.segment_injective_of_ne (fun values_eq ↦ left_ne_right (Subtype.ext values_eq))
  exact congrArg Subtype.val chord_eq

theorem complexClosedUnitDiskChord_mem_openSegment
    (left right : Metric.sphere (0 : ℂ) 1) (parameter : unitInterval)
    (parameter_ne_zero : parameter ≠ 0) (parameter_ne_one : parameter ≠ 1) :
    (complexClosedUnitDiskChord left right parameter : ℂ) ∈
      openSegment ℝ (left : ℂ) (right : ℂ) := by
  rw [coe_complexClosedUnitDiskChord]
  exact lineMap_mem_openSegment (𝕜 := ℝ) (left : ℂ) (right : ℂ)
    ⟨unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr parameter_ne_zero),
      unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr parameter_ne_one)⟩

theorem complexClosedUnitDiskChord_mem_ball
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right)
    (parameter : unitInterval) (parameter_ne_zero : parameter ≠ 0)
    (parameter_ne_one : parameter ≠ 1) :
    (complexClosedUnitDiskChord left right parameter : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  apply openSegment_subset_ball_of_ne
    (Metric.sphere_subset_closedBall left.property)
    (Metric.sphere_subset_closedBall right.property)
    (fun values_eq ↦ left_ne_right (Subtype.ext values_eq))
  exact complexClosedUnitDiskChord_mem_openSegment left right parameter
    parameter_ne_zero parameter_ne_one

theorem complexUnitSphereToClosedUnitDisk_not_mem_ball
    (point : Metric.sphere (0 : ℂ) 1) :
    (complexUnitSphereToClosedUnitDisk point : ℂ) ∉ Metric.ball (0 : ℂ) 1 :=
  Set.disjoint_left.mp Metric.sphere_disjoint_ball point.property

namespace JordanInsideRiemannData

theorem normalizedInversePlaneClosedDiskMap_complexUnitSphereToClosedUnitDisk
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : Metric.sphere (0 : ℂ) 1) :
    data.normalizedInversePlaneClosedDiskMap
        (complexUnitSphereToClosedUnitDisk point) =
      data.normalizedInversePlaneBoundaryMap point := by
  rw [data.normalizedInversePlaneClosedDiskMap_apply_of_not_mem_ball
    (complexUnitSphereToClosedUnitDisk point)
    (complexUnitSphereToClosedUnitDisk_not_mem_ball point)]
  apply Subtype.ext
  rfl

noncomputable def normalizedInversePlaneChordPath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) :
    Path (data.normalizedInversePlaneBoundaryMap left : Plane)
      (data.normalizedInversePlaneBoundaryMap right : Plane) where
  toFun parameter :=
    (data.normalizedInversePlaneClosedDiskMap
      (complexClosedUnitDiskChord left right parameter) : Plane)
  continuous_toFun :=
    continuous_subtype_val.comp
      (data.normalizedInversePlaneClosedDiskMap_continuous.comp
        (complexClosedUnitDiskChord left right).continuous)
  source' := by
    rw [(complexClosedUnitDiskChord left right).source,
      data.normalizedInversePlaneClosedDiskMap_complexUnitSphereToClosedUnitDisk]
  target' := by
    rw [(complexClosedUnitDiskChord left right).target,
      data.normalizedInversePlaneClosedDiskMap_complexUnitSphereToClosedUnitDisk]

@[simp]
theorem normalizedInversePlaneChordPath_apply
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (parameter : unitInterval) :
    data.normalizedInversePlaneChordPath left right parameter =
      (data.normalizedInversePlaneClosedDiskMap
        (complexClosedUnitDiskChord left right parameter) : Plane) :=
  rfl

theorem normalizedInversePlaneChordPath_apply_of_interior
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right)
    (parameter : unitInterval) (parameter_ne_zero : parameter ≠ 0)
    (parameter_ne_one : parameter ≠ 1) :
    data.normalizedInversePlaneChordPath left right parameter =
      data.normalizedInversePlaneValue
        (complexClosedUnitDiskChord left right parameter : ℂ) := by
  rw [normalizedInversePlaneChordPath_apply,
    data.normalizedInversePlaneClosedDiskMap_apply_of_mem_ball
      (complexClosedUnitDiskChord left right parameter)
      (complexClosedUnitDiskChord_mem_ball left_ne_right parameter
        parameter_ne_zero parameter_ne_one)]
  rfl

theorem normalizedInversePlaneChordPath_interior_mem_inside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right)
    (parameter : unitInterval) (parameter_ne_zero : parameter ≠ 0)
    (parameter_ne_one : parameter ≠ 1) :
    data.normalizedInversePlaneChordPath left right parameter ∈ domains.inside := by
  rw [data.normalizedInversePlaneChordPath_apply_of_interior left_ne_right parameter
    parameter_ne_zero parameter_ne_one]
  exact data.normalizedInversePlaneValue_mem_originalInside
    (complexClosedUnitDiskChord_mem_ball left_ne_right parameter
      parameter_ne_zero parameter_ne_one)

theorem normalizedInversePlaneChordPath_interior_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right)
    {first second : unitInterval}
    (first_ne_zero : first ≠ 0) (first_ne_one : first ≠ 1)
    (second_ne_zero : second ≠ 0) (second_ne_one : second ≠ 1)
    (path_eq : data.normalizedInversePlaneChordPath left right first =
      data.normalizedInversePlaneChordPath left right second) :
    first = second := by
  rw [data.normalizedInversePlaneChordPath_apply_of_interior left_ne_right first
      first_ne_zero first_ne_one,
    data.normalizedInversePlaneChordPath_apply_of_interior left_ne_right second
      second_ne_zero second_ne_one] at path_eq
  have inverse_eq :
      data.complexInverseMap (complexClosedUnitDiskChord left right first : ℂ) =
        data.complexInverseMap (complexClosedUnitDiskChord left right second : ℂ) := by
    apply planeComplexHomeomorph.symm.injective
    exact path_eq
  have chord_eq : complexClosedUnitDiskChord left right first =
      complexClosedUnitDiskChord left right second := by
    apply Subtype.ext
    apply data.complexInverseMap_injOn_unitBall
    · exact complexClosedUnitDiskChord_mem_ball left_ne_right first
        first_ne_zero first_ne_one
    · exact complexClosedUnitDiskChord_mem_ball left_ne_right second
        second_ne_zero second_ne_one
    · exact inverse_eq
  exact complexClosedUnitDiskChord_injective left_ne_right chord_eq

theorem normalizedInversePlaneChordPath_leftEndpoint_ne_interior
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right)
    (parameter : unitInterval) (parameter_ne_zero : parameter ≠ 0)
    (parameter_ne_one : parameter ≠ 1) :
    (data.normalizedInversePlaneBoundaryMap left : Plane) ≠
      data.normalizedInversePlaneChordPath left right parameter := by
  intro endpoint_eq
  have endpoint_mem_curve :=
    data.normalizedInversePlaneBoundaryValue_mem_curve (complexUnitSphere_norm left)
  have interior_mem := data.normalizedInversePlaneChordPath_interior_mem_inside
    left_ne_right parameter parameter_ne_zero parameter_ne_one
  exact Set.disjoint_left.mp domains.curve_disjoint_inside endpoint_mem_curve
    (endpoint_eq ▸ interior_mem)

theorem normalizedInversePlaneChordPath_rightEndpoint_ne_interior
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right)
    (parameter : unitInterval) (parameter_ne_zero : parameter ≠ 0)
    (parameter_ne_one : parameter ≠ 1) :
    (data.normalizedInversePlaneBoundaryMap right : Plane) ≠
      data.normalizedInversePlaneChordPath left right parameter := by
  intro endpoint_eq
  have endpoint_mem_curve :=
    data.normalizedInversePlaneBoundaryValue_mem_curve (complexUnitSphere_norm right)
  have interior_mem := data.normalizedInversePlaneChordPath_interior_mem_inside
    left_ne_right parameter parameter_ne_zero parameter_ne_one
  exact Set.disjoint_left.mp domains.curve_disjoint_inside endpoint_mem_curve
    (endpoint_eq ▸ interior_mem)

theorem normalizedInversePlaneChordPath_eq_cases
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right)
    {first second : unitInterval}
    (path_eq : data.normalizedInversePlaneChordPath left right first =
      data.normalizedInversePlaneChordPath left right second) :
    first = second ∨ (first = 0 ∧ second = 1) ∨ (first = 1 ∧ second = 0) := by
  rcases eq_or_ne first 0 with first_eq | first_ne_zero
  · rcases eq_or_ne second 0 with second_eq | second_ne_zero
    · left
      exact first_eq.trans second_eq.symm
    · rcases eq_or_ne second 1 with second_eq | second_ne_one
      · right
        left
        exact ⟨first_eq, second_eq⟩
      · exfalso
        apply data.normalizedInversePlaneChordPath_leftEndpoint_ne_interior left_ne_right
          second second_ne_zero second_ne_one
        calc
          (data.normalizedInversePlaneBoundaryMap left : Plane) =
              data.normalizedInversePlaneChordPath left right 0 :=
            (data.normalizedInversePlaneChordPath left right).source.symm
          _ = data.normalizedInversePlaneChordPath left right second := by
            simpa only [first_eq] using path_eq
  · rcases eq_or_ne first 1 with first_eq | first_ne_one
    · rcases eq_or_ne second 0 with second_eq | second_ne_zero
      · right
        right
        exact ⟨first_eq, second_eq⟩
      · rcases eq_or_ne second 1 with second_eq | second_ne_one
        · left
          exact first_eq.trans second_eq.symm
        · exfalso
          apply data.normalizedInversePlaneChordPath_rightEndpoint_ne_interior left_ne_right
            second second_ne_zero second_ne_one
          calc
            (data.normalizedInversePlaneBoundaryMap right : Plane) =
                data.normalizedInversePlaneChordPath left right 1 :=
              (data.normalizedInversePlaneChordPath left right).target.symm
            _ = data.normalizedInversePlaneChordPath left right second := by
              simpa only [first_eq] using path_eq
    · rcases eq_or_ne second 0 with second_eq | second_ne_zero
      · exfalso
        apply data.normalizedInversePlaneChordPath_leftEndpoint_ne_interior left_ne_right
          first first_ne_zero first_ne_one
        calc
          (data.normalizedInversePlaneBoundaryMap left : Plane) =
              data.normalizedInversePlaneChordPath left right 0 :=
            (data.normalizedInversePlaneChordPath left right).source.symm
          _ = data.normalizedInversePlaneChordPath left right first := by
            simpa only [second_eq] using path_eq.symm
      · rcases eq_or_ne second 1 with second_eq | second_ne_one
        · exfalso
          apply data.normalizedInversePlaneChordPath_rightEndpoint_ne_interior left_ne_right
            first first_ne_zero first_ne_one
          calc
            (data.normalizedInversePlaneBoundaryMap right : Plane) =
                data.normalizedInversePlaneChordPath left right 1 :=
              (data.normalizedInversePlaneChordPath left right).target.symm
            _ = data.normalizedInversePlaneChordPath left right first := by
              simpa only [second_eq] using path_eq.symm
        · left
          exact data.normalizedInversePlaneChordPath_interior_injective left_ne_right
            first_ne_zero first_ne_one second_ne_zero second_ne_one path_eq

noncomputable def normalizedInversePlaneCollisionChordPath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    Path (data.normalizedInversePlaneBoundaryMap left : Plane)
      (data.normalizedInversePlaneBoundaryMap left : Plane) :=
  (data.normalizedInversePlaneChordPath left right).cast rfl
    (congrArg Subtype.val endpoints_eq)

@[simp]
theorem normalizedInversePlaneCollisionChordPath_apply
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) (parameter : unitInterval) :
    data.normalizedInversePlaneCollisionChordPath left right endpoints_eq parameter =
      data.normalizedInversePlaneChordPath left right parameter :=
  rfl

noncomputable def normalizedInversePlaneCollisionChordPathData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    SimpleClosedPathData (data.normalizedInversePlaneBoundaryMap left : Plane) where
  path := data.normalizedInversePlaneCollisionChordPath left right endpoints_eq
  path_eq_cases path_eq := by
    apply data.normalizedInversePlaneChordPath_eq_cases left_ne_right
    exact path_eq

theorem normalizedInversePlaneChordPath_range_inter_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    {left right : Metric.sphere (0 : ℂ) 1} (left_ne_right : left ≠ right) :
    Set.range (data.normalizedInversePlaneChordPath left right) ∩ Set.range r =
      {(data.normalizedInversePlaneBoundaryMap left : Plane),
        (data.normalizedInversePlaneBoundaryMap right : Plane)} := by
  apply Set.Subset.antisymm
  · rintro value ⟨⟨parameter, rfl⟩, value_mem_curve⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases eq_or_ne parameter 0 with parameter_eq | parameter_ne_zero
    · left
      simpa only [parameter_eq] using
        (data.normalizedInversePlaneChordPath left right).source
    · rcases eq_or_ne parameter 1 with parameter_eq | parameter_ne_one
      · right
        simpa only [parameter_eq] using
          (data.normalizedInversePlaneChordPath left right).target
      · exact (Set.disjoint_left.mp domains.curve_disjoint_inside value_mem_curve
          (data.normalizedInversePlaneChordPath_interior_mem_inside left_ne_right parameter
            parameter_ne_zero parameter_ne_one)).elim
  · intro value value_mem
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at value_mem
    rcases value_mem with rfl | rfl
    · exact ⟨⟨0, (data.normalizedInversePlaneChordPath left right).source⟩,
        data.normalizedInversePlaneBoundaryValue_mem_curve (complexUnitSphere_norm left)⟩
    · exact ⟨⟨1, (data.normalizedInversePlaneChordPath left right).target⟩,
        data.normalizedInversePlaneBoundaryValue_mem_curve (complexUnitSphere_norm right)⟩

noncomputable def normalizedInversePlaneCollisionChordLoopMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    UnitSphere → Plane :=
  (data.normalizedInversePlaneCollisionChordPathData left right left_ne_right
    endpoints_eq).sphereMap

theorem normalizedInversePlaneCollisionChordLoopMap_continuous
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    Continuous (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
      endpoints_eq) :=
  (data.normalizedInversePlaneCollisionChordPathData left right left_ne_right
    endpoints_eq).sphereMap_continuous

theorem normalizedInversePlaneCollisionChordLoopMap_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    Function.Injective (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
      endpoints_eq) :=
  (data.normalizedInversePlaneCollisionChordPathData left right left_ne_right
    endpoints_eq).sphereMap_injective

theorem normalizedInversePlaneCollisionChordLoopMap_isClosedEmbedding
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    Topology.IsClosedEmbedding
      (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right endpoints_eq) :=
  (data.normalizedInversePlaneCollisionChordPathData left right left_ne_right
    endpoints_eq).sphereMap_isClosedEmbedding

theorem range_normalizedInversePlaneCollisionChordLoopMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    Set.range (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
      endpoints_eq) = Set.range (data.normalizedInversePlaneChordPath left right) := by
  rw [normalizedInversePlaneCollisionChordLoopMap,
    SimpleClosedPathData.range_sphereMap]
  rfl

theorem normalizedInversePlaneCollisionChordLoopMap_range_inter_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    Set.range (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
        endpoints_eq) ∩ Set.range r =
      {(data.normalizedInversePlaneBoundaryMap left : Plane)} := by
  rw [data.range_normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
    endpoints_eq,
    data.normalizedInversePlaneChordPath_range_inter_curve left_ne_right]
  have endpoint_plane_eq :
      (data.normalizedInversePlaneBoundaryMap left : Plane) =
        (data.normalizedInversePlaneBoundaryMap right : Plane) :=
    congrArg Subtype.val endpoints_eq
  rw [← endpoint_plane_eq]
  simp

noncomputable def normalizedInversePlaneCollisionChordJordanDomainData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right) :
    JordanDomainData
      (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right endpoints_eq) :=
  (data.normalizedInversePlaneCollisionChordPathData left right left_ne_right
    endpoints_eq).jordanDomainData

end JordanInsideRiemannData

end

end Submission
