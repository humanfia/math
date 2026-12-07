import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Submission.CaratheodoryCrosscutPaths

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

noncomputable section

local instance unitPeriodPositive : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable def endpointIntervalUnitHomeomorph :
    Set.Icc (0 : ℝ) (0 + 1) ≃ₜ unitInterval :=
  Homeomorph.setCongr (by norm_num)

@[simp]
theorem endpointIntervalUnitHomeomorph_apply (point : Set.Icc (0 : ℝ) (0 + 1)) :
    (endpointIntervalUnitHomeomorph point : ℝ) = point :=
  rfl

namespace SimpleCrosscutPathPair

theorem loopPath_eq_cases {left right : Plane} (pair : SimpleCrosscutPathPair left right)
    {first second : unitInterval} (path_eq : pair.loopPath first = pair.loopPath second) :
    first = second ∨ (first = 0 ∧ second = 1) ∨ (first = 1 ∧ second = 0) := by
  have cross_boundary_case (crossParameter boundaryParameter : unitInterval)
      (cross_half : (crossParameter : ℝ) ≤ 1 / 2)
      (boundary_half : ¬(boundaryParameter : ℝ) ≤ 1 / 2)
      (values_eq : pair.loopPath crossParameter = pair.loopPath boundaryParameter) :
      crossParameter = boundaryParameter ∨
        (crossParameter = 0 ∧ boundaryParameter = 1) := by
    change (pair.crosscut.trans pair.boundary) crossParameter =
      (pair.crosscut.trans pair.boundary) boundaryParameter at values_eq
    conv at values_eq =>
      lhs
      rw [Path.trans_apply, dif_pos cross_half]
    conv at values_eq =>
      rhs
      rw [Path.trans_apply, dif_neg boundary_half]
    let crossPart : unitInterval :=
      ⟨2 * (crossParameter : ℝ),
        (unitInterval.mul_pos_mem_iff (by norm_num : (0 : ℝ) < 2)).2
          ⟨crossParameter.property.1, cross_half⟩⟩
    let boundaryPart : unitInterval :=
      ⟨2 * (boundaryParameter : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.mp boundary_half).le, boundaryParameter.property.2⟩⟩
    change pair.crosscut crossPart = pair.boundary boundaryPart at values_eq
    have intersection_mem : pair.crosscut crossPart ∈
        Set.range pair.crosscut ∩ Set.range pair.boundary :=
      ⟨Set.mem_range_self crossPart, ⟨boundaryPart, values_eq.symm⟩⟩
    rw [pair.ranges_inter] at intersection_mem
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at intersection_mem
    rcases intersection_mem with value_eq_left | value_eq_right
    · have crossPart_eq_zero : crossPart = 0 :=
        pair.crosscut_injective (value_eq_left.trans pair.crosscut.source.symm)
      have boundaryPart_eq_one : boundaryPart = 1 :=
        pair.boundary_injective
          ((values_eq.symm.trans value_eq_left).trans pair.boundary.target.symm)
      right
      constructor
      · apply Subtype.ext
        have values := congrArg Subtype.val crossPart_eq_zero
        change 2 * (crossParameter : ℝ) = 0 at values
        change (crossParameter : ℝ) = 0
        linarith
      · apply Subtype.ext
        have values := congrArg Subtype.val boundaryPart_eq_one
        change 2 * (boundaryParameter : ℝ) - 1 = 1 at values
        change (boundaryParameter : ℝ) = 1
        linarith
    · have crossPart_eq_one : crossPart = 1 :=
        pair.crosscut_injective (value_eq_right.trans pair.crosscut.target.symm)
      have boundaryPart_eq_zero : boundaryPart = 0 :=
        pair.boundary_injective
          ((values_eq.symm.trans value_eq_right).trans pair.boundary.source.symm)
      left
      apply Subtype.ext
      have cross_values := congrArg Subtype.val crossPart_eq_one
      have boundary_values := congrArg Subtype.val boundaryPart_eq_zero
      change 2 * (crossParameter : ℝ) = 1 at cross_values
      change 2 * (boundaryParameter : ℝ) - 1 = 0 at boundary_values
      linarith
  by_cases first_half : (first : ℝ) ≤ 1 / 2
  · by_cases second_half : (second : ℝ) ≤ 1 / 2
    · have values_eq := path_eq
      change (pair.crosscut.trans pair.boundary) first =
        (pair.crosscut.trans pair.boundary) second at values_eq
      conv at values_eq =>
        lhs
        rw [Path.trans_apply, dif_pos first_half]
      conv at values_eq =>
        rhs
        rw [Path.trans_apply, dif_pos second_half]
      left
      apply Subtype.ext
      have parameters_eq := pair.crosscut_injective values_eq
      have values := congrArg Subtype.val parameters_eq
      change 2 * (first : ℝ) = 2 * (second : ℝ) at values
      linarith
    · rcases cross_boundary_case first second first_half second_half path_eq with
        parameters_eq | endpoints_eq
      · exact Or.inl parameters_eq
      · exact Or.inr (Or.inl endpoints_eq)
  · by_cases second_half : (second : ℝ) ≤ 1 / 2
    · rcases cross_boundary_case second first second_half first_half path_eq.symm with
        parameters_eq | endpoints_eq
      · exact Or.inl parameters_eq.symm
      · exact Or.inr (Or.inr ⟨endpoints_eq.2, endpoints_eq.1⟩)
    · have values_eq := path_eq
      change (pair.crosscut.trans pair.boundary) first =
        (pair.crosscut.trans pair.boundary) second at values_eq
      conv at values_eq =>
        lhs
        rw [Path.trans_apply, dif_neg first_half]
      conv at values_eq =>
        rhs
        rw [Path.trans_apply, dif_neg second_half]
      left
      apply Subtype.ext
      have parameters_eq := pair.boundary_injective values_eq
      have values := congrArg Subtype.val parameters_eq
      change 2 * (first : ℝ) - 1 = 2 * (second : ℝ) - 1 at values
      linarith

noncomputable def endpointIntervalMap {left right : Plane}
    (pair : SimpleCrosscutPathPair left right) : Set.Icc (0 : ℝ) (0 + 1) → Plane :=
  pair.loopPath ∘ endpointIntervalUnitHomeomorph

theorem endpointIntervalMap_respects_identification {left right : Plane}
    (pair : SimpleCrosscutPathPair left right) (first second : Set.Icc (0 : ℝ) (0 + 1))
    (identified : AddCircle.EndpointIdent (1 : ℝ) 0 first second) :
    pair.endpointIntervalMap first = pair.endpointIntervalMap second := by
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
  exact pair.loopPath.source.trans pair.loopPath.target.symm

noncomputable def endpointQuotientMap {left right : Plane}
    (pair : SimpleCrosscutPathPair left right) :
    Quot (AddCircle.EndpointIdent (1 : ℝ) 0) → Plane :=
  Quot.lift pair.endpointIntervalMap pair.endpointIntervalMap_respects_identification

theorem endpointQuotientMap_continuous {left right : Plane}
    (pair : SimpleCrosscutPathPair left right) : Continuous pair.endpointQuotientMap := by
  apply continuous_quot_lift
  exact pair.loopPath.continuous.comp endpointIntervalUnitHomeomorph.continuous

theorem endpointQuotientMap_injective {left right : Plane}
    (pair : SimpleCrosscutPathPair left right) : Injective pair.endpointQuotientMap := by
  intro first second values_eq
  induction first using Quot.inductionOn with
  | _ firstPoint =>
      induction second using Quot.inductionOn with
      | _ secondPoint =>
          change pair.endpointIntervalMap firstPoint =
            pair.endpointIntervalMap secondPoint at values_eq
          rcases pair.loopPath_eq_cases values_eq with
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

theorem range_endpointQuotientMap {left right : Plane}
    (pair : SimpleCrosscutPathPair left right) :
    Set.range pair.endpointQuotientMap = Set.range pair.loopPath := by
  apply Set.Subset.antisymm
  · rintro point ⟨quotientPoint, rfl⟩
    induction quotientPoint using Quot.inductionOn with
    | _ intervalPoint =>
        exact ⟨endpointIntervalUnitHomeomorph intervalPoint, rfl⟩
  · rintro point ⟨parameter, rfl⟩
    let intervalPoint := endpointIntervalUnitHomeomorph.symm parameter
    refine ⟨Quot.mk _ intervalPoint, ?_⟩
    change pair.loopPath (endpointIntervalUnitHomeomorph intervalPoint) =
      pair.loopPath parameter
    rw [endpointIntervalUnitHomeomorph.apply_symm_apply]

noncomputable def addCircleMap {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    AddCircle (1 : ℝ) → Plane :=
  pair.endpointQuotientMap ∘ AddCircle.homeoIccQuot (1 : ℝ) 0

theorem addCircleMap_continuous {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    Continuous pair.addCircleMap :=
  pair.endpointQuotientMap_continuous.comp
    (AddCircle.homeoIccQuot (1 : ℝ) 0).continuous

theorem addCircleMap_injective {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    Injective pair.addCircleMap :=
  pair.endpointQuotientMap_injective.comp (AddCircle.homeoIccQuot (1 : ℝ) 0).injective

noncomputable def circleMap {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    Circle → Plane :=
  pair.addCircleMap ∘ (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm

theorem circleMap_continuous {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    Continuous pair.circleMap :=
  pair.addCircleMap_continuous.comp
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm.continuous

theorem circleMap_injective {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    Injective pair.circleMap :=
  pair.addCircleMap_injective.comp
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm.injective

noncomputable def sphereMap {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    UnitSphere → Plane :=
  pair.circleMap ∘ JordanCurveExt.Transport.sphereEquiv

theorem sphereMap_continuous {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    Continuous pair.sphereMap :=
  pair.circleMap_continuous.comp JordanCurveExt.Transport.sphereEquiv.continuous

theorem sphereMap_injective {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    Injective pair.sphereMap :=
  pair.circleMap_injective.comp JordanCurveExt.Transport.sphereEquiv.injective

theorem range_sphereMap {left right : Plane} (pair : SimpleCrosscutPathPair left right) :
    Set.range pair.sphereMap = Set.range pair.loopPath := by
  rw [sphereMap, JordanCurveExt.Transport.sphereEquiv.surjective.range_comp,
    circleMap,
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm.surjective.range_comp,
    addCircleMap, (AddCircle.homeoIccQuot (1 : ℝ) 0).surjective.range_comp,
    pair.range_endpointQuotientMap]

theorem sphereMap_isClosedEmbedding {left right : Plane}
    (pair : SimpleCrosscutPathPair left right) : Topology.IsClosedEmbedding pair.sphereMap := by
  letI : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
  exact pair.sphereMap_continuous.isClosedEmbedding pair.sphereMap_injective

theorem sphereMap_range_isCompact {left right : Plane}
    (pair : SimpleCrosscutPathPair left right) : IsCompact (Set.range pair.sphereMap) := by
  letI : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
  exact isCompact_range pair.sphereMap_continuous

theorem sphereMap_range_isClosed {left right : Plane}
    (pair : SimpleCrosscutPathPair left right) : IsClosed (Set.range pair.sphereMap) :=
  pair.sphereMap_range_isCompact.isClosed

noncomputable def jordanDomainData {left right : Plane}
    (pair : SimpleCrosscutPathPair left right) : JordanDomainData pair.sphereMap :=
  Submission.jordanDomainData pair.sphereMap pair.sphereMap_isClosedEmbedding
    pair.sphereMap_range_isCompact pair.sphereMap_range_isClosed

end SimpleCrosscutPathPair

namespace JordanInsideRiemannData.NormalizedInverseArcBoundaryParameters

noncomputable def rightCrosscutJordanDomainData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    JordanDomainData (parameters.rightBoundaryCrosscut energy_lt_top).sphereMap :=
  (parameters.rightBoundaryCrosscut energy_lt_top).jordanDomainData

noncomputable def leftCrosscutJordanDomainData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    JordanDomainData (parameters.leftBoundaryCrosscut energy_lt_top).sphereMap :=
  (parameters.leftBoundaryCrosscut energy_lt_top).jordanDomainData

end JordanInsideRiemannData.NormalizedInverseArcBoundaryParameters

end

end Submission
