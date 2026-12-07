import Submission.CaratheodoryArcPlaneLoop

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcLoopMap_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Set.range (data.normalizedInverseArcLoopMap center center_norm radius radius_pos radius_lt_two
      endpoints_eq) =
      Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
        radius_lt_two) := by
  letI : Fact (0 < normalizedArcPeriod radius) :=
    ⟨by dsimp [normalizedArcPeriod]; linarith [diskCircleHalfAngle_pos radius_lt_two]⟩
  ext value
  constructor
  · rintro ⟨loopPoint, rfl⟩
    rw [normalizedInverseArcLoopMap]
    simp only [Function.comp_apply]
    generalize quotient_eq : AddCircle.homeoIccQuot (normalizedArcPeriod radius)
      (-diskCircleHalfAngle radius) loopPoint = quotientPoint
    induction quotientPoint using Quot.inductionOn with
    | _ intervalPoint =>
        exact ⟨(normalizedArcClosureIccHomeomorph radius radius_lt_two).symm intervalPoint, rfl⟩
  · rintro ⟨angle, rfl⟩
    let intervalPoint := normalizedArcClosureIccHomeomorph radius radius_lt_two angle
    let loopPoint : AddCircle (normalizedArcPeriod radius) :=
      (AddCircle.homeoIccQuot (normalizedArcPeriod radius)
        (-diskCircleHalfAngle radius)).symm (Quot.mk _ intervalPoint)
    refine ⟨loopPoint, ?_⟩
    rw [normalizedInverseArcLoopMap]
    simp only [Function.comp_apply]
    rw [show AddCircle.homeoIccQuot (normalizedArcPeriod radius)
        (-diskCircleHalfAngle radius) loopPoint = Quot.mk _ intervalPoint by simp [loopPoint]]
    change data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        ((normalizedArcClosureIccHomeomorph radius radius_lt_two).symm intervalPoint) = _
    simp [intervalPoint]

theorem normalizedInverseArcStandardLoopMap_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Set.range
        (data.normalizedInverseArcStandardLoopMap center center_norm radius radius_pos radius_lt_two
          endpoints_eq) =
      Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
        radius_lt_two) := by
  rw [normalizedInverseArcStandardLoopMap,
    (AddCircle.homeomorphCircle (normalizedArcPeriod_ne_zero radius_lt_two)).symm.surjective.range_comp]
  exact data.normalizedInverseArcLoopMap_range center center_norm radius radius_pos radius_lt_two
    endpoints_eq

theorem normalizedInverseArcPlaneLoopMap_complex_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    planeComplexHomeomorph '' Set.range
        (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos radius_lt_two
          endpoints_eq) =
      ((↑) : closure (complexJordanInside domains) → ℂ) ''
        Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
          radius_lt_two) := by
  rw [data.normalizedInverseArcPlaneLoopMap_range_transport center center_norm radius radius_pos
      radius_lt_two endpoints_eq,
    data.normalizedInverseArcStandardLoopMap_range center center_norm radius radius_pos radius_lt_two
      endpoints_eq]

end JordanInsideRiemannData

end Submission
