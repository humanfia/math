import Submission.CaratheodoryNoncollisionBoundaryTail

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

namespace JordanInsideRiemannData.NormalizedInverseArcBoundaryParameters

noncomputable section

noncomputable def selectedBoundaryCrosscut
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :=
  if Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv parameters.left)
      (JordanCurveExt.Transport.sphereEquiv parameters.right) ≤
      Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv parameters.right)
        (JordanCurveExt.Transport.sphereEquiv parameters.left) then
    parameters.leftBoundaryCrosscut energy_lt_top
  else
    parameters.rightBoundaryCrosscut energy_lt_top

noncomputable def selectedCrosscutJordanDomainData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    JordanDomainData (parameters.selectedBoundaryCrosscut energy_lt_top).sphereMap :=
  (parameters.selectedBoundaryCrosscut energy_lt_top).jordanDomainData

theorem selectedBoundaryCrosscut_eq_cases
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    parameters.selectedBoundaryCrosscut energy_lt_top =
        parameters.leftBoundaryCrosscut energy_lt_top ∨
      parameters.selectedBoundaryCrosscut energy_lt_top =
        parameters.rightBoundaryCrosscut energy_lt_top := by
  by_cases hshort : Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv parameters.left)
      (JordanCurveExt.Transport.sphereEquiv parameters.right) ≤
      Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv parameters.right)
        (JordanCurveExt.Transport.sphereEquiv parameters.left)
  · exact Or.inl (if_pos hshort)
  · exact Or.inr (if_neg hshort)

theorem range_selectedBoundaryCrosscut_boundary
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Set.range (parameters.selectedBoundaryCrosscut energy_lt_top).boundary =
      Set.range (domains.minorCurveBoundaryPath parameters.left parameters.right) := by
  by_cases hshort : Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv parameters.left)
      (JordanCurveExt.Transport.sphereEquiv parameters.right) ≤
      Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv parameters.right)
        (JordanCurveExt.Transport.sphereEquiv parameters.left)
  · calc
      Set.range (parameters.selectedBoundaryCrosscut energy_lt_top).boundary =
          Set.range parameters.leftToRightBoundaryPath.symm := by
        rw [selectedBoundaryCrosscut, if_pos hshort]
        rfl
      _ = Set.range parameters.leftToRightBoundaryPath := Path.symm_range _
      _ = Set.range (domains.curveBoundaryPath parameters.left parameters.right) := by
        simp only [leftToRightBoundaryPath, Path.cast_coe]
      _ = r '' Set.range (unitSpherePath parameters.left parameters.right) :=
        domains.range_curveBoundaryPath _ _
      _ = r '' Set.range (minorUnitSpherePath parameters.left parameters.right) := by
        rw [minorUnitSpherePath, if_pos hshort]
      _ = Set.range (domains.minorCurveBoundaryPath parameters.left parameters.right) :=
        (domains.range_minorCurveBoundaryPath _ _).symm
  · calc
      Set.range (parameters.selectedBoundaryCrosscut energy_lt_top).boundary =
          Set.range parameters.rightToLeftBoundaryPath := by
        rw [selectedBoundaryCrosscut, if_neg hshort]
        rfl
      _ = Set.range (domains.curveBoundaryPath parameters.right parameters.left) := by
        simp only [rightToLeftBoundaryPath, Path.cast_coe]
      _ = r '' Set.range (unitSpherePath parameters.right parameters.left) :=
        domains.range_curveBoundaryPath _ _
      _ = r '' Set.range (minorUnitSpherePath parameters.left parameters.right) := by
        rw [minorUnitSpherePath, if_neg hshort, Path.symm_range]
      _ = Set.range (domains.minorCurveBoundaryPath parameters.left parameters.right) :=
        (domains.range_minorCurveBoundaryPath _ _).symm

end

end JordanInsideRiemannData.NormalizedInverseArcBoundaryParameters

end Submission
