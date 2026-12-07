import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Submission.CaratheodoryBoundaryParameters

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

noncomputable section

noncomputable def unitSpherePath (left right : UnitSphere) : Path left right :=
  ((Circle.path (JordanCurveExt.Transport.sphereEquiv left)
      (JordanCurveExt.Transport.sphereEquiv right)).map
      JordanCurveExt.Transport.sphereEquiv.symm.continuous).cast (by simp) (by simp)

theorem unitSpherePath_apply (left right : UnitSphere) (parameter : unitInterval) :
    unitSpherePath left right parameter =
      JordanCurveExt.Transport.sphereEquiv.symm
        (Circle.path (JordanCurveExt.Transport.sphereEquiv left)
          (JordanCurveExt.Transport.sphereEquiv right) parameter) := by
  rfl

theorem unitSpherePath_injective_of_ne {left right : UnitSphere}
    (left_ne_right : left ≠ right) : Injective (unitSpherePath left right) := by
  intro first second path_eq
  apply Circle.path_injective_of_ne
    (JordanCurveExt.Transport.sphereEquiv.injective.ne left_ne_right)
  apply JordanCurveExt.Transport.sphereEquiv.symm.injective
  simpa only [unitSpherePath_apply] using path_eq

theorem range_unitSpherePath (left right : UnitSphere) :
    Set.range (unitSpherePath left right) =
      JordanCurveExt.Transport.sphereEquiv.symm ''
        Set.range (Circle.path (JordanCurveExt.Transport.sphereEquiv left)
          (JordanCurveExt.Transport.sphereEquiv right)) := by
  apply Set.Subset.antisymm
  · rintro point ⟨parameter, rfl⟩
    exact ⟨Circle.path (JordanCurveExt.Transport.sphereEquiv left)
      (JordanCurveExt.Transport.sphereEquiv right) parameter, ⟨parameter, rfl⟩,
      unitSpherePath_apply left right parameter⟩
  · rintro point ⟨circlePoint, ⟨parameter, rfl⟩, rfl⟩
    exact ⟨parameter, unitSpherePath_apply left right parameter⟩

theorem range_unitSpherePath_union_reverse {left right : UnitSphere}
    (left_ne_right : left ≠ right) :
    Set.range (unitSpherePath left right) ∪ Set.range (unitSpherePath right left) = Set.univ := by
  rw [range_unitSpherePath, range_unitSpherePath, ← Set.image_union,
    Circle.range_path_union_range_path
      (JordanCurveExt.Transport.sphereEquiv.injective.ne left_ne_right),
    Set.image_univ_of_surjective JordanCurveExt.Transport.sphereEquiv.symm.surjective]

theorem range_unitSpherePath_inter_reverse {left right : UnitSphere}
    (left_ne_right : left ≠ right) :
    Set.range (unitSpherePath left right) ∩ Set.range (unitSpherePath right left) =
      {left, right} := by
  rw [range_unitSpherePath, range_unitSpherePath,
    ← Set.image_inter JordanCurveExt.Transport.sphereEquiv.symm.injective,
    Circle.range_path_inter_range_path
      (JordanCurveExt.Transport.sphereEquiv.injective.ne left_ne_right)]
  ext point
  simp
  aesop

namespace JordanDomainData

noncomputable def curveBoundaryPath {r : UnitSphere → Plane} (domains : JordanDomainData r)
    (left right : UnitSphere) : Path (r left) (r right) :=
  (unitSpherePath left right).map domains.embedding.continuous

theorem curveBoundaryPath_apply {r : UnitSphere → Plane} (domains : JordanDomainData r)
    (left right : UnitSphere) (parameter : unitInterval) :
    domains.curveBoundaryPath left right parameter = r (unitSpherePath left right parameter) := by
  rfl

theorem curveBoundaryPath_injective_of_ne {r : UnitSphere → Plane}
    (domains : JordanDomainData r) {left right : UnitSphere} (left_ne_right : left ≠ right) :
    Injective (domains.curveBoundaryPath left right) := by
  intro first second path_eq
  apply unitSpherePath_injective_of_ne left_ne_right
  apply domains.embedding.injective
  simpa only [curveBoundaryPath_apply] using path_eq

theorem range_curveBoundaryPath {r : UnitSphere → Plane} (domains : JordanDomainData r)
    (left right : UnitSphere) :
    Set.range (domains.curveBoundaryPath left right) =
      r '' Set.range (unitSpherePath left right) := by
  apply Set.Subset.antisymm
  · rintro point ⟨parameter, rfl⟩
    exact ⟨unitSpherePath left right parameter, ⟨parameter, rfl⟩,
      curveBoundaryPath_apply domains left right parameter⟩
  · rintro point ⟨spherePoint, ⟨parameter, rfl⟩, rfl⟩
    exact ⟨parameter, curveBoundaryPath_apply domains left right parameter⟩

theorem range_curveBoundaryPath_union_reverse {r : UnitSphere → Plane}
    (domains : JordanDomainData r) {left right : UnitSphere} (left_ne_right : left ≠ right) :
    Set.range (domains.curveBoundaryPath left right) ∪
        Set.range (domains.curveBoundaryPath right left) =
      Set.range r := by
  rw [range_curveBoundaryPath, range_curveBoundaryPath, ← Set.image_union,
    range_unitSpherePath_union_reverse left_ne_right, Set.image_univ]

theorem range_curveBoundaryPath_inter_reverse {r : UnitSphere → Plane}
    (domains : JordanDomainData r) {left right : UnitSphere} (left_ne_right : left ≠ right) :
    Set.range (domains.curveBoundaryPath left right) ∩
        Set.range (domains.curveBoundaryPath right left) =
      {r left, r right} := by
  rw [range_curveBoundaryPath, range_curveBoundaryPath,
    ← Set.image_inter domains.embedding.injective,
    range_unitSpherePath_inter_reverse left_ne_right]
  ext point
  simp
  aesop

end JordanDomainData

namespace JordanInsideRiemannData.NormalizedInverseArcBoundaryParameters

noncomputable def leftToRightBoundaryPath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two) :
    Path
      (planeComplexHomeomorph.symm
        (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ))
      (planeComplexHomeomorph.symm
        (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ)) :=
  (domains.curveBoundaryPath parameters.left parameters.right).cast parameters.left_eval.symm
    parameters.right_eval.symm

noncomputable def rightToLeftBoundaryPath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two) :
    Path
      (planeComplexHomeomorph.symm
        (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ))
      (planeComplexHomeomorph.symm
        (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ)) :=
  (domains.curveBoundaryPath parameters.right parameters.left).cast parameters.right_eval.symm
    parameters.left_eval.symm

theorem leftToRightBoundaryPath_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two) : Injective parameters.leftToRightBoundaryPath := by
  simpa only [leftToRightBoundaryPath, Path.cast_coe] using
    domains.curveBoundaryPath_injective_of_ne parameters.left_ne_right

theorem rightToLeftBoundaryPath_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two) : Injective parameters.rightToLeftBoundaryPath := by
  simpa only [rightToLeftBoundaryPath, Path.cast_coe] using
    domains.curveBoundaryPath_injective_of_ne parameters.left_ne_right.symm

theorem boundaryPath_ranges_union
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two) :
    Set.range parameters.leftToRightBoundaryPath ∪
        Set.range parameters.rightToLeftBoundaryPath =
      Set.range r := by
  simpa only [leftToRightBoundaryPath, rightToLeftBoundaryPath, Path.cast_coe] using
    domains.range_curveBoundaryPath_union_reverse parameters.left_ne_right

theorem boundaryPath_ranges_inter
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two) :
    Set.range parameters.leftToRightBoundaryPath ∩
        Set.range parameters.rightToLeftBoundaryPath =
      {planeComplexHomeomorph.symm
          (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos
            radius_lt_two : ℂ),
        planeComplexHomeomorph.symm
          (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos
            radius_lt_two : ℂ)} := by
  simpa only [leftToRightBoundaryPath, rightToLeftBoundaryPath, Path.cast_coe,
    parameters.left_eval, parameters.right_eval] using
    domains.range_curveBoundaryPath_inter_reverse parameters.left_ne_right

end JordanInsideRiemannData.NormalizedInverseArcBoundaryParameters

end

end Submission
