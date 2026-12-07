import Mathlib
namespace Submission.Lib.AbelFiberDegree.GenericFinite
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
universe u
noncomputable section
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
theorem map_generic : f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  simpa only [Set.image_univ, f.denseRange.closure_range] using (genericPoint_spec X).image f.continuous
/-- Map to the stalk at a point over the generic point of the target. -/
def toStalk (x : X) (hx : f x = genericPoint Y) : Y.functionField ⟶ X.presheaf.stalk x :=
  Y.presheaf.stalkSpecializes ((Inseparable.of_eq hx).specializes) ≫ f.stalkMap x
abbrev fieldMap : Y.functionField ⟶ X.functionField := toStalk f _ (map_generic f)
theorem spec_fieldMap :
    Spec.map (fieldMap f) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  delta fieldMap toStalk
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]
end
end Submission.Lib.AbelFiberDegree.GenericFinite
