import Submission.Lib.AbelFiberDegree.GenericFinite
/-! Adapted from: here:o037 (x0164, commit 8f1831a).
Degrees at a generic point and at a vertical valuation of a scheme. -/
namespace Submission.Lib.AbelDegreeSpecialization
open AlgebraicGeometry CategoryTheory IsLocalRing
noncomputable section
universe u
variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
theorem map_generic (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := Lib.AbelFiberDegree.GenericFinite.map_generic f
/-- Pullback of rational functions along a dominant morphism of integral schemes. -/
abbrev genericPullback (f : X ⟶ Y) [IsDominant f] : Y.functionField ⟶ X.functionField :=
  Lib.AbelFiberDegree.GenericFinite.fieldMap f
theorem genericPullback_stalk (f : X ⟶ Y) [IsDominant f] (x : X) :
    (genericPullback f).hom.comp (algebraMap (Y.presheaf.stalk (f x)) Y.functionField) =
      (algebraMap (X.presheaf.stalk x) X.functionField).comp (f.stalkMap x).hom := by
  change (Y.presheaf.stalkSpecializes _ ≫ Y.presheaf.stalkSpecializes _ ≫
    f.stalkMap (genericPoint X)).hom = (f.stalkMap x ≫ X.presheaf.stalkSpecializes _).hom
  rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
  exact congrArg CommRingCat.Hom.hom (f.stalkSpecializes_stalkMap _ _ _)
theorem genericPullback_fromSpecStalk (f : X ⟶ Y) [IsDominant f] :
    Spec.map (genericPullback f) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := Lib.AbelFiberDegree.GenericFinite.spec_fieldMap f
theorem genericPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    genericPullback (f ≫ g) = genericPullback g ≫ genericPullback f := by
  apply Spec.map_injective
  apply (cancel_mono (Z.fromSpecStalk (genericPoint Z))).mp
  rw [genericPullback_fromSpecStalk, Spec.map_comp, Category.assoc,
    genericPullback_fromSpecStalk, ← Category.assoc (Spec.map (genericPullback f)), genericPullback_fromSpecStalk,
    Category.assoc]
def genericDegree (f : X ⟶ Y) [IsDominant f] : ℕ :=
  letI := (genericPullback f).hom.toAlgebra
  Module.finrank Y.functionField X.functionField
end
end Submission.Lib.AbelDegreeSpecialization
