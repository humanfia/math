import Mathlib
/-! Relative tangent maps with residue-field coefficients.
Adapted from: here:o036
-/
namespace Submission.Lib.RelativeTangent
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
/-- Surjectivity on relative tangent vectors at a point, with coefficients in
the residue field of that point. -/
def SurjectiveOnRelativeTangent {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    Prop :=
  let R := S.presheaf.stalk (g (f x))
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI := (g.stalkMap (f x)).hom.toAlgebra
  letI := (f.stalkMap x).hom.toAlgebra
  letI := ((f.stalkMap x).hom.comp (g.stalkMap (f x)).hom).toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  Function.Surjective (fun d : Derivation R B (ResidueField B) ↦ d.compAlgebraMap A)
end Submission.Lib.RelativeTangent
