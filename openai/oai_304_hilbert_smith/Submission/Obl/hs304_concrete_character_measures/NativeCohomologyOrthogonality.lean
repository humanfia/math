-- Source: internal o166 session x1210 (branch x0899), commit 2f3c282f.
import Submission.Obl.hs304_concrete_character_measures.EvaluatedOrthogonality
import Submission.Obl.hs304_concrete_character_measures.NativeAdjointEvaluation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance orthogonalityDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance orthogonalityLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j) (X : TestSpace)

local instance orthogonalityNativeAdditive :
    (parentDuality (T.localTheory.duality X)).functor.Additive :=
  (T.localTheory.duality X).additive
local instance orthogonalityNativeStar (A : (T.localTheory.duality X).Form) :
    StarRing (End A.obj) :=
  hermitianFormAdjointStarRing (parentDuality (T.localTheory.duality X))
    (parentForm (T.localTheory.duality X) A)

variable (A : (T.localTheory.duality X).Form) (e : End A.obj)
    (hcross : ∀ q : ℤ,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q).map
        ((localInclusion (T.localData X)).map
          (e ≫ A.pairing.hom ≫ (T.localTheory.duality X).map (𝟙 _ - e))) = 0)

include hcross

private theorem nativeCross_evaluation_zero :
    nativeCohomologyEndEvaluation T X A.obj ((1 - star e) * e) = 0 := by
  funext q
  have h := map_adjointCross_eq_zero
    (parentDuality (T.localTheory.duality X)) (parentForm (T.localTheory.duality X) A)
    (localInclusion (T.localData X) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q) e (hcross q)
  exact congrArg End.of h

/-- One cohomologically vanishing off-diagonal pairing supplies the
evaluated adjoint identity on the literal native form. -/
theorem nativeAdjointEvaluation_selfAdjoint_of_cohomology_cross :
    nativeAdjointEvaluation T X A
        ((parentForm (T.localTheory.duality X) A).adjoint e) =
      nativeAdjointEvaluation T X A e := by
  exact NilKernelStar.quotientMap_selfAdjoint_of_cross_zero
    (nativeCohomologyEndEvaluation T X A.obj) e
    (nativeCross_evaluation_zero T X A e hcross)

/-- The literal native adjoint defect is nilpotent under the same
one-sided cohomological orthogonality condition. -/
theorem nativeAdjoint_defect_nilpotent_of_cohomology_cross :
    IsNilpotent (e - (End.of ((parentForm (T.localTheory.duality X) A).adjoint e) : End A.obj)) := by
  exact NilKernelStar.adjoint_defect_nilpotent_of_cross_zero
    (nativeCohomologyEndEvaluation T X A.obj)
    (nativeCohomologyEndEvaluation_nil_kernel T X A.obj) e
    (nativeCross_evaluation_zero T X A e hcross)

end
end Submission.Obl.hs304_concrete_character_measures
