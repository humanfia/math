import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveFlatFunctor
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
noncomputable section
local instance flatUnderlyingChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance flatUnderlyingTriangulated {X : TestSpace} (B : LocalCategoryData X) : B.objects.IsTriangulated := B.triangulated
variable {X : TestSpace} (B : LocalCategoryData X)
  (D : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory B))
  [D.reflexive.IsTriangulated]
  (hTest : ∀ A : TestCategory X.top, D.reflexive ((coreToLocal B).obj A))
  [D.functor.Additive] [D.functor.CommShift ℤ]
  {Y : TestSpace} (B' : LocalCategoryData Y)
  (E : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory B'))
  [E.reflexive.IsTriangulated]
  (hTest' : ∀ A : TestCategory Y.top, E.reflexive ((coreToLocal B').obj A))
  [E.functor.Additive] [E.functor.CommShift ℤ]
  (F : BidualityFunctor D E)
/-- The original ambient comparison remains the underlying comparison on actual local objects. -/
def flatFunctorAmbientUnderlying
    (A : Ambient X.top ⥤ Ambient Y.top)
    (e : F.functor ⋙ localInclusion B' ≅ localInclusion B ⋙ A) :
    flatFunctor B D hTest B' E hTest' F ⋙
        localInclusion (reflexiveLocalCategory B' E hTest') ≅
      localInclusion (reflexiveLocalCategory B D hTest) ⋙ A :=
  Functor.isoWhiskerLeft (flatToBoundedFunctor B D hTest) e
end
end Submission.Obl.hs304_local_verdier_theory_exists
