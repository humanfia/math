import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveNative

/-! Exact proper/open operations on the flattened actual local categories. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304CategoricalForms.Biduality
noncomputable section

local instance flatFunctorDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance flatFunctorAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance flatFunctorLocalTriangulated {X : TestSpace} (B : LocalCategoryData X) : B.objects.IsTriangulated := B.triangulated

variable {X : TestSpace} (B : LocalCategoryData X)
  (D : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory B))
  [D.reflexive.IsTriangulated]
  (hTest : ∀ A : TestCategory X.top, D.reflexive ((coreToLocal B).obj A))
  [D.functor.Additive] [D.functor.CommShift ℤ]

/-- A symmetric raw form supplies its form on the literal ambient local object. -/
def flatFormOfBidual (A : D.Form) : (flatDuality B D hTest).Form := by
  let A' := A.toReflexiveForm
  exact flatFormOfReflexive B D hTest
    { obj := A'.obj, pairing := A'.pairing, symmetric := A'.symmetric }

variable {Y : TestSpace} (B' : LocalCategoryData Y)
  (E : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory B'))
  [E.reflexive.IsTriangulated]
  (hTest' : ∀ A : TestCategory Y.top, E.reflexive ((coreToLocal B').obj A))
  [E.functor.Additive] [E.functor.CommShift ℤ]
  (F : BidualityFunctor D E)

def flatFunctor : LocalCategory (reflexiveLocalCategory B D hTest) ⥤
    LocalCategory (reflexiveLocalCategory B' E hTest') :=
  (reflexiveLocalCategory B' E hTest').objects.lift
    (flatToBoundedFunctor B D hTest ⋙ F.functor ⋙ localInclusion B')
    (fun A => ⟨F.functor.obj ((flatToBoundedFunctor B D hTest).obj A),
      F.preserves_reflexive _ (flatToBounded_reflexive B D hTest A), ⟨Iso.refl _⟩⟩)

def flatFunctorUnderlying :
    flatFunctor B D hTest B' E hTest' F ⋙ localInclusion (reflexiveLocalCategory B' E hTest') ≅
      flatToBoundedFunctor B D hTest ⋙ F.functor ⋙ localInclusion B' := Iso.refl _

def flatFunctorToReflexive :
    flatFunctor B D hTest B' E hTest' F ⋙ flatToReflexiveFunctor B' E hTest' ≅
      flatToReflexiveFunctor B D hTest ⋙ F.onReflexive := Iso.refl _

theorem flatFunctor_linear
    (hF : ∀ (A C : LocalCategory B) (r : ℝ) (f : A ⟶ C),
      F.functor.map (r • f) = r • F.functor.map f)
    (A C : LocalCategory (reflexiveLocalCategory B D hTest)) (r : ℝ) (f : A ⟶ C) :
    (flatFunctor B D hTest B' E hTest' F).map (r • f) =
      r • (flatFunctor B D hTest B' E hTest' F).map f := by
  apply ObjectProperty.hom_ext
  exact congrArg (localInclusion B').map
    (hF _ _ r ((flatToBoundedFunctor B D hTest).map f))

variable [F.functor.Additive] [F.functor.CommShift ℤ] [F.functor.IsTriangulated]
  [NatTrans.CommShift F.comparison.hom ℤ]

def flatExactFunctor :
    ExactDualityFunctor (flatDuality B D hTest) (flatDuality B' E hTest') := by
  let G := Submission.Obl.hs304_open_core_image_duality.composeExact
    (flatToReflexiveExact B D hTest) F.nativeExact
  let a : flatFunctor B D hTest B' E hTest' F ⋙
      (flatToReflexiveExact B' E hTest').functor ≅ G.functor :=
    flatFunctorToReflexive B D hTest B' E hTest' F
  exact Submission.Obl.hs304_open_core_image_duality.reflectExact
    (flatToReflexiveExact B' E hTest') (flatToReflexiveFullyFaithful B' E hTest')
    (flatFunctor B D hTest B' E hTest' F) G a


def flatExactFunctorComparison :
    DualityFunctor.CompatibleIso
      ((flatExactFunctor B D hTest B' E hTest' F).toDualityFunctor.comp
        (flatToReflexiveNative B' E hTest'))
      ((flatToReflexiveNative B D hTest).comp F.native) := by
  let G := Submission.Obl.hs304_open_core_image_duality.composeExact
    (flatToReflexiveExact B D hTest) F.nativeExact
  let a : flatFunctor B D hTest B' E hTest' F ⋙
      (flatToReflexiveExact B' E hTest').functor ≅ G.functor :=
    flatFunctorToReflexive B D hTest B' E hTest' F
  exact Submission.Obl.hs304_open_core_image_duality.reflectDualityFunctorComparison
    (flatToReflexiveNative B' E hTest') (flatToReflexiveFullyFaithful B' E hTest')
    (flatFunctor B D hTest B' E hTest' F) G.toDualityFunctor a

end
end Submission.Obl.hs304_local_verdier_theory_exists
