import Submission.Obl.hs304_local_verdier_theory_exists.ActualDerivedOperations
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricNativeComparison
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCarrier
import Submission.Lib.HS304CompactSourceFunctors.OpenRestriction

/-! Natural comparison of actual localized coefficient operations with the
native total right-derived functors, using their actual injective models. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_compact_source_bounded
noncomputable section
local instance nativeOperationDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeOperationClosed (X : TestSpace) :
    (boundedAbove X.top).IsClosedUnderIsomorphisms := by dsimp [boundedAbove]; infer_instance

/-- Canonical bounded-below wrapper, retaining the same native derived object. -/
abbrev boundedFullToAmbient (X : TopCat.{0}) :
    BoundedFullCarrier (RealSheaf X) ⥤ Ambient X :=
  boundedFullToPlus (RealSheaf X) ⋙ (DerivedCategory.Plus.TStructure.t (C := RealSheaf X)).minus.ι

/-- The ordinary realization square remains natural after taking homotopy classes. -/
def coefficientHomotopyOperationUnderlying
    {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    [HasDerivedCategory C] [HasDerivedCategory B]
    (P : ObjectProperty C) (Q : ObjectProperty B)
    (F : P.FullSubcategory ⥤ Q.FullSubcategory) (G : C ⥤ B) [F.Additive] [G.Additive]
    (e : F ⋙ Q.ι ≅ P.ι ⋙ G) :
    F.mapHomotopyCategory (.up ℤ) ⋙ coefficientModelInclusion Q ≅
      coefficientModelInclusion P ⋙ G.mapHomotopyCategory (.up ℤ) :=
  Functor.mapHomotopyCategoryCompIso e (.up ℤ) ≪≫
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (P.ι ⋙ G)) (.up ℤ)).symm

section Actual
variable (X Y : TestSpace)
    (F : Geometric.FlasqueSheaf ℝ X.top ⥤ Geometric.FlasqueSheaf ℝ Y.top) [F.Additive]
    (G : RealSheaf X.top ⥤ RealSheaf Y.top) [G.Additive]
    (e : F ⋙ (Geometric.flasqueSheaves ℝ Y.top).ι ≅ (Geometric.flasqueSheaves ℝ X.top).ι ⋙ G)
    (hBound : ∀ K : (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)).FullSubcategory,
      boundedCoefficientModels (Geometric.flasqueSheaves ℝ Y.top)
        ((F.mapHomotopyCategory (.up ℤ)).obj K.obj))

/-- On the SAME native injective models, localization of the ordinary
coefficient operation is its native ordinary termwise image. -/
def actualCoefficientInjectiveModelComparison :
    actualInjectiveFlabbyModels X ⋙
        boundedCoefficientOperation (Geometric.flasqueSheaves ℝ X.top)
          (Geometric.flasqueSheaves ℝ Y.top) F hBound ⋙
        boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ Y.top) ⋙
        boundedFullToAmbient Y.top ≅
      termwiseInjectiveImage G (boundedAbove X.top) :=
  ((Functor.FullyFaithful.ofFullyFaithful
    (DerivedCategory.Plus.ι (C := RealSheaf Y.top))).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (actualInjectiveFlabbyHomotopy X)
        (Functor.isoWhiskerRight
          (coefficientHomotopyOperationUnderlying (Geometric.flasqueSheaves ℝ X.top)
            (Geometric.flasqueSheaves ℝ Y.top) F G e) DerivedCategory.Qh) ≪≫
      Functor.isoWhiskerRight (actualInjectiveFlabbyHomotopyUnderlying X)
        (G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh))

variable (hF : ∀ ⦃I J : CochainComplex (Geometric.FlasqueSheaf ℝ X.top) ℤ⦄ (g : I ⟶ J),
  IsIso (DerivedCategory.Q.map
    (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).map g)) →
  IsIso (DerivedCategory.Q.map
    (((Geometric.flasqueSheaves ℝ Y.top).ι.mapHomologicalComplex (.up ℤ)).map
      ((F.mapHomologicalComplex (.up ℤ)).map g))))

/-- The actual ordinary localization, viewed in the required ambient D^+. -/
def actualCoefficientAmbientFunctor :
    (boundedAbove X.top).FullSubcategory ⥤ Ambient Y.top :=
  boundedAmbientToFull X.top ⋙
    derivedCoefficientOperation (Geometric.flasqueSheaves ℝ X.top)
      (Geometric.flasqueSheaves ℝ Y.top) F hBound hF
      (fun A hA => @actualFlabby_contains_injectives X A hA) ⋙
    boundedFullToAmbient Y.top

/-- NATURAL native comparison. Its input consists of ordinary realization,
boundedness and denominator preservation, all discharged for proper/open image. -/
def actualCoefficientNativeComparison :
    actualCoefficientAmbientFunctor X Y F hBound hF ≅
      (boundedAbove X.top).ι ⋙ G.rightDerivedFunctorPlus :=
  nativeDerivedComparisonOfInjectives G (boundedAbove X.top)
    (actualCoefficientAmbientFunctor X Y F hBound hF)
    (Functor.isoWhiskerRight (actualInjectiveFlabbyDerivedComparison X).symm
        (derivedCoefficientOperation (Geometric.flasqueSheaves ℝ X.top)
          (Geometric.flasqueSheaves ℝ Y.top) F hBound hF
          (fun A hA => @actualFlabby_contains_injectives X A hA) ⋙ boundedFullToAmbient Y.top) ≪≫
      Functor.isoWhiskerLeft (actualInjectiveFlabbyModels X)
        (Functor.isoWhiskerRight
          (derivedCoefficientOperationFac (Geometric.flasqueSheaves ℝ X.top)
            (Geometric.flasqueSheaves ℝ Y.top) F hBound hF
            (fun A hA => @actualFlabby_contains_injectives X A hA)) (boundedFullToAmbient Y.top)) ≪≫
      actualCoefficientInjectiveModelComparison X Y F G e hBound)

end Actual

local instance nativeOperationPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where map_add := by intros; rfl
local instance nativeOperationFlabbyPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Geometric.flasquePushforward (K := ℝ) f).Additive := flasquePushforward_additive f
local instance nativeOperationOpenAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi
local instance nativeOperationFlabbyOpenAdditive {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    (Geometric.flasqueOpenRestriction (K := ℝ) i hi).Additive := flasqueOpenRestriction_additive i hi

/-- Actual proper underlying comparison, retaining the specified native Rf. -/
def actualProperNativeComparison (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    boundedAmbientToFull X.top ⋙ actualFlabbyProperDerivedFunctor X Y f hf ⋙
        boundedFullToAmbient Y.top ≅
      (boundedAbove X.top).ι ⋙ derivedPush (TopCat.ofHom f) :=
  actualCoefficientNativeComparison X Y
    (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f))
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.ofHom f)) (Iso.refl _)
    (actualFlabbyProperHomotopy_bounded X Y f hf)
    (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)

/-- Actual open underlying comparison with the canonical cochain-pinned
ambient open restriction. -/
def actualOpenNativeComparison (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    boundedAmbientToFull X.top ⋙ actualFlabbyOpenDerivedFunctor X U i hi ⋙
        boundedFullToAmbient U.top ≅
      (boundedAbove X.top).ι ⋙ (ambientOpenRestriction X U i hi).functor :=
  actualCoefficientNativeComparison X U
    (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi)
    (openSheafRestriction i hi) (Iso.refl _)
    (actualFlabbyOpenHomotopy_bounded X U i hi)
    (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)

end
end Submission.Obl.hs304_local_verdier_theory_exists
