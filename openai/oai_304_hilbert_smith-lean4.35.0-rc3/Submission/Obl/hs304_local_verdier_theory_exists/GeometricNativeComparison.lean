import Submission.Obl.hs304_local_verdier_theory_exists.BoundedAmbient
import Submission.Obl.hs304_local_verdier_theory_exists.NativeContravariantComparison
import Submission.Obl.hs304_local_verdier_theory_exists.FlabbyHomotopyUnderlying

/-! The concrete descended compact-cutoff operation is naturally the specified
native total right-derived compact dual, verified on actual injective models. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_compact_source_bounded
open CompactSectionModels
noncomputable section

local instance geometricNativeT2 (X : TestSpace) : T2Space X.top := testSpace_t2 X
local instance geometricNativeLC (X : TestSpace) : LocallyCompactSpace X.top := testSpace_locallyCompact X
local instance geometricNativeSC (X : TestSpace) : SecondCountableTopology X.top := testSpace_secondCountable X
local instance geometricNativeChoice (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) := derivedChoice X.top
local instance geometricNativeRawAdditive (X : TestSpace) :
    (rawCompactDualFunctor (K := ℝ) (X := X.top)).Additive := rawCompactDualFunctor_additive
local instance geometricNativeFlabbyAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X
local instance geometricNativeBoundedClosed (X : TestSpace) :
    (boundedAbove X.top).IsClosedUnderIsomorphisms := by
  dsimp [boundedAbove]
  infer_instance

/-- Include actual injective sheaves in the concrete flabby coefficient category. -/
def actualInjectiveToFlabby (X : TestSpace) :
    InjectiveObject (RealSheaf X.top) ⥤ Geometric.FlasqueSheaf ℝ X.top :=
  (Geometric.flasqueSheaves ℝ X.top).lift (InjectiveObject.ι (RealSheaf X.top))
    (fun A => @actualFlabby_contains_injectives X A.obj A.property)

local instance geometricNativeInjectiveFlabbyAdditive (X : TestSpace) :
    (actualInjectiveToFlabby X).Additive where
  map_add := by intros; rfl

/-- The literal homotopy models used by the native right-derived functor. -/
def actualInjectiveFlabbyHomotopy (X : TestSpace) :
    ((boundedAbove X.top).inverseImage (injectiveDerivedPlus (C := RealSheaf X.top))).FullSubcategory ⥤
      HomotopyCategory (Geometric.FlasqueSheaf ℝ X.top) (.up ℤ) :=
  ((boundedAbove X.top).inverseImage (injectiveDerivedPlus (C := RealSheaf X.top))).ι ⋙
    HomotopyCategory.Plus.ι (InjectiveObject (RealSheaf X.top)) ⋙
    (actualInjectiveToFlabby X).mapHomotopyCategory (.up ℤ)

/-- Both coefficient inclusions give the SAME actual native injective model. -/
def actualInjectiveFlabbyHomotopyUnderlying (X : TestSpace) :
    actualInjectiveFlabbyHomotopy X ⋙ coefficientModelInclusion (Geometric.flasqueSheaves ℝ X.top) ≅
      ((boundedAbove X.top).inverseImage (injectiveDerivedPlus (C := RealSheaf X.top))).ι ⋙
        (InjectiveObject.ι (RealSheaf X.top)).mapHomotopyCategoryPlus ⋙
          HomotopyCategory.Plus.ι (RealSheaf X.top) := by
  let e : actualInjectiveToFlabby X ⋙ (Geometric.flasqueSheaves ℝ X.top).ι ≅
      InjectiveObject.ι (RealSheaf X.top) := Iso.refl _
  exact isoWhiskerLeft
    (((boundedAbove X.top).inverseImage (injectiveDerivedPlus (C := RealSheaf X.top))).ι ⋙
      HomotopyCategory.Plus.ι (InjectiveObject (RealSheaf X.top)))
    (Functor.mapHomotopyCategoryCompIso e (.up ℤ))

/-- The native bounded injective models lie in the bounded flabby model source. -/
def actualInjectiveFlabbyModels (X : TestSpace) :
    ((boundedAbove X.top).inverseImage (injectiveDerivedPlus (C := RealSheaf X.top))).FullSubcategory ⥤
      (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)).FullSubcategory :=
  (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)).lift
    (actualInjectiveFlabbyHomotopy X) (fun I => by
      let A : (boundedAbove X.top).FullSubcategory :=
        ⟨(injectiveDerivedPlus (C := RealSheaf X.top)).obj I.obj, I.property⟩
      have hA := ((boundedAmbientToFull X.top).obj A).property
      exact DerivedCategory.TStructure.t.bounded.prop_of_iso
        (DerivedCategory.Qh.mapIso ((actualInjectiveFlabbyHomotopyUnderlying X).app I).symm) hA)

/-- Their image in the actual bounded category is the native injective quotient. -/
def actualInjectiveFlabbyDerivedComparison (X : TestSpace) :
    actualInjectiveFlabbyModels X ⋙ boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top) ≅
      (injectiveModelEquivalence (boundedAbove X.top)).functor ⋙ boundedAmbientToFull X.top :=
  ((DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.fullyFaithfulι.whiskeringRight _).preimageIso
    (isoWhiskerRight (actualInjectiveFlabbyHomotopyUnderlying X) DerivedCategory.Qh)

/-- The actual weak dual retains its canonical localization comparison. -/
def actualBoundedDerivedModelComparison (X : TestSpace) :
    (boundedCoefficientHomotopyBiduality (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) (actualFlabbyHomotopy_bounded X)).functor ⋙
        boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top) ≅
      (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top)).op ⋙
        (actualBoundedDerivedBiduality X).functor := by
  have := boundedCoefficientDerivedFunctor_isLocalization (Geometric.flasqueSheaves ℝ X.top)
    (fun F hF => @actualFlabby_contains_injectives X F hF)
  exact localizationDualComparison
    (boundedCoefficientHomotopyBiduality (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) (actualFlabbyHomotopy_bounded X))
    (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top))
    ((MorphismProperty.isomorphisms
      (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory).inverseImage
        (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top)))
    (actualFlabbyHomotopy_denominators X)

/-- On actual injective models, the concrete model dual is the native termwise image. -/
def actualInjectiveDualModelComparison (X : TestSpace) :
    (actualInjectiveFlabbyModels X).op ⋙
      (boundedCoefficientHomotopyBiduality (Geometric.flasqueSheaves ℝ X.top)
        (actualFlabbyBiduality X) (actualFlabbyHomotopy_bounded X)).functor ⋙
      boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top) ⋙
      DerivedCategory.TStructure.t.bounded.ι ≅
    termwiseInjectiveContravariantImage (rawCompactDualFunctor (K := ℝ) (X := X.top))
      (boundedAbove X.top) :=
  isoWhiskerLeft (actualInjectiveFlabbyHomotopy X).op
    (isoWhiskerRight (actualFlabbyHomotopyUnderlyingIso X) DerivedCategory.Qh) ≪≫
  isoWhiskerRight (NatIso.op (actualInjectiveFlabbyHomotopyUnderlying X)).symm
    (contravariantHomotopyFunctor (rawCompactDualFunctor (K := ℝ) (X := X.top)) ⋙ DerivedCategory.Qh)

/-- The descended compact-cutoff weak dual has a NATURAL underlying comparison
to the specified native total right-derived compact dual on bounded objects. -/
def actualBoundedDerivedNativeComparison (X : TestSpace) :
    (boundedAmbientToFull X.top).op ⋙ (actualBoundedDerivedBiduality X).functor ⋙
        DerivedCategory.TStructure.t.bounded.ι ≅
      (boundedAbove X.top).ι.op ⋙ rawDerivedCompactDual :=
  nativeContravariantComparisonOfInjectives (rawCompactDualFunctor (K := ℝ) (X := X.top))
    (boundedAbove X.top)
    ((boundedAmbientToFull X.top).op ⋙ (actualBoundedDerivedBiduality X).functor ⋙
      DerivedCategory.TStructure.t.bounded.ι)
    (isoWhiskerRight (NatIso.op (actualInjectiveFlabbyDerivedComparison X))
        ((actualBoundedDerivedBiduality X).functor ⋙ DerivedCategory.TStructure.t.bounded.ι) ≪≫
      isoWhiskerLeft (actualInjectiveFlabbyModels X).op
        (isoWhiskerRight (actualBoundedDerivedModelComparison X).symm
          DerivedCategory.TStructure.t.bounded.ι) ≪≫
      actualInjectiveDualModelComparison X)

end
end Submission.Obl.hs304_local_verdier_theory_exists
