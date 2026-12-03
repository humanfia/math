import Submission.Obl.hs304_local_verdier_theory_exists.GeometricNativeComparison
import Mathlib.CategoryTheory.ObjectProperty.Shift

/-! The SAME compact-cutoff evaluation's odd normalization has the prescribed
native total right-derived compact dual, followed by its literal ambient shift.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Lib.HS304CategoricalForms
open Submission.Obl.hs304_compact_source_bounded
open CompactSectionModels
noncomputable section

local instance normalizedNativeT2 (X : TestSpace) : T2Space X.top := testSpace_t2 X
local instance normalizedNativeLC (X : TestSpace) : LocallyCompactSpace X.top := testSpace_locallyCompact X
local instance normalizedNativeSC (X : TestSpace) : SecondCountableTopology X.top := testSpace_secondCountable X
local instance normalizedNativeChoice (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) := derivedChoice X.top
local instance normalizedNativeRawAdditive (X : TestSpace) :
    (rawCompactDualFunctor (K := ℝ) (X := X.top)).Additive := rawCompactDualFunctor_additive
local instance normalizedNativeFlabbyAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X
local instance normalizedNativeBoundedClosed (X : TestSpace) :
    (boundedAbove X.top).IsClosedUnderIsomorphisms := by
  dsimp [boundedAbove]
  infer_instance

/-- The actual shifted homotopy dual, included in the full native derived category. -/
def actualNormalizedFlabbyHomotopyUnderlyingIso (j : ℕ) (X : TestSpace) :
    (oddNormalizedHomotopyBiduality (actualFlabbyBiduality X) j).functor ⋙
      coefficientModelInclusion (Geometric.flasqueSheaves ℝ X.top) ⋙ DerivedCategory.Qh ≅
    (coefficientModelInclusion (Geometric.flasqueSheaves ℝ X.top)).op ⋙
      contravariantHomotopyFunctor (rawCompactDualFunctor (K := ℝ) (X := X.top)) ⋙
      DerivedCategory.Qh ⋙ shiftFunctor (DerivedCategory (RealSheaf X.top)) (-(2 * j + 3 : ℤ)) :=
  isoWhiskerLeft (bidualHomotopyFunctor (actualFlabbyBiduality X))
    ((coefficientModelInclusion (Geometric.flasqueSheaves ℝ X.top) ⋙
      DerivedCategory.Qh).commShiftIso (-(2 * j + 3 : ℤ))) ≪≫
  isoWhiskerRight (isoWhiskerRight (actualFlabbyHomotopyUnderlyingIso X) DerivedCategory.Qh)
    (shiftFunctor (DerivedCategory (RealSheaf X.top)) (-(2 * j + 3 : ℤ)))

/-- Restrict the actual signed mirror evaluation to the same bounded model source. -/
def actualNormalizedFlabbyModelsBiduality (j : ℕ) (X : TestSpace) :
    Biduality (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)).FullSubcategory :=
  normalizedCoefficientModelsBiduality (Geometric.flasqueSheaves ℝ X.top)
    (actualFlabbyBiduality X) j
    (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X))

/-- Odd normalization retains its own canonical actual localization comparison. -/
def actualNormalizedDerivedModelComparison (j : ℕ) (X : TestSpace) :
    (actualNormalizedFlabbyModelsBiduality j X).functor ⋙
      boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top) ≅
    (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top)).op ⋙
      (actualNormalizedBoundedDerivedBiduality j X).functor := by
  have := boundedCoefficientDerivedFunctor_isLocalization (Geometric.flasqueSheaves ℝ X.top)
    (fun F hF => @actualFlabby_contains_injectives X F hF)
  exact localizationDualComparison (actualNormalizedFlabbyModelsBiduality j X)
    (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top))
    ((MorphismProperty.isomorphisms
      (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory).inverseImage
        (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top)))
    (normalizedCoefficient_denominators (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X)
      (actualFlabbyHomotopy_denominators X))

/-- The normalized model operation agrees naturally with the native shifted
termwise contravariant image on the actual injective models. -/
def actualNormalizedInjectiveDualModelComparison (j : ℕ) (X : TestSpace) :
    (actualInjectiveFlabbyModels X).op ⋙
      (actualNormalizedFlabbyModelsBiduality j X).functor ⋙
      boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top) ⋙
      DerivedCategory.TStructure.t.bounded.ι ≅
    termwiseInjectiveContravariantImage (rawCompactDualFunctor (K := ℝ) (X := X.top))
      (boundedAbove X.top) ⋙ shiftFunctor (DerivedCategory (RealSheaf X.top)) (-(2 * j + 3 : ℤ)) :=
  isoWhiskerLeft (actualInjectiveFlabbyHomotopy X).op
    (actualNormalizedFlabbyHomotopyUnderlyingIso j X) ≪≫
  isoWhiskerRight (NatIso.op (actualInjectiveFlabbyHomotopyUnderlying X)).symm
    (contravariantHomotopyFunctor (rawCompactDualFunctor (K := ℝ) (X := X.top)) ⋙
      DerivedCategory.Qh ⋙ shiftFunctor (DerivedCategory (RealSheaf X.top)) (-(2 * j + 3 : ℤ)))

/-- The concrete normalized weak operation has exactly the required native
derived compact-dual operation and the prescribed ambient degree shift. -/
def actualNormalizedBoundedDerivedNativeComparison (j : ℕ) (X : TestSpace) :
    (boundedAmbientToFull X.top).op ⋙ (actualNormalizedBoundedDerivedBiduality j X).functor ⋙
      DerivedCategory.TStructure.t.bounded.ι ≅
    (boundedAbove X.top).ι.op ⋙ rawDerivedCompactDual ⋙
      shiftFunctor (DerivedCategory (RealSheaf X.top)) (-(2 * j + 3 : ℤ)) :=
  nativeContravariantComparisonOfShiftedInjectives (rawCompactDualFunctor (K := ℝ) (X := X.top))
    (boundedAbove X.top) (-(2 * j + 3 : ℤ))
    ((boundedAmbientToFull X.top).op ⋙ (actualNormalizedBoundedDerivedBiduality j X).functor ⋙
      DerivedCategory.TStructure.t.bounded.ι)
    (isoWhiskerRight (NatIso.op (actualInjectiveFlabbyDerivedComparison X))
        ((actualNormalizedBoundedDerivedBiduality j X).functor ⋙ DerivedCategory.TStructure.t.bounded.ι) ≪≫
      isoWhiskerLeft (actualInjectiveFlabbyModels X).op
        (isoWhiskerRight (actualNormalizedDerivedModelComparison j X).symm
          DerivedCategory.TStructure.t.bounded.ι) ≪≫
      actualNormalizedInjectiveDualModelComparison j X)

end
end Submission.Obl.hs304_local_verdier_theory_exists
