import Submission.Obl.hs304_local_verdier_theory_exists.ActualCoefficientLinear
import Submission.Obl.hs304_local_verdier_theory_exists.MirrorComparison
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricDerivedBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.ProperModelBounds
import Submission.Obl.hs304_local_verdier_theory_exists.OpenModelBounds
import Submission.Obl.hs304_local_verdier_theory_exists.RestrictedComparison

/-! Proper/open operations on the actual bounded-cohomology flabby homotopy models. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite Topology
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
noncomputable section

local instance homotopyOperationT2 (X : TestSpace) : T2Space X.top := testSpace_t2 X
local instance homotopyOperationLC (X : TestSpace) : LocallyCompactSpace X.top := testSpace_locallyCompact X
local instance homotopyOperationDerived (X : TestSpace) :
    HasDerivedCategory (RealSheaf X.top) := derivedChoice X.top
local instance homotopyOperationFlabbyAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X
local instance homotopyOperationProperAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Geometric.flasquePushforward (K := ℝ) f).Additive := flasquePushforward_additive f
local instance homotopyOperationOpenAdditive {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (Geometric.flasqueOpenRestriction (K := ℝ) i hi).Additive :=
  flasqueOpenRestriction_additive i hi

/-- Literal termwise direct image on native flabby homotopy classes. -/
abbrev actualFlabbyProperHomotopyFunctor (X Y : TestSpace) (f : C(X.top, Y.top)) :=
  (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f)).mapHomotopyCategory (.up ℤ)

/-- Literal termwise open restriction on the same models. -/
abbrev actualFlabbyOpenHomotopyFunctor (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :=
  (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi).mapHomotopyCategory (.up ℤ)

/-- Proper direct image preserves the actual signed odd-normalized evaluation. -/
def actualNormalizedFlabbyProperHomotopy (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    BidualityFunctor (oddNormalizedHomotopyBiduality (actualFlabbyBiduality X) j)
      (oddNormalizedHomotopyBiduality (actualFlabbyBiduality Y) j) := by
  letI : (Geometric.rawFlasqueCompactBiduality (K := ℝ) (X := X.top)).functor.Additive :=
    actualFlabbyBiduality_additive X
  letI : (Geometric.rawFlasqueCompactBiduality (K := ℝ) (X := Y.top)).functor.Additive :=
    actualFlabbyBiduality_additive Y
  let F := rawCoefficientProperBidualityFunctor (K := ℝ) (TopCat.ofHom f) hf
  letI : F.functor.Additive := flasquePushforward_additive (TopCat.ofHom f)
  exact oddNormalizedHomotopyBidualityFunctor F j

/-- Open restriction preserves exactly the same normalized evaluation. -/
def actualNormalizedFlabbyOpenHomotopy (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    BidualityFunctor (oddNormalizedHomotopyBiduality (actualFlabbyBiduality X) j)
      (oddNormalizedHomotopyBiduality (actualFlabbyBiduality U) j) := by
  letI : (Geometric.rawFlasqueCompactBiduality (K := ℝ) (X := X.top)).functor.Additive :=
    actualFlabbyBiduality_additive X
  letI : (Geometric.rawFlasqueCompactBiduality (K := ℝ) (X := U.top)).functor.Additive :=
    actualFlabbyBiduality_additive U
  let F := rawCoefficientOpenBidualityFunctor (K := ℝ) (TopCat.ofHom i) hi
  letI : F.functor.Additive := flasqueOpenRestriction_additive (TopCat.ofHom i) hi
  exact oddNormalizedHomotopyBidualityFunctor F j

/-- Proper model boundedness applies to all bounded-cohomology flabby models,
with no lower or upper bound on their terms. -/
theorem actualFlabbyProperHomotopy_bounded (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (K : (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)).FullSubcategory) :
    boundedCoefficientModels (Geometric.flasqueSheaves ℝ Y.top)
      ((actualFlabbyProperHomotopyFunctor X Y f).obj K.obj) := by
  let P := Geometric.flasqueSheaves ℝ X.top
  let Q := Geometric.flasqueSheaves ℝ Y.top
  let I := K.obj.as
  have hI : DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj ((P.ι.mapHomologicalComplex (.up ℤ)).obj I)) :=
    DerivedCategory.TStructure.t.bounded.prop_of_iso
      ((coefficientModelQuotientDerivedComparison P).app I) K.property
  have hp := properPush_model_bounded X Y f hf
    ((P.ι.mapHomologicalComplex (.up ℤ)).obj I) (fun n => (I.X n).property) hI
  exact DerivedCategory.TStructure.t.bounded.prop_of_iso
    (((coefficientModelQuotientDerivedComparison Q).app
      (((Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f)).mapHomologicalComplex
        (.up ℤ)).obj I)).symm) hp

/-- Actual open restriction preserves all cohomological bounds on these models. -/
theorem actualFlabbyOpenHomotopy_bounded (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (K : (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)).FullSubcategory) :
    boundedCoefficientModels (Geometric.flasqueSheaves ℝ U.top)
      ((actualFlabbyOpenHomotopyFunctor X U i hi).obj K.obj) := by
  let P := Geometric.flasqueSheaves ℝ X.top
  let Q := Geometric.flasqueSheaves ℝ U.top
  let I := K.obj.as
  have hI : DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj ((P.ι.mapHomologicalComplex (.up ℤ)).obj I)) :=
    DerivedCategory.TStructure.t.bounded.prop_of_iso
      ((coefficientModelQuotientDerivedComparison P).app I) K.property
  have hp := openRestriction_model_bounded X U i hi
    ((P.ι.mapHomologicalComplex (.up ℤ)).obj I) hI
  exact DerivedCategory.TStructure.t.bounded.prop_of_iso
    (((coefficientModelQuotientDerivedComparison Q).app
      (((Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi).mapHomologicalComplex
        (.up ℤ)).obj I)).symm) hp

/-- The actual normalized proper functor on the bounded model class. -/
def actualNormalizedBoundedFlabbyProper (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    BidualityFunctor
      (normalizedCoefficientModelsBiduality (Geometric.flasqueSheaves ℝ X.top)
        (actualFlabbyBiduality X) j
        (normalizedCoefficient_bounds _ _ j (actualFlabbyHomotopy_bounded X)))
      (normalizedCoefficientModelsBiduality (Geometric.flasqueSheaves ℝ Y.top)
        (actualFlabbyBiduality Y) j
        (normalizedCoefficient_bounds _ _ j (actualFlabbyHomotopy_bounded Y))) :=
  (actualNormalizedFlabbyProperHomotopy j X Y f hf).restrict _ _ _ _
    (actualFlabbyProperHomotopy_bounded X Y f hf)

/-- The actual normalized open functor on that same bounded model class. -/
def actualNormalizedBoundedFlabbyOpen (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    BidualityFunctor
      (normalizedCoefficientModelsBiduality (Geometric.flasqueSheaves ℝ X.top)
        (actualFlabbyBiduality X) j
        (normalizedCoefficient_bounds _ _ j (actualFlabbyHomotopy_bounded X)))
      (normalizedCoefficientModelsBiduality (Geometric.flasqueSheaves ℝ U.top)
        (actualFlabbyBiduality U) j
        (normalizedCoefficient_bounds _ _ j (actualFlabbyHomotopy_bounded U))) :=
  (actualNormalizedFlabbyOpenHomotopy j X U i hi).restrict _ _ _ _
    (actualFlabbyOpenHomotopy_bounded X U i hi)

end
end Submission.Obl.hs304_local_verdier_theory_exists
