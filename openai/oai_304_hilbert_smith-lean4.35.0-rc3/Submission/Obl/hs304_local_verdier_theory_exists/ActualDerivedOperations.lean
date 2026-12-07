import Submission.Obl.hs304_local_verdier_theory_exists.ActualHomotopyOperations
import Submission.Obl.hs304_local_verdier_theory_exists.ActualModelQuasiIso
import Submission.Obl.hs304_local_verdier_theory_exists.LocalizedComparison

/-! The actual normalized proper/open operations on native bounded derived
sheaves, preserving the same descended compact-cutoff evaluation. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory
open Submission.Lib.HS304SheafWitt
noncomputable section
local instance derivedOperationT2 (X : TestSpace) : T2Space X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
local instance derivedOperationLC (X : TestSpace) : LocallyCompactSpace X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_locallyCompact X
local instance derivedOperationDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance derivedOperationAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X
local instance derivedOperationPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Geometric.flasquePushforward (K := ℝ) f).Additive := flasquePushforward_additive f
local instance derivedOperationOpenAdditive {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    (Geometric.flasqueOpenRestriction (K := ℝ) i hi).Additive := flasqueOpenRestriction_additive i hi

/-- Localization of the actual ordinary proper operation on flabby models. -/
def actualFlabbyProperDerivedFunctor (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory ⥤
      (DerivedCategory.TStructure.t (C := RealSheaf Y.top)).bounded.FullSubcategory :=
  derivedCoefficientOperation (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ Y.top)
    (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f))
    (actualFlabbyProperHomotopy_bounded X Y f hf) (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)
    (fun F hF => @actualFlabby_contains_injectives X F hF)

/-- Localization of actual ordinary open restriction on the same model source. -/
def actualFlabbyOpenDerivedFunctor (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory ⥤
      (DerivedCategory.TStructure.t (C := RealSheaf U.top)).bounded.FullSubcategory :=
  derivedCoefficientOperation (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ U.top)
    (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi)
    (actualFlabbyOpenHomotopy_bounded X U i hi) (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)
    (fun F hF => @actualFlabby_contains_injectives X F hF)

/-- The canonical model quotient intertwines the EXACT actual normalized weak
dualities and their original evaluations. -/
def actualNormalizedModelsToDerived (j : ℕ) (X : TestSpace) :
    BidualityFunctor
      (normalizedCoefficientModelsBiduality (Geometric.flasqueSheaves ℝ X.top)
        (actualFlabbyBiduality X) j
        (normalizedCoefficient_bounds _ _ j (actualFlabbyHomotopy_bounded X)))
      (actualNormalizedBoundedDerivedBiduality j X) := by
  let P := Geometric.flasqueSheaves ℝ X.top
  let L := boundedCoefficientDerivedFunctor P
  let W := (MorphismProperty.isomorphisms
    (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory).inverseImage L
  letI : L.IsLocalization W := boundedCoefficientDerivedFunctor_isLocalization P
    (fun F hF => @actualFlabby_contains_injectives X F hF)
  exact localizationBidualityFunctor
    (normalizedCoefficientModelsBiduality P (actualFlabbyBiduality X) j
      (normalizedCoefficient_bounds _ _ j (actualFlabbyHomotopy_bounded X))) L W
    (normalizedCoefficient_denominators P (actualFlabbyBiduality X) j
      (actualFlabbyHomotopy_bounded X) (actualFlabbyHomotopy_denominators X))

/-- The actual bounded proper operation preserves the actual normalized
duality comparison and its specified compact-cutoff evaluation. -/
def actualNormalizedDerivedProper (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    BidualityFunctor (actualNormalizedBoundedDerivedBiduality j X)
      (actualNormalizedBoundedDerivedBiduality j Y) := by
  let P := Geometric.flasqueSheaves ℝ X.top
  let Q := Geometric.flasqueSheaves ℝ Y.top
  let W := (MorphismProperty.isomorphisms
    (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory).inverseImage
      (boundedCoefficientDerivedFunctor P)
  let q := actualNormalizedModelsToDerived j X
  letI : q.functor.IsLocalization W := boundedCoefficientDerivedFunctor_isLocalization P
    (fun F hF => @actualFlabby_contains_injectives X F hF)
  refine localizedBidualityFunctor q W
    ((actualNormalizedBoundedFlabbyProper j X Y f hf).comp (actualNormalizedModelsToDerived j Y))
    (actualFlabbyProperDerivedFunctor X Y f hf) ?_
  exact (derivedCoefficientOperationFac P Q
    (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f))
    (actualFlabbyProperHomotopy_bounded X Y f hf) (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)
    (fun F hF => @actualFlabby_contains_injectives X F hF)).symm

/-- The corresponding actual bounded open restriction preserves the SAME
normalized weak-duality evaluation. -/
def actualNormalizedDerivedOpen (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    BidualityFunctor (actualNormalizedBoundedDerivedBiduality j X)
      (actualNormalizedBoundedDerivedBiduality j U) := by
  let P := Geometric.flasqueSheaves ℝ X.top
  let Q := Geometric.flasqueSheaves ℝ U.top
  let W := (MorphismProperty.isomorphisms
    (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory).inverseImage
      (boundedCoefficientDerivedFunctor P)
  let q := actualNormalizedModelsToDerived j X
  letI : q.functor.IsLocalization W := boundedCoefficientDerivedFunctor_isLocalization P
    (fun F hF => @actualFlabby_contains_injectives X F hF)
  refine localizedBidualityFunctor q W
    ((actualNormalizedBoundedFlabbyOpen j X U i hi).comp (actualNormalizedModelsToDerived j U))
    (actualFlabbyOpenDerivedFunctor X U i hi) ?_
  exact (derivedCoefficientOperationFac P Q
    (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi)
    (actualFlabbyOpenHomotopy_bounded X U i hi) (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)
    (fun F hF => @actualFlabby_contains_injectives X F hF)).symm

end
end Submission.Obl.hs304_local_verdier_theory_exists
