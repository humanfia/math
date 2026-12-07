import Submission.Obl.hs304_local_verdier_theory_exists.ActualOperationShift
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricNormalizedExact
import Submission.Obl.hs304_local_verdier_theory_exists.NormalizedComparisonShift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
noncomputable section
local instance actualComparisonDerived (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) :=
  derivedChoice X.top
local instance actualComparisonT2 (X : TestSpace) : T2Space X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
local instance actualComparisonLC (X : TestSpace) : LocallyCompactSpace X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_locallyCompact X
local instance actualComparisonZero (X : TestSpace) :
    HasZeroObject (Geometric.FlasqueSheaf ℝ X.top) := actualFlabby_hasZeroObject X.top
local instance actualComparisonBinary (X : TestSpace) :
    HasBinaryBiproducts (Geometric.FlasqueSheaf ℝ X.top) := actualFlabby_hasBinaryBiproducts X.top
local instance actualComparisonAdditive (X : TestSpace) :
      (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X
local instance actualComparisonPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Geometric.flasquePushforward (K := ℝ) f).Additive := flasquePushforward_additive f
local instance actualComparisonOpenAdditive {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    (Geometric.flasqueOpenRestriction (K := ℝ) i hi).Additive := flasqueOpenRestriction_additive i hi

local instance actualComparisonModelsStable (X : TestSpace) :
    (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)).IsStableUnderShift ℤ :=
  boundedCoefficientModels_shiftStable (Geometric.flasqueSheaves ℝ X.top)
/-- The actual normalized bounded-model proper packet uses ordinary native covariance. -/
abbrev actualNormalizedBoundedFlabbyProperCommShift (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedBoundedFlabbyProper j X Y f hf).functor.CommShift ℤ :=
  boundedCoefficientOperationCommShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ Y.top)
    (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f)) (actualFlabbyProperHomotopy_bounded X Y f hf)

/-- The original proper pairing on bounded models commutes with normalized shifts. -/
theorem actualNormalizedBoundedFlabbyProper_comparison_commShift (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    letI := normalizedCoefficientModelsCommShift (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X))
    letI := normalizedCoefficientModelsCommShift (Geometric.flasqueSheaves ℝ Y.top)
      (actualFlabbyBiduality Y) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ Y.top)
      (actualFlabbyBiduality Y) j (actualFlabbyHomotopy_bounded Y))
    letI := actualNormalizedBoundedFlabbyProperCommShift j X Y f hf
    NatTrans.CommShift (actualNormalizedBoundedFlabbyProper j X Y f hf).comparison.hom ℤ := by
  letI : (rawCoefficientProperBidualityFunctor (K := ℝ) (TopCat.ofHom f) hf).functor.Additive := flasquePushforward_additive (TopCat.ofHom f)
  exact normalizedCoefficientModelsFunctor_comparison_commShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ Y.top)
      (actualFlabbyBiduality X) (actualFlabbyBiduality Y)
    (rawCoefficientProperBidualityFunctor (K := ℝ) (TopCat.ofHom f) hf) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X)) (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ Y.top)
      (actualFlabbyBiduality Y) j (actualFlabbyHomotopy_bounded Y))
    (actualFlabbyProperHomotopy_bounded X Y f hf)

/-- The actual normalized bounded-model open packet uses ordinary native covariance. -/
abbrev actualNormalizedBoundedFlabbyOpenCommShift (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedBoundedFlabbyOpen j X U i hi).functor.CommShift ℤ :=
  boundedCoefficientOperationCommShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ U.top)
    (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi) (actualFlabbyOpenHomotopy_bounded X U i hi)

/-- The original open pairing on bounded models commutes with normalized shifts. -/
theorem actualNormalizedBoundedFlabbyOpen_comparison_commShift (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    letI := normalizedCoefficientModelsCommShift (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X))
    letI := normalizedCoefficientModelsCommShift (Geometric.flasqueSheaves ℝ U.top)
      (actualFlabbyBiduality U) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ U.top)
      (actualFlabbyBiduality U) j (actualFlabbyHomotopy_bounded U))
    letI := actualNormalizedBoundedFlabbyOpenCommShift j X U i hi
    NatTrans.CommShift (actualNormalizedBoundedFlabbyOpen j X U i hi).comparison.hom ℤ := by
  letI : (rawCoefficientOpenBidualityFunctor (K := ℝ) (TopCat.ofHom i) hi).functor.Additive := flasqueOpenRestriction_additive (TopCat.ofHom i) hi
  exact normalizedCoefficientModelsFunctor_comparison_commShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ U.top)
      (actualFlabbyBiduality X) (actualFlabbyBiduality U)
    (rawCoefficientOpenBidualityFunctor (K := ℝ) (TopCat.ofHom i) hi) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X)) (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ U.top)
      (actualFlabbyBiduality U) j (actualFlabbyHomotopy_bounded U))
    (actualFlabbyOpenHomotopy_bounded X U i hi)

/-- Native covariance of the actual model quotient. -/
abbrev actualNormalizedModelsToDerivedCommShift (j : ℕ) (X : TestSpace) :
    (actualNormalizedModelsToDerived j X).functor.CommShift ℤ :=
  boundedCoefficientDerivedFunctor_commShift (Geometric.flasqueSheaves ℝ X.top)

/-- The specified actual model quotient preserves the normalized comparison shifts. -/
theorem actualNormalizedModelsToDerived_comparison_commShift (j : ℕ) (X : TestSpace) :
    letI := normalizedCoefficientModelsCommShift (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X))
    letI := actualNormalizedBoundedDerivedCommShift j X
    letI := actualNormalizedModelsToDerivedCommShift j X
    NatTrans.CommShift (actualNormalizedModelsToDerived j X).comparison.hom ℤ := by
  letI := normalizedCoefficientModelsCommShift (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X))
  letI := boundedCoefficientDerivedFunctor_commShift (Geometric.flasqueSheaves ℝ X.top)
  letI := boundedCoefficientDerivedFunctor_isLocalization (Geometric.flasqueSheaves ℝ X.top)
    (fun F hF => @actualFlabby_contains_injectives X F hF)
  exact localizationDualComparison_commShift (normalizedCoefficientModelsBiduality (Geometric.flasqueSheaves ℝ X.top)
        (actualFlabbyBiduality X) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X)))
    (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top))
    ((MorphismProperty.isomorphisms
      (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory).inverseImage
        (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top)))
    (normalizedCoefficient_denominators (Geometric.flasqueSheaves ℝ X.top) (actualFlabbyBiduality X) j
      (actualFlabbyHomotopy_bounded X) (actualFlabbyHomotopy_denominators X))

set_option maxHeartbeats 1000000 in
/-- The actual localized proper comparison satisfies the exact normalized shift equation. -/
theorem actualNormalizedDerivedProper_comparison_commShift (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    letI := actualNormalizedBoundedDerivedCommShift j X
    letI := actualNormalizedBoundedDerivedCommShift j Y
    letI : (actualNormalizedDerivedProper j X Y f hf).functor.CommShift ℤ :=
      actualFlabbyProperDerivedCommShift X Y f hf
    NatTrans.CommShift (actualNormalizedDerivedProper j X Y f hf).comparison.hom ℤ := by
  letI := actualNormalizedBoundedDerivedCommShift j X
  letI := actualNormalizedBoundedDerivedCommShift j Y
  letI := normalizedCoefficientModelsCommShift (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X))
  letI := normalizedCoefficientModelsCommShift (Geometric.flasqueSheaves ℝ Y.top)
      (actualFlabbyBiduality Y) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ Y.top)
      (actualFlabbyBiduality Y) j (actualFlabbyHomotopy_bounded Y))
  letI := actualNormalizedModelsToDerivedCommShift j X
  letI := actualNormalizedModelsToDerivedCommShift j Y
  letI := actualNormalizedModelsToDerived_comparison_commShift j X
  letI := actualNormalizedModelsToDerived_comparison_commShift j Y
  letI := actualNormalizedBoundedFlabbyProperCommShift j X Y f hf
  letI := actualNormalizedBoundedFlabbyProper_comparison_commShift j X Y f hf
  letI := bidualityFunctorCompCommShift
    (actualNormalizedBoundedFlabbyProper j X Y f hf) (actualNormalizedModelsToDerived j Y)
  letI := bidualityFunctor_comp_comparison_commShift
    (actualNormalizedBoundedFlabbyProper j X Y f hf) (actualNormalizedModelsToDerived j Y)
  letI := actualFlabbyProperDerivedCommShift X Y f hf
  letI := boundedCoefficientDerivedFunctor_commShift (Geometric.flasqueSheaves ℝ X.top)
  letI := boundedCoefficientDerivedFunctor_commShift (Geometric.flasqueSheaves ℝ Y.top)
  letI := boundedCoefficientOperationCommShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ Y.top)
    (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f)) (actualFlabbyProperHomotopy_bounded X Y f hf)
  letI := derivedCoefficientOperationCommShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ Y.top)
    (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f)) (actualFlabbyProperHomotopy_bounded X Y f hf)
    (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)
    (fun F hF => @actualFlabby_contains_injectives X F hF)
  letI : NatTrans.CommShift (derivedCoefficientOperationFac (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ Y.top)
      (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f)) (actualFlabbyProperHomotopy_bounded X Y f hf)
      (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)
      (fun F hF => @actualFlabby_contains_injectives X F hF)).hom ℤ :=
    derivedCoefficientOperationFac_commShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ Y.top)
      (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f)) (actualFlabbyProperHomotopy_bounded X Y f hf)
      (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)
      (fun F hF => @actualFlabby_contains_injectives X F hF)
  let W := (MorphismProperty.isomorphisms
    (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory).inverseImage
      (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top))
  letI : (actualNormalizedModelsToDerived j X).functor.IsLocalization W :=
    boundedCoefficientDerivedFunctor_isLocalization (Geometric.flasqueSheaves ℝ X.top)
      (fun F hF => @actualFlabby_contains_injectives X F hF)
  exact localizedBidualityFunctor_comparison_commShift (actualNormalizedModelsToDerived j X)
    ((actualNormalizedBoundedFlabbyProper j X Y f hf).comp (actualNormalizedModelsToDerived j Y))
    (actualFlabbyProperDerivedFunctor X Y f hf) (derivedCoefficientOperationFac (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ Y.top)
      (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f)) (actualFlabbyProperHomotopy_bounded X Y f hf)
      (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)
      (fun F hF => @actualFlabby_contains_injectives X F hF)).symm W

set_option maxHeartbeats 1000000 in
/-- The actual localized open comparison satisfies the exact normalized shift equation. -/
theorem actualNormalizedDerivedOpen_comparison_commShift (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    letI := actualNormalizedBoundedDerivedCommShift j X
    letI := actualNormalizedBoundedDerivedCommShift j U
    letI : (actualNormalizedDerivedOpen j X U i hi).functor.CommShift ℤ :=
      actualFlabbyOpenDerivedCommShift X U i hi
    NatTrans.CommShift (actualNormalizedDerivedOpen j X U i hi).comparison.hom ℤ := by
  letI := actualNormalizedBoundedDerivedCommShift j X
  letI := actualNormalizedBoundedDerivedCommShift j U
  letI := normalizedCoefficientModelsCommShift (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X))
  letI := normalizedCoefficientModelsCommShift (Geometric.flasqueSheaves ℝ U.top)
      (actualFlabbyBiduality U) j (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ U.top)
      (actualFlabbyBiduality U) j (actualFlabbyHomotopy_bounded U))
  letI := actualNormalizedModelsToDerivedCommShift j X
  letI := actualNormalizedModelsToDerivedCommShift j U
  letI := actualNormalizedModelsToDerived_comparison_commShift j X
  letI := actualNormalizedModelsToDerived_comparison_commShift j U
  letI := actualNormalizedBoundedFlabbyOpenCommShift j X U i hi
  letI := actualNormalizedBoundedFlabbyOpen_comparison_commShift j X U i hi
  letI := bidualityFunctorCompCommShift
    (actualNormalizedBoundedFlabbyOpen j X U i hi) (actualNormalizedModelsToDerived j U)
  letI := bidualityFunctor_comp_comparison_commShift
    (actualNormalizedBoundedFlabbyOpen j X U i hi) (actualNormalizedModelsToDerived j U)
  letI := actualFlabbyOpenDerivedCommShift X U i hi
  letI := boundedCoefficientDerivedFunctor_commShift (Geometric.flasqueSheaves ℝ X.top)
  letI := boundedCoefficientDerivedFunctor_commShift (Geometric.flasqueSheaves ℝ U.top)
  letI := boundedCoefficientOperationCommShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ U.top)
    (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi) (actualFlabbyOpenHomotopy_bounded X U i hi)
  letI := derivedCoefficientOperationCommShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ U.top)
    (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi) (actualFlabbyOpenHomotopy_bounded X U i hi)
    (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)
    (fun F hF => @actualFlabby_contains_injectives X F hF)
  letI : NatTrans.CommShift (derivedCoefficientOperationFac (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ U.top)
      (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi) (actualFlabbyOpenHomotopy_bounded X U i hi)
      (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)
      (fun F hF => @actualFlabby_contains_injectives X F hF)).hom ℤ :=
    derivedCoefficientOperationFac_commShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ U.top)
      (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi) (actualFlabbyOpenHomotopy_bounded X U i hi)
      (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)
      (fun F hF => @actualFlabby_contains_injectives X F hF)
  let W := (MorphismProperty.isomorphisms
    (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory).inverseImage
      (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top))
  letI : (actualNormalizedModelsToDerived j X).functor.IsLocalization W :=
    boundedCoefficientDerivedFunctor_isLocalization (Geometric.flasqueSheaves ℝ X.top)
      (fun F hF => @actualFlabby_contains_injectives X F hF)
  exact localizedBidualityFunctor_comparison_commShift (actualNormalizedModelsToDerived j X)
    ((actualNormalizedBoundedFlabbyOpen j X U i hi).comp (actualNormalizedModelsToDerived j U))
    (actualFlabbyOpenDerivedFunctor X U i hi) (derivedCoefficientOperationFac (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ U.top)
      (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi) (actualFlabbyOpenHomotopy_bounded X U i hi)
      (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)
      (fun F hF => @actualFlabby_contains_injectives X F hF)).symm W

end
end Submission.Obl.hs304_local_verdier_theory_exists
