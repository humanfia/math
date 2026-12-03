import Submission.Obl.hs304_local_verdier_theory_exists.ActualLocalDuality
import Submission.Obl.hs304_local_verdier_theory_exists.ActualComparisonShift
import Submission.Obl.hs304_local_verdier_theory_exists.ActualOperationAlgebra
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCarrierFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
noncomputable section
local instance plusOperationDerived (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) :=
  derivedChoice X.top
local instance plusOperationLinear (X : TestSpace) : Linear ℝ (RealSheaf X.top) := realSheafLinear X.top
local instance plusOperationFullAdditive (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.Additive :=
  actualNormalizedBoundedDerivedBiduality_additive j X
local instance plusOperationFullCommShift (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.CommShift ℤ :=
  actualNormalizedBoundedDerivedCommShift j X

local instance plusOperationProperAdditive (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedDerivedProper j X Y f hf).functor.Additive :=
  actualFlabbyProperDerivedFunctor_additive X Y f hf
local instance plusOperationProperCommShift (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedDerivedProper j X Y f hf).functor.CommShift ℤ :=
  actualFlabbyProperDerivedCommShift X Y f hf
local instance plusOperationProperTriangulated (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedDerivedProper j X Y f hf).functor.IsTriangulated :=
  actualFlabbyProperDerived_isTriangulated X Y f hf
local instance plusOperationProperComparison (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    NatTrans.CommShift (actualNormalizedDerivedProper j X Y f hf).comparison.hom ℤ :=
  actualNormalizedDerivedProper_comparison_commShift j X Y f hf

local instance plusOperationOpenAdditive (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedDerivedOpen j X U i hi).functor.Additive :=
  actualFlabbyOpenDerivedFunctor_additive X U i hi
local instance plusOperationOpenCommShift (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedDerivedOpen j X U i hi).functor.CommShift ℤ :=
  actualFlabbyOpenDerivedCommShift X U i hi
local instance plusOperationOpenTriangulated (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedDerivedOpen j X U i hi).functor.IsTriangulated :=
  actualFlabbyOpenDerived_isTriangulated X U i hi
local instance plusOperationOpenComparison (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    NatTrans.CommShift (actualNormalizedDerivedOpen j X U i hi).comparison.hom ℤ :=
  actualNormalizedDerivedOpen_comparison_commShift j X U i hi

/-- The actual normalized proper operation on the bounded local ambient carrier. -/
abbrev actualNormalizedPlusProper (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    BidualityFunctor (actualNormalizedPlusBiduality j X) (actualNormalizedPlusBiduality j Y) :=
  boundedPlusBidualityMap (RealSheaf X.top) (RealSheaf Y.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j Y)
    (actualNormalizedDerivedProper j X Y f hf)

/-- Native covariance on the same actual local operation. -/
abbrev actualNormalizedPlusProperCommShift (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedPlusProper j X Y f hf).functor.CommShift ℤ :=
  boundedPlusMapCommShift (RealSheaf X.top) (RealSheaf Y.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j Y)
    (actualNormalizedDerivedProper j X Y f hf)

/-- Additivity of the actual local operation. -/
theorem actualNormalizedPlusProper_additive (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedPlusProper j X Y f hf).functor.Additive :=
  boundedPlusMapAdditive (RealSheaf X.top) (RealSheaf Y.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j Y)
    (actualNormalizedDerivedProper j X Y f hf)

/-- The actual local operation preserves distinguished triangles. -/
theorem actualNormalizedPlusProper_isTriangulated (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    letI := actualNormalizedPlusProperCommShift j X Y f hf
    (actualNormalizedPlusProper j X Y f hf).functor.IsTriangulated :=
  boundedPlusMap_triangulated (RealSheaf X.top) (RealSheaf Y.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j Y)
    (actualNormalizedDerivedProper j X Y f hf)

/-- The specified actual local pairing retains the normalized shift equation. -/
theorem actualNormalizedPlusProper_comparison_commShift (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    letI := actualNormalizedPlusCommShift j X
    letI := actualNormalizedPlusCommShift j Y
    letI := actualNormalizedPlusProperCommShift j X Y f hf
    NatTrans.CommShift (actualNormalizedPlusProper j X Y f hf).comparison.hom ℤ :=
  boundedPlusMapComparison_commShift (RealSheaf X.top) (RealSheaf Y.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j Y)
    (actualNormalizedDerivedProper j X Y f hf)

/-- The exact same local operation preserves real scalar morphisms. -/
theorem actualNormalizedPlusProper_map_smul (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A B : BoundedPlusCarrier (RealSheaf X.top)) (r : ℝ) (a : A ⟶ B) :
    (actualNormalizedPlusProper j X Y f hf).functor.map (r • a) =
      r • (actualNormalizedPlusProper j X Y f hf).functor.map a := by
  letI : (actualNormalizedDerivedProper j X Y f hf).functor.Linear ℝ :=
    actualFlabbyProperDerivedFunctor_linear X Y f hf
  exact boundedPlusMap_map_smul (RealSheaf X.top) (RealSheaf Y.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j Y)
    (actualNormalizedDerivedProper j X Y f hf)
    (fun _ _ r a => (actualNormalizedDerivedProper j X Y f hf).functor.map_smul r a) A B r a

/-- The ordinary realization is the actual ambient sheaf proper functor. -/
def actualNormalizedPlusProperUnderlying (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedPlusProper j X Y f hf).functor ⋙
        (DerivedCategory.Plus.TStructure.t (C := RealSheaf Y.top)).minus.ι ≅
      (DerivedCategory.Plus.TStructure.t (C := RealSheaf X.top)).minus.ι ⋙ derivedPush (TopCat.ofHom f) :=
  actualProperNativeComparison X Y f hf

/-- The actual normalized open operation on the bounded local ambient carrier. -/
abbrev actualNormalizedPlusOpen (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    BidualityFunctor (actualNormalizedPlusBiduality j X) (actualNormalizedPlusBiduality j U) :=
  boundedPlusBidualityMap (RealSheaf X.top) (RealSheaf U.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j U)
    (actualNormalizedDerivedOpen j X U i hi)

/-- Native covariance on the same actual local operation. -/
abbrev actualNormalizedPlusOpenCommShift (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedPlusOpen j X U i hi).functor.CommShift ℤ :=
  boundedPlusMapCommShift (RealSheaf X.top) (RealSheaf U.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j U)
    (actualNormalizedDerivedOpen j X U i hi)

/-- Additivity of the actual local operation. -/
theorem actualNormalizedPlusOpen_additive (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedPlusOpen j X U i hi).functor.Additive :=
  boundedPlusMapAdditive (RealSheaf X.top) (RealSheaf U.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j U)
    (actualNormalizedDerivedOpen j X U i hi)

/-- The actual local operation preserves distinguished triangles. -/
theorem actualNormalizedPlusOpen_isTriangulated (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    letI := actualNormalizedPlusOpenCommShift j X U i hi
    (actualNormalizedPlusOpen j X U i hi).functor.IsTriangulated :=
  boundedPlusMap_triangulated (RealSheaf X.top) (RealSheaf U.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j U)
    (actualNormalizedDerivedOpen j X U i hi)

/-- The specified actual local pairing retains the normalized shift equation. -/
theorem actualNormalizedPlusOpen_comparison_commShift (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    letI := actualNormalizedPlusCommShift j X
    letI := actualNormalizedPlusCommShift j U
    letI := actualNormalizedPlusOpenCommShift j X U i hi
    NatTrans.CommShift (actualNormalizedPlusOpen j X U i hi).comparison.hom ℤ :=
  boundedPlusMapComparison_commShift (RealSheaf X.top) (RealSheaf U.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j U)
    (actualNormalizedDerivedOpen j X U i hi)

/-- The exact same local operation preserves real scalar morphisms. -/
theorem actualNormalizedPlusOpen_map_smul (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A B : BoundedPlusCarrier (RealSheaf X.top)) (r : ℝ) (a : A ⟶ B) :
    (actualNormalizedPlusOpen j X U i hi).functor.map (r • a) =
      r • (actualNormalizedPlusOpen j X U i hi).functor.map a := by
  letI : (actualNormalizedDerivedOpen j X U i hi).functor.Linear ℝ :=
    actualFlabbyOpenDerivedFunctor_linear X U i hi
  exact boundedPlusMap_map_smul (RealSheaf X.top) (RealSheaf U.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j U)
    (actualNormalizedDerivedOpen j X U i hi)
    (fun _ _ r a => (actualNormalizedDerivedOpen j X U i hi).functor.map_smul r a) A B r a

/-- The ordinary realization is the actual ambient sheaf open functor. -/
def actualNormalizedPlusOpenUnderlying (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedPlusOpen j X U i hi).functor ⋙
        (DerivedCategory.Plus.TStructure.t (C := RealSheaf U.top)).minus.ι ≅
      (DerivedCategory.Plus.TStructure.t (C := RealSheaf X.top)).minus.ι ⋙ (ambientOpenRestriction X U i hi).functor :=
  actualOpenNativeComparison X U i hi

end
end Submission.Obl.hs304_local_verdier_theory_exists
