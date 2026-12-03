import Submission.Obl.hs304_local_verdier_theory_exists.GeometricDerivedBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.FlabbyAdditiveCategory
import Submission.Obl.hs304_local_verdier_theory_exists.NormalizedCoefficientExact
import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveTriangulated

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CategoricalForms
noncomputable section

local instance geometricExactDerived (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) :=
  derivedChoice X.top
local instance geometricExactFlabbyAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X
local instance geometricExactFlabbyZero (X : TestSpace) :
    HasZeroObject (Geometric.FlasqueSheaf ℝ X.top) := actualFlabby_hasZeroObject X.top
local instance geometricExactFlabbyBinary (X : TestSpace) :
    HasBinaryBiproducts (Geometric.FlasqueSheaf ℝ X.top) := actualFlabby_hasBinaryBiproducts X.top

/-- Exact normalized shift data on the existing actual geometric bounded-derived dual. -/
abbrev actualNormalizedBoundedDerivedCommShift (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.CommShift ℤ :=
  normalizedBoundedCoefficientCommShift (Geometric.flasqueSheaves ℝ X.top)
    (actualFlabbyBiduality X) j
    (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X))
    (fun F hF => @actualFlabby_contains_injectives X F hF)
    (normalizedCoefficient_denominators (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X)
      (actualFlabbyHomotopy_denominators X))

/-- Actual arbitrary-term flabby models make the geometric normalized dual exact. -/
theorem actualNormalizedBoundedDerived_isTriangulated (j : ℕ) (X : TestSpace) :
    letI := actualNormalizedBoundedDerivedCommShift j X
    (actualNormalizedBoundedDerivedBiduality j X).functor.IsTriangulated :=
  normalizedBoundedCoefficient_isTriangulated (Geometric.flasqueSheaves ℝ X.top)
    (actualFlabbyBiduality X) j
    (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X))
    (fun F hF => @actualFlabby_contains_injectives X F hF)
    (normalizedCoefficient_denominators (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X)
      (actualFlabbyHomotopy_denominators X))

/-- The same actual compact-cutoff evaluation obeys the exact normalized shifts. -/
theorem actualNormalizedBoundedDerived_evaluation_commShift (j : ℕ) (X : TestSpace) :
    letI := actualNormalizedBoundedDerivedCommShift j X
    letI := rightOpShiftData (actualNormalizedBoundedDerivedBiduality j X).functor
    NatTrans.CommShift (actualNormalizedBoundedDerivedBiduality j X).evaluation ℤ :=
  normalizedBoundedCoefficient_evaluation_commShift (Geometric.flasqueSheaves ℝ X.top)
    (actualFlabbyBiduality X) j
    (normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X))
    (fun F hF => @actualFlabby_contains_injectives X F hF)
    (normalizedCoefficient_denominators (Geometric.flasqueSheaves ℝ X.top)
      (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X)
      (actualFlabbyHomotopy_denominators X))

/-- Reflexivity for the original geometric evaluation is a triangulated condition. -/
theorem actualNormalizedBoundedDerived_reflexive_isTriangulated (j : ℕ) (X : TestSpace) :
    letI := actualNormalizedBoundedDerivedCommShift j X
    (actualNormalizedBoundedDerivedBiduality j X).reflexive.IsTriangulated := by
  letI := actualNormalizedBoundedDerivedCommShift j X
  letI := actualNormalizedBoundedDerived_isTriangulated j X
  exact biduality_reflexive_isTriangulated (actualNormalizedBoundedDerivedBiduality j X)
    (actualNormalizedBoundedDerived_evaluation_commShift j X)

/-- Both native exactness fields hold on the actual geometric reflexive category. -/
theorem actualNormalizedBoundedDerived_reflexive_isExact (j : ℕ) (X : TestSpace) :
    letI := actualNormalizedBoundedDerivedCommShift j X
    letI := actualNormalizedBoundedDerived_isTriangulated j X
    letI := actualNormalizedBoundedDerived_reflexive_isTriangulated j X
    (reflexiveDuality (actualNormalizedBoundedDerivedBiduality j X)).IsExact := by
  letI := actualNormalizedBoundedDerivedCommShift j X
  letI := actualNormalizedBoundedDerived_isTriangulated j X
  exact reflexiveDuality_isExact_of_evaluation_commShift
    (actualNormalizedBoundedDerivedBiduality j X)
    (actualNormalizedBoundedDerived_evaluation_commShift j X)

end
end Submission.Obl.hs304_local_verdier_theory_exists
