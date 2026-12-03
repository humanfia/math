import Submission.Obl.hs304_local_verdier_theory_exists.GeometricNormalizedExact
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricDerivedAdditive
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricDerivedLinear
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCarrierShift
import Submission.Obl.hs304_local_verdier_theory_exists.LocalCategories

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
local instance localDualityDerived (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) :=
  derivedChoice X.top
local instance localDualityLinear (X : TestSpace) : Linear ℝ (RealSheaf X.top) :=
  Submission.Lib.HS304SheafWitt.realSheafLinear X.top
local instance localDualityFullAdditive (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.Additive :=
  actualNormalizedBoundedDerivedBiduality_additive j X
local instance localDualityFullCommShift (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.CommShift ℤ :=
  actualNormalizedBoundedDerivedCommShift j X
local instance localDualityFullTriangulated (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.IsTriangulated :=
  actualNormalizedBoundedDerived_isTriangulated j X

/-- The actual normalized weak dual on the required bounded-below ambient carrier. -/
abbrev actualNormalizedPlusBiduality (j : ℕ) (X : TestSpace) :=
  boundedPlusBiduality (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)

/-- The bounded local category uses precisely this carrier and its original evaluation. -/
abbrev actualNormalizedLocalBiduality (j : ℕ) (X : TestSpace)
    (h : ∀ A : TestCategory X.top, ∃ a b : ℤ, ∀ r : ℤ,
      r < a ∨ b < r → IsZero (cohomologySheaf X.top A.obj r)) :
    Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory (boundedLocalCategory X h)) :=
  actualNormalizedPlusBiduality j X

/-- Scalar additivity survives the strict carrier change. -/
theorem actualNormalizedPlusBiduality_additive (j : ℕ) (X : TestSpace) :
    (actualNormalizedPlusBiduality j X).functor.Additive :=
  boundedPlusBidualityAdditive (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)

/-- The chosen normalized exact shifts on the actual local carrier. -/
abbrev actualNormalizedPlusCommShift (j : ℕ) (X : TestSpace) :
    (actualNormalizedPlusBiduality j X).functor.CommShift ℤ :=
  boundedPlusBidualityCommShift (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)

/-- The same dual preserves distinguished triangles in the local ambient carrier. -/
theorem actualNormalizedPlusBiduality_isTriangulated (j : ℕ) (X : TestSpace) :
    letI := actualNormalizedPlusCommShift j X
    (actualNormalizedPlusBiduality j X).functor.IsTriangulated :=
  boundedPlusBiduality_triangulated (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)

/-- The actual normalized evaluation retains its canonical shift equation. -/
theorem actualNormalizedPlusBiduality_evaluation_commShift (j : ℕ) (X : TestSpace) :
    letI := actualNormalizedPlusCommShift j X
    letI := rightOpShiftData (actualNormalizedPlusBiduality j X).functor
    NatTrans.CommShift (actualNormalizedPlusBiduality j X).evaluation ℤ :=
  boundedPlusBiduality_evaluation_commShift (RealSheaf X.top)
    (actualNormalizedBoundedDerivedBiduality j X)
    (actualNormalizedBoundedDerived_evaluation_commShift j X)

/-- The actual reflexive locus is triangulated in the required carrier. -/
theorem actualNormalizedPlusBiduality_reflexive_isTriangulated (j : ℕ) (X : TestSpace) :
    letI := actualNormalizedPlusCommShift j X
    (actualNormalizedPlusBiduality j X).reflexive.IsTriangulated := by
  letI := actualNormalizedPlusCommShift j X
  letI := actualNormalizedPlusBiduality_additive j X
  letI := actualNormalizedPlusBiduality_isTriangulated j X
  exact biduality_reflexive_isTriangulated (actualNormalizedPlusBiduality j X)
    (actualNormalizedPlusBiduality_evaluation_commShift j X)

/-- The original real scalar formula passes to the same ambient local carrier. -/
theorem actualNormalizedPlusBiduality_map_smul (j : ℕ) (X : TestSpace)
    (A B : BoundedPlusCarrier (RealSheaf X.top)) (r : ℝ) (f : A ⟶ B) :
    (actualNormalizedPlusBiduality j X).map (r • f) =
      r • (actualNormalizedPlusBiduality j X).map f :=
  boundedPlusBiduality_map_smul (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)
    (fun _ _ r f => actualNormalizedBoundedDerivedBiduality_map_smul j X r f) A B r f

/-- Reflexivity is exactly invertibility of the original full-derived evaluation. -/
theorem actualNormalizedPlusBiduality_reflexive_iff (j : ℕ) (X : TestSpace)
    (A : BoundedPlusCarrier (RealSheaf X.top)) :
    (actualNormalizedPlusBiduality j X).reflexive A ↔
      (actualNormalizedBoundedDerivedBiduality j X).reflexive
        ((boundedPlusToFull (RealSheaf X.top)).obj A) :=
  boundedPlus_reflexive_iff (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X) A

/-- The literal constant complex in the native bounded carrier, in every space. -/
def actualBoundedRealConstant (X : TestSpace) : BoundedFullCarrier (RealSheaf X.top) :=
  ⟨(realConstantComplex X.top).obj, by
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · change ((DerivedCategory.singleFunctor (RealSheaf X.top) 0).obj
        (realConstant X.top)).IsGE 0
      infer_instance
    · change ((DerivedCategory.singleFunctor (RealSheaf X.top) 0).obj
        (realConstant X.top)).IsLE 0
      infer_instance⟩

end
end Submission.Obl.hs304_local_verdier_theory_exists
