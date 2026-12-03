import Submission.Obl.hs304_local_verdier_theory_exists.GeometricNativeConstants
import Submission.Obl.hs304_local_verdier_theory_exists.ActualLocalDuality

/-! Exact input adapters between the shared native geometric models and the
specified full-bounded local-theory factory. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt
noncomputable section
local instance modelInputDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance modelInputT2 (X : TestSpace) : T2Space X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X

/-- Both native model presentations use the same literal total-derived compact dual. -/
def geometricRawDerivedFunctorIso (X : TestSpace) :
    Geometric.rawDerivedCompactDual (K := ℝ) (X := X.top) ≅
      CompactSectionModels.rawDerivedCompactDual (X := X.top) := Iso.refl _

/-- The native shifted constant model gives the full-bounded self-dual object
required by the final signed factory, through its original strict carrier comparison. -/
def actualNormalizedFullConstantSelfdualOfNativeShiftedModel (j : ℕ) (X : TestSpace)
    (q : (((boundedRawDerivedCompactDual X).obj (op (actualBoundedConstant X))).obj).obj ≅
      (realConstantComplex X.top).obj⟦(2 * (j : ℤ) + 3)⟧) :
    actualBoundedRealConstant X ≅
      (actualNormalizedBoundedDerivedBiduality j X).obj (actualBoundedRealConstant X) :=
  (boundedPlusToFull (RealSheaf X.top)).mapIso
      (actualNormalizedConstantSelfdualOfNativeShiftedModel j X q) ≪≫
    (boundedPlusBidualityComparison (RealSheaf X.top)
      (actualNormalizedBoundedDerivedBiduality j X)).app (op (actualBoundedConstant X))

end
end Submission.Obl.hs304_local_verdier_theory_exists
