import Submission.Obl.hs304_compact_cylinder_neutral.DualBallNormalForms
import Submission.Obl.hs304_compact_cylinder_neutral.DualGenerators
import Submission.Obl.hs304_compact_cylinder_neutral.KernelOrthogonal
import Submission.Obl.hs304_compact_cylinder_neutral.CanonicalDualAdjunction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance relativeOrthogonalityDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y
local instance relativeOrthogonalityCoreTriangulated (Y : TopCat.{0}) :
    (testObjects Y).IsTriangulated := testObjects_triangulated Y

/-- Ball normalization places every actual relative interval in the right
orthogonal of the projection kernel. This uses no adjunction-unit hypothesis. -/
theorem normalizedRelative_kernelRightOrthogonal
    (D : ∀ X : TestSpace, Duality (TestCategory X.top))
    (hD : ∀ X : TestSpace, (D X).IsExact)
    (d : ℤ) (v : ∀ n : ℕ, TestCategory (TestSpace.closedBall n).top)
    (vi : ∀ n : ℕ, (v n).obj ≅ realConstantComplex (TestSpace.closedBall n).top)
    (hc : ∀ (n : ℕ) (r : ℤ), r ≠ d - n →
      IsZero (dualCohomology (TestSpace.closedBall n).top (D (TestSpace.closedBall n)) (v n) r))
    (hI : ∀ n : ℕ, Nonempty
      (onBallInterior n (dualCohomology (TestSpace.closedBall n).top
          (D (TestSpace.closedBall n)) (v n) (d - n)) ≅
        onBallInterior n (realConstant (TestSpace.closedBall n).top)))
    (hB : ∀ (n : ℕ) (x : (TestSpace.closedBall n).top), x.val ∈ Metric.sphere 0 1 →
      IsZero (sheafStalk (TestSpace.closedBall n).top
        (dualCohomology (TestSpace.closedBall n).top (D (TestSpace.closedBall n)) (v n) (d - n)) x))
    (F : ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)), ExactDualityFunctor (D X) (D Y))
    (αF : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
      (F X Y f).functor ⋙ testInclusion Y.top ≅
        testInclusion X.top ⋙ derivedPush (TopCat.ofHom f))
    (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top) (A : TestCategory X.top) :
    kernelRightOrthogonal (F Z X (cylinderProjection e)).functor
      ((coreRelativeShifted X Z e).obj A) := by
  let P := F Z X (cylinderProjection e)
  let H := coreCylinder X Z e (cylinderCore_preserves X Z e)
  let J := canonicalCoreRelative X Z e
  let JR := coreRelativeShifted X Z e
  let a : H ⊣ P.functor :=
    coreCylinderAdjunction X Z e (cylinderCore_preserves X Z e) P.functor
      (αF Z X (cylinderProjection e))
  let b := canonicalDualAdjunction (parentFunctor P.toDualityFunctor) H a
  let Q := (kernelRightOrthogonal P.functor).inverseImage JR
  letI := P.commShift
  letI := canonicalCoreRelativeCommShift X Z e
  letI := canonicalCoreRelativeIsTriangulated X Z e
  letI : Q.IsTriangulated := relativeShiftKernelOrthogonalIsTriangulated P.functor J (1 : ℤ)
  letI : Q.IsStableUnderRetracts := relativeKernelOrthogonalStableUnderRetracts P.functor JR
  letI := kernelRightOrthogonalClosedIso P.functor
  apply property_on_core_of_dual_ballImages X (D X) (hD X) v vi
    (fun n f => (F (TestSpace.closedBall n) X f).functor)
    (fun n f => αF (TestSpace.closedBall n) X f) Q _ A
  intro n f
  exact (kernelRightOrthogonal P.functor).prop_of_iso
    (dualBallImageNormalForm D d v vi hc hI hB F αF X Z e n f).symm
    (rightAdjoint_kernelRightOrthogonal b _)

end
end Submission.Obl.hs304_compact_cylinder_neutral
