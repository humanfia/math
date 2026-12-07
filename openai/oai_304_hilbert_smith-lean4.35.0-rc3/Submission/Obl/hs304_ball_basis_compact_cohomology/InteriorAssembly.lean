import Submission.Obl.hs304_ball_basis_compact_cohomology.InteriorDegreeZero
import Submission.Obl.hs304_ball_basis_compact_cohomology.Acyclicity
import Submission.Obl.hs304_verdier_core_stability.ClosedUnion

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance interiorAssemblyDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The literal closed complement has the actual direct-image cohomology of
the standard sphere, using the accepted source-parameterization theorem. -/
def interiorBoundaryDerivedIso (n : ℕ) :
    (derivedPush (toPoint (interiorBoundaryTop (n + 1)))).obj
      (realConstantComplex (interiorBoundaryTop (n + 1))) ≅
    (derivedPush (toPoint (TestSpace.sphere n).top)).obj
      (realConstantComplex (TestSpace.sphere n).top) :=
  (Submission.Obl.hs304_verdier_core_stability.constantImageIsoOfIso
    (toPoint (interiorBoundaryTop (n + 1)))
    (TopCat.isoOfHomeo (interiorBoundarySphereHomeomorph n))
    (toPoint (TestSpace.sphere n).top) rfl).symm

/-- Positive sphere cohomology and its top line determine the literal
full-interior value in every ball dimension at least two. -/
def compactInteriorValueSuccSuccIsoOfSphere (n : ℕ)
    (hvan : ∀ r : ℤ, 0 < r → r ≠ (n + 1 : ℕ) →
      IsZero (cohomologySheaf TestSpace.point.top
        ((derivedPush (toPoint (TestSpace.sphere (n + 1)).top)).obj
          (realConstantComplex (TestSpace.sphere (n + 1)).top)) r))
    (htop : cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.sphere (n + 1)).top)).obj
        (realConstantComplex (TestSpace.sphere (n + 1)).top)) (n + 1 : ℕ) ≅
        realConstant TestSpace.point.top) :
    compactInteriorValue (n + 2) ≅ compactValue (n + 2) := by
  apply compactInteriorValueIsoOfBoundary (n + 2) (by omega)
  · exact closedBall_directImage_cohomologyIsZero (n + 2)
  · intro r hr hnr
    apply IsZero.of_iso (Y := cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.sphere (n + 1)).top)).obj
        (realConstantComplex (TestSpace.sphere (n + 1)).top)) r)
    · rcases lt_or_gt_of_ne hr with hr | hr
      · exact derivedPushSingle_negativeCohomology _ _ r hr
      · exact hvan r hr (by omega)
    · exact (DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) r).mapIso
        (interiorBoundaryDerivedIso (n + 1))
  · exact compactInteriorDegreeZero_isIso n
  · exact (DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top)
      ((n + 2 : ℕ) - 1 : ℤ)).mapIso (interiorBoundaryDerivedIso (n + 1)) ≪≫
      eqToIso (by congr 2; omega) ≪≫ htop

/-- The literal one-ball value uses only acyclicity and the reduced ordinary
coefficient quotient of the standard zero-sphere. -/
def compactInteriorValueOneIsoOfZeroSphere
    (hvan : ∀ r : ℤ, 0 < r →
      IsZero (cohomologySheaf TestSpace.point.top
        ((derivedPush (toPoint (TestSpace.sphere 0).top)).obj
          (realConstantComplex (TestSpace.sphere 0).top)) r))
    (hcoker : cokernel (locallyConstantDirectUnit (toPoint (TestSpace.sphere 0).top)) ≅
      realConstant TestSpace.point.top) :
    compactInteriorValue 1 ≅ compactValue 1 := by
  apply compactInteriorValueOneIsoOfBoundary
  · exact closedBall_directImage_cohomologyIsZero 1
  · intro r hr
    apply IsZero.of_iso (Y := cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.sphere 0).top)).obj
        (realConstantComplex (TestSpace.sphere 0).top)) r)
    · rcases lt_or_gt_of_ne hr with hr | hr
      · exact derivedPushSingle_negativeCohomology _ _ r hr
      · exact hvan r hr
    · exact (DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) r).mapIso
        (interiorBoundaryDerivedIso 0)
  · exact compactInteriorDegreeZero_mono 0
  · exact compactInteriorOneReducedCokernelIso ≪≫ hcoker

/-- The full-interior calculation for all dimensions follows from just the
positive standard-sphere calculation and its reduced zero-sphere coefficient map. -/
def compactInteriorValueIsoOfSphereCohomology
    (hvan : ∀ (n : ℕ) (r : ℤ), 0 < r → r ≠ (n : ℤ) →
      IsZero (cohomologySheaf TestSpace.point.top
        ((derivedPush (toPoint (TestSpace.sphere n).top)).obj
          (realConstantComplex (TestSpace.sphere n).top)) r))
    (htop : ∀ n : ℕ, 0 < n → (cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.sphere n).top)).obj
        (realConstantComplex (TestSpace.sphere n).top)) n ≅ realConstant TestSpace.point.top))
    (hcoker : cokernel (locallyConstantDirectUnit (toPoint (TestSpace.sphere 0).top)) ≅
      realConstant TestSpace.point.top) (n : ℕ) :
    compactInteriorValue n ≅ compactValue n := by
  cases n with
  | zero => exact compactInteriorZeroIso
  | succ n =>
      cases n with
      | zero =>
          exact compactInteriorValueOneIsoOfZeroSphere
            (fun r hr => hvan 0 r hr (by omega)) hcoker
      | succ n =>
          exact compactInteriorValueSuccSuccIsoOfSphere n
            (hvan (n + 1)) (htop (n + 1) (by omega))

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
