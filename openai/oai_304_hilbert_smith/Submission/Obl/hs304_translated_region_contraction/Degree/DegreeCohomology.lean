-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file DegreeCohomology.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Obl.hs304_translated_region_contraction.Degree.GeometryTranslation
import Submission.Obl.hs304_compact_source_germ_calculus.Support

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance degreeCohomologyDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance degreeCohomologyTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- Cohomology of the actual translated dual object, including the native
inclusion's comparison with the ambient shift. -/
def degreeDualCohomologyIso (X : TopCat.{0}) (D : ExactDualityData (TestCategory X))
    (A : TestCategory X) (s k : ℤ) :
    dualCohomology X (D.degree s).duality A k ≅ dualCohomology X D.duality A (k - s) := by
  let v : (testInclusion X).obj ((D.degree s).duality.obj A) ≅
      ((testInclusion X).obj (D.duality.obj A))⟦-s⟧ :=
    (testInclusion X).mapIso ((D.degreeIso s).app (op A)) ≪≫
      ((testInclusion X).commShiftIso (-s)).app (D.duality.obj A)
  refine (DerivedCategory.Plus.homologyFunctor (RealSheaf X) k).mapIso v ≪≫ ?_
  simpa only [dualCohomology, cohomologySheaf, sub_eq_add_neg, add_comm] using
    Submission.Obl.hs304_compact_source_germ_calculus.cohomologyShiftIso
      ((testInclusion X).obj (D.duality.obj A)) (-s) k

variable {j : ℕ} (T : Geometry j)

/-- The actual point dual has the translated normalization degree d+s. -/
def geometryDegreePointIso (s : ℤ) :
    ((geometryDegreeData T TestSpace.point).degree s).duality.obj T.pointObject ≅
      T.pointObject⟦-((2 * j + 3 : ℤ) + s)⟧ :=
  ((geometryDegreeData T TestSpace.point).degreeIso s).app (op T.pointObject) ≪≫
    (shiftFunctor (TestCategory TestSpace.point.top) (-s)).mapIso T.pointDual ≪≫
    (shiftFunctorAdd' (TestCategory TestSpace.point.top) (-(2 * j + 3 : ℤ)) (-s)
      (-((2 * j + 3 : ℤ) + s)) (by omega)).symm.app T.pointObject

/-- The only cohomology sheaf of a translated dual ball is the original
one, at the actual shifted degree d+s-n. -/
def geometryDegreeBallCohomologyIso (s : ℤ) (n : ℕ) :
    dualCohomology (TestSpace.closedBall n).top
      ((geometryDegreeData T (TestSpace.closedBall n)).degree s).duality
      (T.ballObject n) ((2 * j + 3 : ℤ) + s - n) ≅
    dualCohomology (TestSpace.closedBall n).top (T.duality (TestSpace.closedBall n))
      (T.ballObject n) ((2 * j + 3 : ℤ) - n) :=
  degreeDualCohomologyIso (TestSpace.closedBall n).top
    (geometryDegreeData T (TestSpace.closedBall n)) (T.ballObject n) s
      ((2 * j + 3 : ℤ) + s - n) ≪≫
    eqToIso (congrArg (dualCohomology (TestSpace.closedBall n).top
      (T.duality (TestSpace.closedBall n)) (T.ballObject n)) (by omega))

theorem geometryDegreeBallOtherCohomology (s : ℤ) (n : ℕ) (k : ℤ)
    (hk : k ≠ (2 * j + 3 : ℤ) + s - n) :
    IsZero (dualCohomology (TestSpace.closedBall n).top
      ((geometryDegreeData T (TestSpace.closedBall n)).degree s).duality (T.ballObject n) k) :=
  (T.ballOtherCohomology n (k - s) (by omega)).of_iso
    (degreeDualCohomologyIso (TestSpace.closedBall n).top
      (geometryDegreeData T (TestSpace.closedBall n)) (T.ballObject n) s k)

/-- The pinned real constant on the ball interior persists in every
translated normalization, as an actual isomorphism of section functors. -/
theorem geometryDegreeBallInteriorCohomology (s : ℤ) (n : ℕ) :
    Nonempty (onBallInterior n (dualCohomology (TestSpace.closedBall n).top
      ((geometryDegreeData T (TestSpace.closedBall n)).degree s).duality
      (T.ballObject n) ((2 * j + 3 : ℤ) + s - n)) ≅
        onBallInterior n (realConstant (TestSpace.closedBall n).top)) := by
  obtain ⟨c⟩ := T.ballInteriorCohomology n
  exact ⟨Functor.isoWhiskerLeft (Over.forget (ballInteriorOpen n)).op
    ((TopCat.Sheaf.forget (ModuleCat ℝ) (TestSpace.closedBall n).top).mapIso
      (geometryDegreeBallCohomologyIso T s n)) ≪≫ c⟩

theorem geometryDegreeBallBoundaryCohomology (s : ℤ) (n : ℕ)
    (x : (TestSpace.closedBall n).top)
    (hx : x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IsZero (sheafStalk (TestSpace.closedBall n).top
      (dualCohomology (TestSpace.closedBall n).top
        ((geometryDegreeData T (TestSpace.closedBall n)).degree s).duality
        (T.ballObject n) ((2 * j + 3 : ℤ) + s - n)) x) :=
  (T.ballBoundaryCohomology n x hx).of_iso
    ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).mapIso
      ((TopCat.Sheaf.forget (ModuleCat ℝ) (TestSpace.closedBall n).top).mapIso
        (geometryDegreeBallCohomologyIso T s n)))

end

end Submission.Obl.hs304_translated_region_contraction
