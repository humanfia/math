import Submission.Lib.HS304SheafWitt
import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
Canonical free-on-open test diagrams for the interior of a closed ball.
Only definitions are fixed here: compact-source membership and compact
cohomology remain proof obligations.  In particular, extension maps are
fixed by the free-module representable construction.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.BasisDefinitions

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance basisDefinitionsDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Positive-radius Euclidean balls with closed ball contained in the
open unit ball, regarded as opens of the closed unit ball. -/
def smallBallProperty (n : ℕ) : ObjectProperty (Opens (TestSpace.closedBall n).top) :=
  fun U => ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
    Metric.closedBall c r ⊆ Metric.ball 0 1 ∧
    (U : Set (TestSpace.closedBall n).top) =
      (Subtype.val : (TestSpace.closedBall n).top → EuclideanSpace ℝ (Fin n)) ⁻¹'
        Metric.ball c r

/-- The category has all inclusions between its underlying opens. -/
abbrev BallBasis (n : ℕ) := (smallBallProperty n).FullSubcategory

abbrev basisInclusion (n : ℕ) : BallBasis n ⥤ Opens (TestSpace.closedBall n).top :=
  (smallBallProperty n).ι

/-- Sheafified free real modules on the open representables.  Its value
on `U` is canonically extension by zero of the constant sheaf on `U`. -/
def freeOpenSheaf (X : TopCat.{0}) : Opens X ⥤ RealSheaf X :=
  yoneda ⋙
    (Functor.whiskeringRight (Opens X)ᵒᵖ (Type 0) (ModuleCat.{0} ℝ)).obj
      (ModuleCat.free ℝ) ⋙
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)

/-- The covariant diagram of actual sheaves associated to basis balls. -/
def basisSheaf (n : ℕ) : BallBasis n ⥤ RealSheaf (TestSpace.closedBall n).top :=
  basisInclusion n ⋙ freeOpenSheaf (TestSpace.closedBall n).top

/-- The same sheaves placed in derived degree zero. -/
def basisComplex (n : ℕ) : BallBasis n ⥤ Ambient (TestSpace.closedBall n).top :=
  basisSheaf n ⋙ DerivedCategory.Plus.singleFunctor (RealSheaf _) 0

/-- The unique actual map from the closed ball to the specified point. -/
def pointMap (n : ℕ) : (TestSpace.closedBall n).top ⟶ TestSpace.point.top :=
  TopCat.ofHom ⟨fun _ => ⟨0, Set.mem_singleton 0⟩, continuous_const⟩

/-- Actual derived direct images of the basis tests, with all extension maps. -/
def compactDiagram (n : ℕ) : BallBasis n ⥤ Ambient TestSpace.point.top :=
  basisComplex n ⋙ derivedPush (pointMap n)

/-- The desired naturally oriented top compact cohomology diagram. -/
def orientationDiagram (n : ℕ) : BallBasis n ⥤ Ambient TestSpace.point.top :=
  (Functor.const (BallBasis n)).obj
    ((realConstantComplex TestSpace.point.top)⟦-(n : ℤ)⟧)

/-- Actual sections restricted to the basis, including their restriction maps. -/
def basisSections (n : ℕ) (F : RealSheaf (TestSpace.closedBall n).top) :
    (BallBasis n)ᵒᵖ ⥤ ModuleCat.{0} ℝ :=
  (basisInclusion n).op ⋙ F.obj

end
end Submission.Obl.hs304_local_ball_dual_interior_constant.BasisDefinitions
