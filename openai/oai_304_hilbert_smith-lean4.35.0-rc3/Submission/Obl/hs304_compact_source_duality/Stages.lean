-- Adapted from: here:o164
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false

/-!
Intermediate types for constructing the fixed sheaf Geometry. These structures
only separate its duality, compact-image, model and Witt-homotopy data. They
assert no existence and do not replace any actual sheaf category or quotient.
-/

namespace Submission.Obl.hs304_compact_source_duality.Stages

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance (X : TopCat.{0}) : Linear ℝ (TestCategory X) := testLinear X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- Exact real-linear local and compact-core dualities, with the canonical
local orientation and the compatible exact full inclusion. -/
structure System (j : ℕ) where
  duality : ∀ X : TestSpace, Duality (TestCategory X.top)
  exact : ∀ X : TestSpace, (duality X).IsExact
  linear : ∀ (X : TestSpace) (A B : TestCategory X.top) (r : ℝ) (f : A ⟶ B),
    (duality X).map (r • f) = r • (duality X).map f
  localData : ∀ X : TestSpace, LocalCategoryData X
  localTheory : LocalTheory j localData
  orientationTransport : OrientationTransport j localData localTheory
  inclusionDuality : ∀ X : TestSpace,
    ExactDualityFunctor (duality X) (localTheory.duality X)
  inclusionUnderlying : ∀ X : TestSpace,
    (inclusionDuality X).functor ≅ coreToLocal (localData X)

/-- All continuous images on the compact core, with comparisons to actual
Rf_* and to the same system's local proper images and open restrictions. -/
structure CompactImages {j : ℕ} (S : System j) where
  push : ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)),
    ExactDualityFunctor (S.duality X) (S.duality Y)
  underlyingPush : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    (push X Y f).functor ⋙ testInclusion Y.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)
  identityComparison : ∀ X : TestSpace,
    Nonempty (DualityFunctor.IdentityComparison
      (push X X (ContinuousMap.id X.top)).toDualityFunctor)
  compositionComparison : ∀ (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
    Nonempty (DualityFunctor.CompositionComparison
      (push X Y f).toDualityFunctor (push Y Z g).toDualityFunctor
      (push X Z (g.comp f)).toDualityFunctor)
  inclusionProper : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    Nonempty (DualityFunctor.CompatibleIso
      ((push X Y f).toDualityFunctor.comp (S.inclusionDuality Y).toDualityFunctor)
      ((S.inclusionDuality X).toDualityFunctor.comp
        (S.localTheory.proper X Y f hf).toDualityFunctor))
  openAdjunction : ∀ (U X : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i),
    Nonempty (DualityFunctor.CompatibleIso
      (((push U X i).toDualityFunctor.comp (S.inclusionDuality X).toDualityFunctor).comp
        (S.localTheory.restrict X U i hi).toDualityFunctor)
      (S.inclusionDuality U).toDualityFunctor)

/-- Point shift, actual compact-ball dual cohomology, and a symmetric form
on the actual constant sphere line for the given system. -/
structure Models {j : ℕ} (S : System j) where
  pointObject : TestCategory TestSpace.point.top
  pointObjectIso : (testInclusion TestSpace.point.top).obj pointObject ≅
    realConstantComplex TestSpace.point.top
  pointDual : (S.duality TestSpace.point).obj pointObject ≅
    pointObject⟦(-(2 * j + 3 : ℤ))⟧
  ballObject : ∀ n : ℕ, TestCategory (TestSpace.closedBall n).top
  ballObjectIso : ∀ n : ℕ,
    (testInclusion (TestSpace.closedBall n).top).obj (ballObject n) ≅
      realConstantComplex (TestSpace.closedBall n).top
  ballOtherCohomology : ∀ (n : ℕ) (r : ℤ), r ≠ (2 * j + 3 : ℤ) - n →
    IsZero (dualCohomology (TestSpace.closedBall n).top
      (S.duality (TestSpace.closedBall n)) (ballObject n) r)
  ballInteriorCohomology : ∀ n : ℕ,
    Nonempty (onBallInterior n
      (dualCohomology (TestSpace.closedBall n).top
        (S.duality (TestSpace.closedBall n)) (ballObject n) ((2 * j + 3 : ℤ) - n)) ≅
      onBallInterior n (realConstant (TestSpace.closedBall n).top))
  ballBoundaryCohomology : ∀ (n : ℕ) (x : (TestSpace.closedBall n).top),
    x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
    IsZero (sheafStalk (TestSpace.closedBall n).top
      (dualCohomology (TestSpace.closedBall n).top
        (S.duality (TestSpace.closedBall n)) (ballObject n) ((2 * j + 3 : ℤ) - n)) x)
  orientation : (S.duality (TestSpace.sphere (2 * j + 3))).Form
  orientationIso : (testInclusion (TestSpace.sphere (2 * j + 3)).top).obj
      orientation.obj ≅ realConstantComplex (TestSpace.sphere (2 * j + 3)).top

/-- Image homomorphisms on the actual quotient, including the geometric
homotopy equality. No relation or quotient is added to enforce that equality. -/
structure WittHomotopy {j : ℕ} (S : System j) (P : CompactImages S) where
  wittPush : ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)),
    WittGroup (S.duality X) →+ WittGroup (S.duality Y)
  wittPush_class : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (A : (S.duality X).Form),
    wittPush X Y f (wittClass (S.duality X) A) =
      wittClass (S.duality Y) ((P.push X Y f).toDualityFunctor.mapForm A)
  pushIdentity : ∀ X : TestSpace,
    wittPush X X (ContinuousMap.id X.top) = AddMonoidHom.id _
  pushComposition : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
    wittPush X Z (g.comp f) = (wittPush Y Z g).comp (wittPush X Y f)
  pushHomotopy : ∀ (X Y : TestSpace) (f g : C(X.top, Y.top)),
    f.Homotopic g → wittPush X Y f = wittPush X Y g

end

end Submission.Obl.hs304_compact_source_duality.Stages
