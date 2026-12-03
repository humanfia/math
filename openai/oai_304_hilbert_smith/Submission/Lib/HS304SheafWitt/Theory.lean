-- Adapted from: here:o028
import Submission.Lib.HS304SheafWitt.Basic
import Submission.Lib.HS304SheafWitt.Orientation
import Submission.Lib.HS304LocalInterfaces

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
A common carrier for the sphere and chart constructions. The category at X
is the fixed thick subcategory of actual derived real sheaves defined in Basic.
The abelian group at X is the actual form/lagrangian quotient in Forms. Neither
is a field that a realization may choose. These definitions assert no existence
of duality, lattice, or character classes.
-/

namespace Submission.Lib.HS304SheafWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance (X : TopCat.{0}) : Linear ℝ (TestCategory X) := testLinear X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- Cohomology of the actual dual test object, computed in the ambient category. -/
def dualCohomology (X : TopCat.{0}) (D : Duality (TestCategory X))
    (A : TestCategory X) (r : ℤ) : RealSheaf X :=
  cohomologySheaf X ((testInclusion X).obj (D.obj A)) r

/-- Coherent proper duality on the concrete compact-source categories, in
one fixed odd degree. The point shift, compact-ball interior and boundary cohomology, and constant sphere object are pinned.
The maps on the Witt quotient must be induced by the specified actual form
pushforwards. Homotopy is part of the independent geometric foundation. -/
structure Geometry (j : ℕ) where
  duality : ∀ X : TestSpace, Duality (TestCategory X.top)
  exact : ∀ X : TestSpace, (duality X).IsExact
  linear : ∀ (X : TestSpace) (A B : TestCategory X.top) (r : ℝ) (f : A ⟶ B),
    (duality X).map (r • f) = r • (duality X).map f
  push : ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)),
    DualityFunctor (duality X) (duality Y)
  underlyingPush : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    (push X Y f).functor ⋙ testInclusion Y.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)
  pushAdditive : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    (push X Y f).functor.Additive
  pushShift : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    (push X Y f).functor.CommShift ℤ
  pushDistinguished : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    letI := pushShift X Y f
    ∀ T : Triangle (TestCategory X.top),
      T ∈ distTriang (TestCategory X.top) →
      (push X Y f).functor.mapTriangle.obj T ∈
        distTriang (TestCategory Y.top)
  comparisonShift : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    letI := (duality X).commShift
    letI := (duality Y).commShift
    letI := pushShift X Y f
    NatTrans.CommShift (push X Y f).comparison.hom ℤ
  identityComparison : ∀ X : TestSpace,
    Nonempty (DualityFunctor.IdentityComparison (push X X (ContinuousMap.id X.top)))
  compositionComparison : ∀ (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
    Nonempty (DualityFunctor.CompositionComparison (push X Y f) (push Y Z g)
      (push X Z (g.comp f)))
  wittPush : ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)),
    WittGroup (duality X) →+ WittGroup (duality Y)
  wittPush_class : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (A : (duality X).Form),
    wittPush X Y f (wittClass (duality X) A) =
      wittClass (duality Y) ((push X Y f).mapForm A)
  pushIdentity : ∀ X : TestSpace,
    wittPush X X (ContinuousMap.id X.top) = AddMonoidHom.id _
  pushComposition : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
    wittPush X Z (g.comp f) = (wittPush Y Z g).comp (wittPush X Y f)
  pushHomotopy : ∀ (X Y : TestSpace) (f g : C(X.top, Y.top)),
    f.Homotopic g → wittPush X Y f = wittPush X Y g
  localData : ∀ X : TestSpace, LocalCategoryData X
  localTheory : LocalTheory j localData
  orientationTransport : OrientationTransport j localData localTheory
  inclusionDuality : ∀ X : TestSpace,
    ExactDualityFunctor (duality X) (localTheory.duality X)
  inclusionUnderlying : ∀ X : TestSpace,
    (inclusionDuality X).functor ≅ coreToLocal (localData X)
  inclusionProper : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    Nonempty (DualityFunctor.CompatibleIso
      ((push X Y f).comp (inclusionDuality Y).toDualityFunctor)
      ((inclusionDuality X).toDualityFunctor.comp (localTheory.proper X Y f hf).toDualityFunctor))
  openAdjunction : ∀ (U X : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    Nonempty (DualityFunctor.CompatibleIso
      (((push U X i).comp (inclusionDuality X).toDualityFunctor).comp
        (localTheory.restrict X U i hi).toDualityFunctor)
      (inclusionDuality U).toDualityFunctor)
  pointObject : TestCategory TestSpace.point.top
  pointObjectIso : (testInclusion TestSpace.point.top).obj pointObject ≅
    realConstantComplex TestSpace.point.top
  pointDual : (duality TestSpace.point).obj pointObject ≅ pointObject⟦(-(2 * j + 3 : ℤ))⟧
  ballObject : ∀ n : ℕ, TestCategory (TestSpace.closedBall n).top
  ballObjectIso : ∀ n : ℕ,
    (testInclusion (TestSpace.closedBall n).top).obj (ballObject n) ≅
      realConstantComplex (TestSpace.closedBall n).top
  ballOtherCohomology : ∀ (n : ℕ) (r : ℤ), r ≠ (2 * j + 3 : ℤ) - n →
    IsZero (dualCohomology (TestSpace.closedBall n).top
      (duality (TestSpace.closedBall n)) (ballObject n) r)
  ballInteriorCohomology : ∀ n : ℕ,
    Nonempty (onBallInterior n
      (dualCohomology (TestSpace.closedBall n).top
        (duality (TestSpace.closedBall n)) (ballObject n) ((2 * j + 3 : ℤ) - n)) ≅
      onBallInterior n (realConstant (TestSpace.closedBall n).top))
  ballBoundaryCohomology : ∀ (n : ℕ) (x : (TestSpace.closedBall n).top),
    x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
    IsZero (sheafStalk (TestSpace.closedBall n).top
      (dualCohomology (TestSpace.closedBall n).top
        (duality (TestSpace.closedBall n)) (ballObject n) ((2 * j + 3 : ℤ) - n)) x)
  orientation : (duality (TestSpace.sphere (2 * j + 3))).Form
  orientationIso : (testInclusion (TestSpace.sphere (2 * j + 3)).top).obj orientation.obj ≅
    realConstantComplex (TestSpace.sphere (2 * j + 3)).top

/-- The one concrete integral sphere group used by both constructions. -/
def sphereGroup {j : ℕ} (T : Geometry j) : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (WittGroup (T.duality (TestSpace.sphere (2 * j + 3))))

/-- Its oriented constant-line class. -/
def sphereUnit {j : ℕ} (T : Geometry j) : sphereGroup T :=
  wittClass _ T.orientation

/-- Actual proper pushforward on the concrete sphere Witt group. -/
def spherePush {j : ℕ} (T : Geometry j)
    (f : C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3),
      Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3))) :
    sphereGroup T →+ sphereGroup T :=
  T.wittPush _ _ f

/-- Rational rank one: the denominator may depend on the individual class.
This assertion contains no uniform lattice bound. -/
def IsRationalSphereLine {j : ℕ} (T : Geometry j) : Prop :=
  ∀ x : sphereGroup T, ∃ (m : ℕ) (z : ℤ), 0 < m ∧ m • x = z • sphereUnit T

/-- Normalization, rational rank one, and the action of the seed's degree. -/
def IsSphereCoefficient {j : ℕ} (T : Geometry j) (ρ : sphereGroup T →+ ℚ) : Prop :=
  ρ (sphereUnit T) = 1 ∧ IsRationalSphereLine T ∧
  ∀ (f : C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3),
    Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3))) (x : sphereGroup T),
    ρ (spherePush T f x) =
      (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f : ℚ) * ρ x

/-- The action-free sphere result. Its lattice covers every actual integral
Witt class, with the same denominator, before any prime or chart is chosen. -/
def FixedSphereLattice {j : ℕ} (T : Geometry j) : Prop :=
  ∃ (L : ℕ) (ρ : sphereGroup T →+ ℚ), 0 < L ∧ IsSphereCoefficient T ρ ∧
    ∀ x : sphereGroup T, ∃ z : ℤ, (L : ℚ) * ρ x = z

end
end Submission.Lib.HS304SheafWitt
