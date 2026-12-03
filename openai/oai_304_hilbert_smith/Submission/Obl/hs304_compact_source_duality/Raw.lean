import Submission.Obl.hs304_compact_source_duality.Stages

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Obl.hs304_compact_source_duality.Raw

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance (X : TopCat.{0}) : Linear ℝ (TestCategory X) := testLinear X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-! Literal dependent pairs used by the frozen child types. Conversions below
only repackage their coordinates into the readable staged structures. -/

abbrev System (j : ℕ) :=
  (Σ' (duality : ∀ X : TestSpace, Duality (TestCategory X.top)), (Σ' (exactness : ∀ X : TestSpace, (duality X).IsExact), (Σ' (linear : ∀ (X : TestSpace) (A B : TestCategory X.top) (r : ℝ) (f : A ⟶ B),
    (duality X).map (r • f) = r • (duality X).map f), (Σ' (localData : ∀ X : TestSpace, LocalCategoryData X), (Σ' (localTheory : LocalTheory j localData), (Σ' (orientationTransport : OrientationTransport j localData localTheory), (Σ' (inclusionDuality : ∀ X : TestSpace,
    ExactDualityFunctor (duality X) (localTheory.duality X)), ∀ X : TestSpace,
    (inclusionDuality X).functor ≅ coreToLocal (localData X))))))))

abbrev Models {j : ℕ} (S : System j) :=
  let S_duality := S.1; (Σ' (pointObject : TestCategory TestSpace.point.top), (Σ' (pointObjectIso : (testInclusion TestSpace.point.top).obj pointObject ≅
    realConstantComplex TestSpace.point.top), (Σ' (pointDual : (S_duality TestSpace.point).obj pointObject ≅
    pointObject⟦(-(2 * j + 3 : ℤ))⟧), (Σ' (ballObject : ∀ n : ℕ, TestCategory (TestSpace.closedBall n).top), (Σ' (ballObjectIso : ∀ n : ℕ,
    (testInclusion (TestSpace.closedBall n).top).obj (ballObject n) ≅
      realConstantComplex (TestSpace.closedBall n).top), (Σ' (ballOtherCohomology : ∀ (n : ℕ) (r : ℤ), r ≠ (2 * j + 3 : ℤ) - n →
    IsZero (dualCohomology (TestSpace.closedBall n).top
      (S_duality (TestSpace.closedBall n)) (ballObject n) r)), (Σ' (ballInteriorCohomology : ∀ n : ℕ,
    Nonempty (onBallInterior n
      (dualCohomology (TestSpace.closedBall n).top
        (S_duality (TestSpace.closedBall n)) (ballObject n) ((2 * j + 3 : ℤ) - n)) ≅
      onBallInterior n (realConstant (TestSpace.closedBall n).top))), (Σ' (ballBoundaryCohomology : ∀ (n : ℕ) (x : (TestSpace.closedBall n).top),
    x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
    IsZero (sheafStalk (TestSpace.closedBall n).top
      (dualCohomology (TestSpace.closedBall n).top
        (S_duality (TestSpace.closedBall n)) (ballObject n) ((2 * j + 3 : ℤ) - n)) x)), (Σ' (orientation : (S_duality (TestSpace.sphere (2 * j + 3))).Form), (testInclusion (TestSpace.sphere (2 * j + 3)).top).obj
      orientation.obj ≅ realConstantComplex (TestSpace.sphere (2 * j + 3)).top)))))))))

abbrev CompactImages {j : ℕ} (S : System j) :=
  let S_duality := S.1; let S_localTheory := S.2.2.2.2.1; let S_inclusionDuality := S.2.2.2.2.2.2.1; (Σ' (push : ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)),
    ExactDualityFunctor (S_duality X) (S_duality Y)), (Σ' (underlyingPush : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    (push X Y f).functor ⋙ testInclusion Y.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)), (Σ' (identityComparison : ∀ X : TestSpace,
    Nonempty (DualityFunctor.IdentityComparison
      (push X X (ContinuousMap.id X.top)).toDualityFunctor)), (Σ' (compositionComparison : ∀ (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
    Nonempty (DualityFunctor.CompositionComparison
      (push X Y f).toDualityFunctor (push Y Z g).toDualityFunctor
      (push X Z (g.comp f)).toDualityFunctor)), (Σ' (inclusionProper : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    Nonempty (DualityFunctor.CompatibleIso
      ((push X Y f).toDualityFunctor.comp (S_inclusionDuality Y).toDualityFunctor)
      ((S_inclusionDuality X).toDualityFunctor.comp
        (S_localTheory.proper X Y f hf).toDualityFunctor))), ∀ (U X : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i),
    Nonempty (DualityFunctor.CompatibleIso
      (((push U X i).toDualityFunctor.comp (S_inclusionDuality X).toDualityFunctor).comp
        (S_localTheory.restrict X U i hi).toDualityFunctor)
      (S_inclusionDuality U).toDualityFunctor))))))

abbrev WittHomotopy {j : ℕ} (S : System j) (P : CompactImages S) :=
  let S_duality := S.1; let P_push := P.1; (Σ' (wittPush : ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)),
    WittGroup (S_duality X) →+ WittGroup (S_duality Y)), (Σ' (wittPush_class : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (A : (S_duality X).Form),
    wittPush X Y f (wittClass (S_duality X) A) =
      wittClass (S_duality Y) ((P_push X Y f).toDualityFunctor.mapForm A)), (Σ' (pushIdentity : ∀ X : TestSpace,
    wittPush X X (ContinuousMap.id X.top) = AddMonoidHom.id _), (Σ' (pushComposition : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
    wittPush X Z (g.comp f) = (wittPush Y Z g).comp (wittPush X Y f)), ∀ (X Y : TestSpace) (f g : C(X.top, Y.top)),
    f.Homotopic g → wittPush X Y f = wittPush X Y g))))

def system {j : ℕ} (S : System j) : Stages.System j :=
  ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, S.2.2.2.2.1, S.2.2.2.2.2.1, S.2.2.2.2.2.2.1, S.2.2.2.2.2.2.2⟩

def models {j : ℕ} (S : System j) (N : Models S) :
    Stages.Models (system S) :=
  ⟨N.1, N.2.1, N.2.2.1, N.2.2.2.1, N.2.2.2.2.1, N.2.2.2.2.2.1, N.2.2.2.2.2.2.1, N.2.2.2.2.2.2.2.1, N.2.2.2.2.2.2.2.2.1, N.2.2.2.2.2.2.2.2.2⟩

def compactImages {j : ℕ} (S : System j) (P : CompactImages S) :
    Stages.CompactImages (system S) :=
  ⟨P.1, P.2.1, P.2.2.1, P.2.2.2.1, P.2.2.2.2.1, P.2.2.2.2.2⟩

def wittHomotopy {j : ℕ} (S : System j) (P : CompactImages S) (H : WittHomotopy S P) :
    Stages.WittHomotopy (system S) (compactImages S P) :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2⟩

end

end Submission.Obl.hs304_compact_source_duality.Raw
