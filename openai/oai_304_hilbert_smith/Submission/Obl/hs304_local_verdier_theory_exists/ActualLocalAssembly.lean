import Submission.Obl.hs304_local_verdier_theory_exists.ActualLocalCoherence
import Submission.Obl.hs304_local_verdier_theory_exists.RawLocalAssembly
import Submission.Obl.hs304_local_verdier_theory_exists.BallReflexivity
import Submission.Obl.hs304_local_verdier_theory_exists.OpenConstantLines

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
noncomputable section
local instance concreteAssemblyDerived (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) :=
  derivedChoice X.top
local instance concreteAssemblyTriangulated {X : TestSpace} (B : LocalCategoryData X) :
    B.objects.IsTriangulated := B.triangulated
local instance concreteAssemblyPlusAdditive (j : ℕ) (X : TestSpace) :
    (actualNormalizedPlusBiduality j X).functor.Additive := actualNormalizedPlusBiduality_additive j X
local instance concreteAssemblyPlusCommShift (j : ℕ) (X : TestSpace) :
    (actualNormalizedPlusBiduality j X).functor.CommShift ℤ := actualNormalizedPlusCommShift j X
local instance concreteAssemblyPlusTriangulated (j : ℕ) (X : TestSpace) :
    (actualNormalizedPlusBiduality j X).functor.IsTriangulated :=
  actualNormalizedPlusBiduality_isTriangulated j X
local instance concreteAssemblyPlusReflexive (j : ℕ) (X : TestSpace) :
    (actualNormalizedPlusBiduality j X).reflexive.IsTriangulated :=
  actualNormalizedPlusBiduality_reflexive_isTriangulated j X
local instance concreteAssemblyOpenAdditive (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedPlusOpen j X U i hi).functor.Additive := actualNormalizedPlusOpen_additive j X U i hi
local instance concreteAssemblyOpenCommShift (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedPlusOpen j X U i hi).functor.CommShift ℤ := actualNormalizedPlusOpenCommShift j X U i hi
local instance concreteAssemblyOpenTriangulated (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedPlusOpen j X U i hi).functor.IsTriangulated :=
  actualNormalizedPlusOpen_isTriangulated j X U i hi
local instance concreteAssemblyOpenComparison (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    NatTrans.CommShift (actualNormalizedPlusOpen j X U i hi).comparison.hom ℤ :=
  actualNormalizedPlusOpen_comparison_commShift j X U i hi
local instance concreteAssemblyProperAdditive (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedPlusProper j X Y f hf).functor.Additive := actualNormalizedPlusProper_additive j X Y f hf
local instance concreteAssemblyProperCommShift (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedPlusProper j X Y f hf).functor.CommShift ℤ := actualNormalizedPlusProperCommShift j X Y f hf
local instance concreteAssemblyProperTriangulated (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedPlusProper j X Y f hf).functor.IsTriangulated :=
  actualNormalizedPlusProper_isTriangulated j X Y f hf
local instance concreteAssemblyProperComparison (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    NatTrans.CommShift (actualNormalizedPlusProper j X Y f hf).comparison.hom ℤ :=
  actualNormalizedPlusProper_comparison_commShift j X Y f hf

/-- Every continuous map from a closed test ball to a test space is proper. -/
theorem closedBallMap_isProper (n : ℕ) (X : TestSpace)
    (f : C((TestSpace.closedBall n).top, X.top)) : IsProperMap f := by
  letI : T2Space X.top := testSpace_t2 X
  letI : CompactSpace (TestSpace.closedBall n).top := by
    change CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    infer_instance
  exact f.continuous.isProperMap

variable (j : ℕ)
    (hBounded : ∀ (X : TestSpace) (A : TestCategory X.top), ∃ a b : ℤ, ∀ r : ℤ,
      r < a ∨ b < r → IsZero (cohomologySheaf X.top A.obj r))
    (hBall : ∀ n : ℕ, (actualNormalizedBoundedDerivedBiduality j (TestSpace.closedBall n)).reflexive
      (actualBoundedRealConstant (TestSpace.closedBall n)))

include hBall in
/-- The actual ball evaluations imply reflexivity of every literal test object. -/
theorem actualNormalizedLocal_testReflexive (X : TestSpace) (A : TestCategory X.top) :
    (actualNormalizedPlusBiduality j X).reflexive
      ((coreToLocal (boundedLocalCategory X (hBounded X))).obj A) := by
  let B := fun X => boundedLocalCategory X (hBounded X)
  letI : ∀ X : TestSpace, (actualNormalizedPlusBiduality j X).reflexive.IsTriangulated :=
    fun X => actualNormalizedPlusBiduality_reflexive_isTriangulated j X
  apply testReflexive_of_balls B (fun X => actualNormalizedPlusBiduality j X)
    (fun n X f => actualNormalizedPlusProper j (TestSpace.closedBall n) X f (closedBallMap_isProper n X f))
    (fun n X f => actualNormalizedPlusProperUnderlying j (TestSpace.closedBall n) X f
      (closedBallMap_isProper n X f)) ?_ X A
  intro n
  exact (actualNormalizedPlusBiduality_reflexive_iff j (TestSpace.closedBall n)
    (ballConstantLocal B n)).mpr (hBall n)

include hBounded hBall in
set_option maxHeartbeats 1500000 in
/-- All concrete local-theory fields follow from actual closed-ball reflexivity
and one symmetric actual constant line on the whole Euclidean space. -/
theorem actualLocalTheory_of_ballReflexivity_and_wholeLine
    (hWhole : ∃ A : (actualNormalizedBoundedDerivedBiduality j
        (TestSpace.euclideanOpen (2 * j + 3) ⊤)).Form,
      Nonempty ((boundedFullToAmbient (TestSpace.euclideanOpen (2 * j + 3) ⊤).top).obj A.obj ≅
        realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) ⊤).top)) :
    ∃ L : ∀ X : TestSpace, LocalCategoryData X, Nonempty (LocalTheory j L) := by
  let B := fun X => boundedLocalCategory X (hBounded X)
  let D := fun X => actualNormalizedPlusBiduality j X
  letI : ∀ X : TestSpace, (D X).functor.Additive :=
    fun X => actualNormalizedPlusBiduality_additive j X
  letI : ∀ X : TestSpace, (D X).functor.CommShift ℤ :=
    fun X => actualNormalizedPlusCommShift j X
  letI : ∀ X : TestSpace, (D X).functor.IsTriangulated :=
    fun X => actualNormalizedPlusBiduality_isTriangulated j X
  letI : ∀ X : TestSpace, (D X).reflexive.IsTriangulated :=
    fun X => actualNormalizedPlusBiduality_reflexive_isTriangulated j X
  letI : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
      (actualNormalizedPlusOpen j X U i hi).functor.Additive :=
    fun X U i hi => actualNormalizedPlusOpen_additive j X U i hi
  letI : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
      (actualNormalizedPlusOpen j X U i hi).functor.CommShift ℤ :=
    fun X U i hi => actualNormalizedPlusOpenCommShift j X U i hi
  letI : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
      (actualNormalizedPlusOpen j X U i hi).functor.IsTriangulated :=
    fun X U i hi => actualNormalizedPlusOpen_isTriangulated j X U i hi
  letI : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
      NatTrans.CommShift (actualNormalizedPlusOpen j X U i hi).comparison.hom ℤ :=
    fun X U i hi => actualNormalizedPlusOpen_comparison_commShift j X U i hi
  letI : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
      (actualNormalizedPlusProper j X Y f hf).functor.Additive :=
    fun X Y f hf => actualNormalizedPlusProper_additive j X Y f hf
  letI : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
      (actualNormalizedPlusProper j X Y f hf).functor.CommShift ℤ :=
    fun X Y f hf => actualNormalizedPlusProperCommShift j X Y f hf
  letI : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
      (actualNormalizedPlusProper j X Y f hf).functor.IsTriangulated :=
    fun X Y f hf => actualNormalizedPlusProper_isTriangulated j X Y f hf
  letI : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
      NatTrans.CommShift (actualNormalizedPlusProper j X Y f hf).comparison.hom ℤ :=
    fun X Y f hf => actualNormalizedPlusProper_comparison_commShift j X Y f hf
  have hTest := actualNormalizedLocal_testReflexive j hBounded hBall
  have hLine (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
      ∃ A : (D (TestSpace.euclideanOpen (2 * j + 3) U)).Form,
        Nonempty ((localInclusion (B (TestSpace.euclideanOpen (2 * j + 3) U))).obj A.obj ≅
          realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) U).top) := by
    letI : ∀ V : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))),
        (D (TestSpace.euclideanOpen (2 * j + 3) V)).functor.Additive :=
      fun V => actualNormalizedPlusBiduality_additive j _
    letI : ∀ V : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))),
        (D (TestSpace.euclideanOpen (2 * j + 3) V)).functor.CommShift ℤ :=
      fun V => actualNormalizedPlusCommShift j _
    letI : ∀ V : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))),
        (D (TestSpace.euclideanOpen (2 * j + 3) V)).reflexive.IsStableUnderShift ℤ :=
      fun V => inferInstanceAs ((actualNormalizedPlusBiduality j _).reflexive.IsStableUnderShift ℤ)
    apply euclideanConstantLines_of_whole (2 * j + 3)
      (fun V => B (TestSpace.euclideanOpen (2 * j + 3) V))
      (fun V => D (TestSpace.euclideanOpen (2 * j + 3) V))
      (fun V => ambientOpenRestriction _ _ (euclideanOpenToWhole (2 * j + 3) V)
        (euclideanOpenToWhole_isOpenEmbedding (2 * j + 3) V))
      (fun V => actualNormalizedPlusOpen j _ _ (euclideanOpenToWhole (2 * j + 3) V)
        (euclideanOpenToWhole_isOpenEmbedding (2 * j + 3) V))
      (fun V => actualNormalizedPlusOpenUnderlying j _ _ (euclideanOpenToWhole (2 * j + 3) V)
        (euclideanOpenToWhole_isOpenEmbedding (2 * j + 3) V)) ?_ U
    obtain ⟨A, e⟩ := hWhole
    exact ⟨boundedPlusForm _ _ A, e⟩
  refine ⟨fun X => reflexiveLocalCategory (B X) (D X) (hTest X), ?_⟩
  exact localTheoryOfRawOperations j B D hTest
    (actualNormalizedPlusBiduality_evaluation_commShift j)
    (actualNormalizedPlusBiduality_map_smul j)
    ambientOpenRestriction (actualNormalizedPlusOpen j) (actualNormalizedPlusOpenUnderlying j)
    (actualNormalizedPlusOpen_map_smul j)
    (fun X hi => ⟨(actualNormalizedPlusOpenIdentity j X hi).native⟩)
    (fun X U V i k hi hk hik => ⟨(actualNormalizedPlusOpenComposition j X U V i k hi hk hik).native⟩)
    (actualNormalizedPlusProper j) (actualNormalizedPlusProperUnderlying j)
    (actualNormalizedPlusProper_map_smul j)
    (fun X hi => ⟨(actualNormalizedPlusProperIdentity j X hi).native⟩)
    (fun X Y Z f g hf hg hgf => ⟨(actualNormalizedPlusProperComposition j X Y Z f g hf hg hgf).native⟩)
    (fun X Y U V f g i k hf hg hi hk sq =>
      ⟨(actualNormalizedPlusOpenProperBaseChange j X Y U V f g i k hf hg hi hk sq).native⟩)
    hLine

end
end Submission.Obl.hs304_local_verdier_theory_exists
