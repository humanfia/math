import Submission.Obl.hs304_local_verdier_theory_exists.ActualLocalAssembly
import Submission.Obl.hs304_local_verdier_theory_exists.UniformEvaluationSign
import Submission.Obl.hs304_verdier_sphere_line.ConstantComplexEndomorphisms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
noncomputable section
local instance signedAssemblyDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance signedAssemblySheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X
local instance signedAssemblyAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance signedAssemblyLocalTriangulated {X : TestSpace} (B : LocalCategoryData X) :
    B.objects.IsTriangulated := B.triangulated
local instance signedAssemblyFullAdditive (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.Additive :=
  actualNormalizedBoundedDerivedBiduality_additive j X
local instance signedAssemblyPlusAdditive (j : ℕ) (X : TestSpace) :
    (actualNormalizedPlusBiduality j X).functor.Additive := actualNormalizedPlusBiduality_additive j X
local instance signedAssemblyPlusCommShift (j : ℕ) (X : TestSpace) :
    (actualNormalizedPlusBiduality j X).functor.CommShift ℤ := actualNormalizedPlusCommShift j X
local instance signedAssemblyOpenAdditive (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualNormalizedPlusOpen j X U i hi).functor.Additive := actualNormalizedPlusOpen_additive j X U i hi
local instance signedAssemblyProperAdditive (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedPlusProper j X Y f hf).functor.Additive := actualNormalizedPlusProper_additive j X Y f hf

/-- The alternate uniform evaluation sign, with the actual dual operation retained. -/
abbrev actualNegatedPlusBiduality (j : ℕ) (X : TestSpace) :=
  negatedBiduality (actualNormalizedPlusBiduality j X)

local instance signedAssemblyNegAdditive (j : ℕ) (X : TestSpace) :
    (actualNegatedPlusBiduality j X).functor.Additive := actualNormalizedPlusBiduality_additive j X
local instance signedAssemblyNegCommShift (j : ℕ) (X : TestSpace) :
    (actualNegatedPlusBiduality j X).functor.CommShift ℤ := actualNormalizedPlusCommShift j X
local instance signedAssemblyNegTriangulated (j : ℕ) (X : TestSpace) :
    (actualNegatedPlusBiduality j X).functor.IsTriangulated := actualNormalizedPlusBiduality_isTriangulated j X
local instance signedAssemblyNegReflexive (j : ℕ) (X : TestSpace) :
    (actualNegatedPlusBiduality j X).reflexive.IsTriangulated := by
  change (negatedBiduality (actualNormalizedPlusBiduality j X)).reflexive.IsTriangulated
  rw [negatedBiduality_reflexive_eq]
  exact actualNormalizedPlusBiduality_reflexive_isTriangulated j X

/-- The actual open packet under this explicit uniform evaluation sign. -/
abbrev actualNegatedPlusOpen (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :=
  (actualNormalizedPlusOpen j X U i hi).negate

/-- The same actual proper packet under this explicit uniform sign. -/
abbrev actualNegatedPlusProper (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :=
  (actualNormalizedPlusProper j X Y f hf).negate

local instance signedAssemblyWholeFullAdditive (j : ℕ) :
    (actualNormalizedBoundedDerivedBiduality j
      (TestSpace.euclideanOpen (2 * j + 3) ⊤)).functor.Additive :=
  actualNormalizedBoundedDerivedBiduality_additive j _

variable (j : ℕ)
    (hBounded : ∀ (X : TestSpace) (A : TestCategory X.top), ∃ a b : ℤ, ∀ r : ℤ,
      r < a ∨ b < r → IsZero (cohomologySheaf X.top A.obj r))
    (hBall : ∀ n : ℕ, (actualNormalizedBoundedDerivedBiduality j (TestSpace.closedBall n)).reflexive
      (actualBoundedRealConstant (TestSpace.closedBall n)))

include hBounded hBall in
set_option maxHeartbeats 1500000 in
/-- The explicit alternate evaluation sign supplies the same complete local
family from actual ball reflexivity and its symmetric whole-space constant line. -/
theorem actualLocalTheory_of_ballReflexivity_and_negatedWholeLine
    (hWhole : ∃ A : (negatedBiduality (actualNormalizedBoundedDerivedBiduality j
        (TestSpace.euclideanOpen (2 * j + 3) ⊤))).Form,
      Nonempty ((boundedFullToAmbient (TestSpace.euclideanOpen (2 * j + 3) ⊤).top).obj A.obj ≅
        realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) ⊤).top)) :
    ∃ L : ∀ X : TestSpace, LocalCategoryData X, Nonempty (LocalTheory j L) := by
  let B := fun X => boundedLocalCategory X (hBounded X)
  let D := fun X => actualNegatedPlusBiduality j X
  letI : ∀ X : TestSpace, (D X).functor.Additive :=
    fun X => actualNormalizedPlusBiduality_additive j X
  letI : ∀ X : TestSpace, (D X).functor.CommShift ℤ :=
    fun X => actualNormalizedPlusCommShift j X
  letI : ∀ X : TestSpace, (D X).functor.IsTriangulated :=
    fun X => actualNormalizedPlusBiduality_isTriangulated j X
  letI : ∀ X : TestSpace, (D X).reflexive.IsTriangulated :=
    fun X => signedAssemblyNegReflexive j X
  letI : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
      (actualNegatedPlusOpen j X U i hi).functor.Additive :=
    fun X U i hi => actualNormalizedPlusOpen_additive j X U i hi
  letI : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
      (actualNegatedPlusOpen j X U i hi).functor.CommShift ℤ :=
    fun X U i hi => actualNormalizedPlusOpenCommShift j X U i hi
  letI : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
      (actualNegatedPlusOpen j X U i hi).functor.IsTriangulated :=
    fun X U i hi => actualNormalizedPlusOpen_isTriangulated j X U i hi
  letI : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
      NatTrans.CommShift (actualNegatedPlusOpen j X U i hi).comparison.hom ℤ :=
    fun X U i hi => actualNormalizedPlusOpen_comparison_commShift j X U i hi
  letI : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
      (actualNegatedPlusProper j X Y f hf).functor.Additive :=
    fun X Y f hf => actualNormalizedPlusProper_additive j X Y f hf
  letI : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
      (actualNegatedPlusProper j X Y f hf).functor.CommShift ℤ :=
    fun X Y f hf => actualNormalizedPlusProperCommShift j X Y f hf
  letI : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
      (actualNegatedPlusProper j X Y f hf).functor.IsTriangulated :=
    fun X Y f hf => actualNormalizedPlusProper_isTriangulated j X Y f hf
  letI : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
      NatTrans.CommShift (actualNegatedPlusProper j X Y f hf).comparison.hom ℤ :=
    fun X Y f hf => actualNormalizedPlusProper_comparison_commShift j X Y f hf
  have hTest (X : TestSpace) (A : TestCategory X.top) :
      (D X).reflexive ((coreToLocal (B X)).obj A) :=
    (negatedBiduality_reflexive_iff (actualNormalizedPlusBiduality j X) _).mpr
      (actualNormalizedLocal_testReflexive j hBounded hBall X A)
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
      fun V => inferInstanceAs ((actualNegatedPlusBiduality j _).reflexive.IsStableUnderShift ℤ)
    apply euclideanConstantLines_of_whole (2 * j + 3)
      (fun V => B (TestSpace.euclideanOpen (2 * j + 3) V))
      (fun V => D (TestSpace.euclideanOpen (2 * j + 3) V))
      (fun V => ambientOpenRestriction _ _ (euclideanOpenToWhole (2 * j + 3) V)
        (euclideanOpenToWhole_isOpenEmbedding (2 * j + 3) V))
      (fun V => actualNegatedPlusOpen j _ _ (euclideanOpenToWhole (2 * j + 3) V)
        (euclideanOpenToWhole_isOpenEmbedding (2 * j + 3) V))
      (fun V => actualNormalizedPlusOpenUnderlying j _ _ (euclideanOpenToWhole (2 * j + 3) V)
        (euclideanOpenToWhole_isOpenEmbedding (2 * j + 3) V)) ?_ U
    obtain ⟨A, e⟩ := hWhole
    exact ⟨boundedPlusNegatedForm _ _ A, e⟩
  refine ⟨fun X => reflexiveLocalCategory (B X) (D X) (hTest X), ?_⟩
  exact localTheoryOfRawOperations j B D hTest
    (fun X => negatedBiduality_evaluation_commShift (actualNormalizedPlusBiduality j X)
      (actualNormalizedPlusBiduality_evaluation_commShift j X))
    (actualNormalizedPlusBiduality_map_smul j)
    ambientOpenRestriction (actualNegatedPlusOpen j) (actualNormalizedPlusOpenUnderlying j)
    (actualNormalizedPlusOpen_map_smul j)
    (fun X hi => ⟨(negatedIdentityComparison (actualNormalizedPlusOpenIdentity j X hi)).native⟩)
    (fun X U V i k hi hk hik => ⟨(negatedCompositionCompatibleIso
      (actualNormalizedPlusOpen j X U i hi) (actualNormalizedPlusOpen j U V k hk)
      (actualNormalizedPlusOpen j X V (i.comp k) hik)
      (actualNormalizedPlusOpenComposition j X U V i k hi hk hik)).native⟩)
    (actualNegatedPlusProper j) (actualNormalizedPlusProperUnderlying j)
    (actualNormalizedPlusProper_map_smul j)
    (fun X hi => ⟨(negatedIdentityComparison (actualNormalizedPlusProperIdentity j X hi)).native⟩)
    (fun X Y Z f g hf hg hgf => ⟨(negatedCompositionCompatibleIso
      (actualNormalizedPlusProper j X Y f hf) (actualNormalizedPlusProper j Y Z g hg)
      (actualNormalizedPlusProper j X Z (g.comp f) hgf)
      (actualNormalizedPlusProperComposition j X Y Z f g hf hg hgf)).native⟩)
    (fun X Y U V f g i k hf hg hi hk sq =>
      ⟨(negatedSquareCompatibleIso
        (actualNormalizedPlusProper j X Y f hf) (actualNormalizedPlusOpen j Y V k hk)
        (actualNormalizedPlusOpen j X U i hi) (actualNormalizedPlusProper j U V g hg)
        (actualNormalizedPlusOpenProperBaseChange j X Y U V f g i k hf hg hi hk sq)).native⟩)
    hLine


/-- The literal bounded constant has only scalar endomorphisms on a preconnected space. -/
theorem actualBoundedRealConstant_end_scalar (X : TestSpace) [PreconnectedSpace X.top]
    (f : actualBoundedRealConstant X ⟶ actualBoundedRealConstant X) :
    ∃ r : ℝ, f = r • 𝟙 (actualBoundedRealConstant X) := by
  let f' : realConstantComplex X.top ⟶ realConstantComplex X.top := ObjectProperty.homMk f.hom
  obtain ⟨r, hr⟩ := Submission.Obl.hs304_verdier_sphere_line.realConstantComplex_endo_eq_smul X.top f'
  refine ⟨r, ?_⟩
  apply ObjectProperty.hom_ext
  exact congrArg (fun g => g.hom) hr

include hBounded hBall in
set_option maxHeartbeats 1500000 in
/-- The actual self-dual whole Euclidean constant is sufficient: weak coherence
chooses one explicit uniform evaluation sign, and all actual operations retain
that choice throughout the resulting local theory. -/
theorem actualLocalTheory_of_ballReflexivity_and_wholeSelfDual
    (hSelf : actualBoundedRealConstant (TestSpace.euclideanOpen (2 * j + 3) ⊤) ≅
      (actualNormalizedBoundedDerivedBiduality j (TestSpace.euclideanOpen (2 * j + 3) ⊤)).obj
        (actualBoundedRealConstant (TestSpace.euclideanOpen (2 * j + 3) ⊤))) :
    ∃ L : ∀ X : TestSpace, LocalCategoryData X, Nonempty (LocalTheory j L) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) ⊤
  letI : PreconnectedSpace X.top := by
    change PreconnectedSpace ↥(Set.univ : Set (EuclideanSpace ℝ (Fin (2 * j + 3))))
    exact Subtype.preconnectedSpace isPreconnected_univ
  have h := selfdual_scalarLine_form_up_to_sign (actualNormalizedBoundedDerivedBiduality j X) ℝ
    (fun {_ _} r f => actualNormalizedBoundedDerivedBiduality_map_smul j X r f)
    (actualBoundedRealConstant X) hSelf (actualBoundedRealConstant_end_scalar X)
  rcases h with ⟨A, hA⟩ | ⟨A, hA⟩
  · apply actualLocalTheory_of_ballReflexivity_and_wholeLine j hBounded hBall
    refine ⟨A, ?_⟩
    rw [hA]
    exact ⟨Iso.refl _⟩
  · apply actualLocalTheory_of_ballReflexivity_and_negatedWholeLine j hBounded hBall
    refine ⟨A, ?_⟩
    rw [hA]
    exact ⟨Iso.refl _⟩

end
end Submission.Obl.hs304_local_verdier_theory_exists
