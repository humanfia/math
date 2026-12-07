-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/RestrictedCompositionMetric.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeChartPositiveMetric

/-! The incoming canonical composition comparison contributes one nonzero
cohomological factor on every pairing block from a connected chart. The
factor is chosen before puncturing, so it remains nonzero even when the
punctured target has no nonzero probes. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_character_class_covariance
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance restrictedCompositionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance restrictedCompositionCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance restrictedCompositionLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance restrictedCompositionSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X

namespace RestrictedComposition

variable {j : ℕ} (T : Geometry j)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (Y Z : TestSpace) (a : C(U, Y.top)) (b : C(Y.top, Z.top)) (omitted : Z.top)

/-- The two pushes followed by the prescribed native puncturing. -/
def iterated :
    DualityFunctor (T.duality (TestSpace.euclideanOpen (2 * j + 3) U))
      (T.localTheory.duality (puncture Z omitted)) :=
  ((T.push (TestSpace.euclideanOpen (2 * j + 3) U) Y a).comp (T.push Y Z b)).comp
    (restrictedCoreFunctor T Z omitted)

/-- The total push followed by that same native puncturing. -/
def total :
    DualityFunctor (T.duality (TestSpace.euclideanOpen (2 * j + 3) U))
      (T.localTheory.duality (puncture Z omitted)) :=
  (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Z (b.comp a)).comp
    (restrictedCoreFunctor T Z omitted)

/-- The literal canonical composition, followed by native restriction. -/
def comparison :
    (iterated T U Y Z a b omitted).functor ≅ (total T U Y Z a b omitted).functor :=
  isoWhiskerRight
    (nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b)
    (restrictedCoreFunctor T Z omitted).functor

/-- The compatible comparison is selected globally, then restricted. -/
def compatibleComparison :
    DualityFunctor.CompatibleIso (iterated T U Y Z a b omitted)
      (total T U Y Z a b omitted) :=
  Submission.Obl.hs304_open_core_image_duality.comparisonPostcompose
    (Submission.Obl.hs304_compactification_image_descent.CompatibleIso.ofCompositionComparison
      (Classical.choice (T.compositionComparison
        (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b)))
    (restrictedCoreFunctor T Z omitted)

/-- Its block defect is the actual restriction of the global canonical
composition defect; it does not come from a regional choice. -/
theorem blockDefect_component (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    ((GlobalPairingBlocks.blockDefect (iterated T U Y Z a b omitted)
      (total T U Y Z a b omitted) (comparison T U Y Z a b omitted)
      (compatibleComparison T U Y Z a b omitted)).app B).hom =
    (restrictedCoreFunctor T Z omitted).functor.map
      ((((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b).symm ≪≫
        (Classical.choice (T.compositionComparison
          (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b)).iso).app B).hom) := by
  change (restrictedCoreFunctor T Z omitted).functor.map
      ((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b).app B).inv ≫
      (restrictedCoreFunctor T Z omitted).functor.map
        (((Classical.choice (T.compositionComparison
          (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b)).iso).app B).hom =
    (restrictedCoreFunctor T Z omitted).functor.map
      (((nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b).app B).inv ≫
        (((Classical.choice (T.compositionComparison
          (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b)).iso).app B).hom)
  exact ((restrictedCoreFunctor T Z omitted).functor.map_comp _ _).symm

/-- The SAME nonzero factor works on all off-diagonal source pairings.
It is allowed to have either sign and can therefore be cancelled from
before/after block comparisons without an extra positivity hypothesis. -/
theorem pairing_homology_factor
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3))))) (q : ℤ) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ (B C : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top)
      (p : B ⟶ (T.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj C),
      (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture Z omitted).top) q).map
        ((localInclusion (T.localData (puncture Z omitted))).map
          (GlobalPairingBlocks.transportedBlock (iterated T U Y Z a b omitted)
            (total T U Y Z a b omitted) (comparison T U Y Z a b omitted) p)) =
      k • (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture Z omitted).top) q).map
        ((localInclusion (T.localData (puncture Z omitted))).map
          ((total T U Y Z a b omitted).functor.map p ≫
            ((total T U Y Z a b omitted).compare C).hom)) := by
  let κ := Classical.choice (T.compositionComparison
    (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b)
  let ν := nativeCompositionIso T (TestSpace.euclideanOpen (2 * j + 3) U) Y Z a b
  let δ := ν.symm ≪≫ κ.iso
  obtain ⟨c, d, hpair, -⟩ := CompositionNormSign.chart_scalarPair T U hU Z (b.comp a) q δ.hom
  have hne := CompositionNormSign.chart_scalarPair_ne_zero T U hU Z (b.comp a) q δ hpair
  have hres := restrictedCore_scalarPair T Z omitted q
    (T.push (TestSpace.euclideanOpen (2 * j + 3) U) Z (b.comp a)).functor δ.hom c d hpair
  refine ⟨c * d, mul_ne_zero hne.1 hne.2, ?_⟩
  intro B C p
  let H := localInclusion (T.localData (puncture Z omitted)) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture Z omitted).top) q
  apply GlobalPairingBlocks.map_transportedBlock_eq_smul
    (iterated T U Y Z a b omitted) (total T U Y Z a b omitted) H
      (comparison T U Y Z a b omitted) (compatibleComparison T U Y Z a b omitted) p c d
  · erw [blockDefect_component]
    exact hres.1 B
  · erw [blockDefect_component]
    exact hres.2 C

end RestrictedComposition
end
end Submission.hs304_concrete_character_measures.Descent
