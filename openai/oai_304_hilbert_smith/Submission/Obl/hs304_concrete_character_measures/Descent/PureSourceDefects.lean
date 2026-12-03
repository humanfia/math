-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/PureSourceDefects.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.ProperCoreComparison
import Submission.Obl.hs304_concrete_character_measures.Descent.PureSourceMaps
/-! The single-source observation is due to o254/x1309's message to x1314
at 2026-10-28 16:22 UTC. Only the source homeomorphism push is exact here;
an arbitrary subsequent outgoing push is allowed to have higher images. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_compact_character_class_covariance
open Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance pureSourceDefectsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pureSourceDefectsCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pureSourceDefectsLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance pureSourceDefectsSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance pureSourceDefectsAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance pureSourceDefectsTestLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) :=
  testLinear X
local instance pureSourceDefectsPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- A global natural endomorphism of a homeomorphism push on a connected
chart is an EXACT scalar on every actual source single in a fixed degree.
The scalar is common to all such compact core objects. -/
theorem chart_homeo_naturalEnd_single_scalar {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (g : W ≃ₜ W) (q : ℤ)
    (ω : (T.push (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).functor) :
    ∃ c : ℝ, ∀ (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (F : RealSheaf (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) W).top) q).obj F),
      ω.app B = c • 𝟙 _ := by
  let X := TestSpace.euclideanOpen (2 * j + 3) W
  let e := T.underlyingPush X X (g : C(W, W))
  let θ := e.inv ≫ Functor.whiskerRight ω (testInclusion X.top) ≫ e.hom
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q
  obtain ⟨c, hc⟩ := chart_naturalEnd_homology_scalar T W hW X
    (g : C(W, W)) q θ
  refine ⟨c, ?_⟩
  intro B F eB
  have h : H.map ((testInclusion X.top).map (ω.app B)) = c • 𝟙 _ :=
    homology_map_scalar_of_conjugate H (e.app B)
      ((testInclusion X.top).map (ω.app B)) c (hc B)
  apply (testInclusion X.top).map_injective
  change (ω.app B).hom = (c • 𝟙 _ : End _)
  exact ambient_end_eq_scalar_of_single X.top q _ _
    (nativeHomeoSingleIso T X X g q B F eB) (ω.app B).hom c h

/-- In particular, the genuine inclusion/proper comparison ratio has a
single exact scalar on all single-degree source cutoffs. -/
theorem properInclusionDefect_single_scalar {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (g : W ≃ₜ W)
    (h : DualityFunctor.CompatibleIso
      ((T.push (TestSpace.euclideanOpen (2 * j + 3) W)
          (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).comp
        (T.inclusionDuality (TestSpace.euclideanOpen (2 * j + 3) W)).toDualityFunctor)
      ((T.inclusionDuality (TestSpace.euclideanOpen (2 * j + 3) W)).toDualityFunctor.comp
        (T.localTheory.proper (TestSpace.euclideanOpen (2 * j + 3) W)
          (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))
          g.isProperMap).toDualityFunctor)) (q : ℤ) :
    ∃ c : ℝ, ∀ (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (F : RealSheaf (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) W).top) q).obj F),
      ((properInclusionDefect T
        (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W)) g.isProperMap h).app B).hom = c • 𝟙 _ :=
  chart_homeo_naturalEnd_single_scalar T W hW g q
    (properInclusionDefect T
        (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W)) g.isProperMap h).hom


end
end Submission.hs304_concrete_character_measures.Descent
