import Mathlib
import ChallengeDeps
import Submission.Lib.HS304PuncturedDeck
import Submission.Obl.hs304_connected_open_square_plane_transport.SquarePlane
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Obl.hs304_connected_open_square_plane_transport

/-!
# `Submission.hs304_connected_open_square_plane_transport`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_connected_open_square_plane_transport`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_connected_open_square_plane_transport/`
belong to this obligation.
-/

theorem Submission.hs304_connected_open_square_plane_transport : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3))))) (i : ContinuousMap W (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top) (hi : Topology.IsOpenEmbedding i) (g : Homeomorph W W) (hsq : ∃ r : Homeomorph W W, Homeomorph.trans r r = g) [CategoryTheory.IsIso (Submission.Lib.HS304CharacterGeometry.planeCoefficientMap T)] [(Submission.Lib.HS304SheafWitt.testObjects (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top).IsTriangulated] [(T.localData (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).objects.IsTriangulated] [(T.localData (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W)).objects.IsTriangulated] (A : (T.localTheory.duality (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W)).Form) (hA : A = (T.localTheory.restrict (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)) (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W) i hi).toDualityFunctor.mapForm ((T.inclusionDuality (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).toDualityFunctor.mapForm (Submission.Lib.HS304CharacterGeometry.spherePlane T))), ∃ (c : (Submission.Lib.HS304SheafWitt.localInclusion (T.localData (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W))).obj A.obj ≅ Submission.Lib.HS304CharacterGeometry.Chart.coefficient (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W).top) (e : Submission.Lib.HS304SheafWitt.Duality.Form.Isometry A ((T.localTheory.proper (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W) (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W) (g : ContinuousMap W W) (Homeomorph.isProperMap g)).toDualityFunctor.mapForm A)), CategoryTheory.CategoryStruct.comp ((Submission.Lib.HS304SheafWitt.localInclusion (T.localData (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W))).map e.iso.hom) (CategoryTheory.CategoryStruct.comp ((T.localTheory.properUnderlying (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W) (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W) (g : ContinuousMap W W) (Homeomorph.isProperMap g)).app A.obj).hom ((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom (g : ContinuousMap W W))).map c.hom)) = CategoryTheory.CategoryStruct.comp c.hom (@Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ inferInstance Submission.Lib.HS304SheafCharacters.realComplexPlaneModule (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W).top (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W).top (Submission.Lib.HS304SheafWitt.derivedChoice (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W).top) (Submission.Lib.HS304SheafWitt.derivedChoice (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) W).top) (TopCat.ofHom (g : ContinuousMap W W))) := by
  intro j T W hW i hi g hsq _ _ _ _ A hA
  subst A
  obtain ⟨r, rfl⟩ := hsq
  let c := openPlaneCoefficientIso T W i hi
  let d := openPlaneSquareIsometry T W i hi hW r
  refine ⟨c, Form.Isometry.symm d, ?_⟩
  let X := TestSpace.euclideanOpen (2 * j + 3) W
  let J := localInclusion (T.localData X)
  let R := derivedPush (TopCat.ofHom ((r.trans r) : ContinuousMap W W))
  let η := T.localTheory.properUnderlying X X
    ((r.trans r) : ContinuousMap W W) (r.trans r).isProperMap
  let k := @Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
    inferInstance Submission.Lib.HS304SheafCharacters.realComplexPlaneModule X.top X.top
    (derivedChoice X.top) (derivedChoice X.top)
    (TopCat.ofHom ((r.trans r) : ContinuousMap W W))
  have h := openPlaneSquareIsometry_underlying T W i hi hW r
  change J.map d.iso.hom ≫ c.hom ≫ k =
    (η.app (openPlane T W i hi).obj).hom ≫ R.map c.hom at h
  change J.map d.iso.inv ≫
    ((η.app (openPlane T W i hi).obj).hom ≫ R.map c.hom) = c.hom ≫ k
  rw [← h]
  simp only [← Category.assoc, ← J.map_comp, Iso.inv_hom_id,
    J.map_id, Category.id_comp]

