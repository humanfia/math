-- Adapted from this LOT tree, o247/x1187, commit 2a791557,
-- Submission/Obl/hs304_punctured_square_deck_isometry/RestrictedPlane.lean.
-- Adapted from this LOT tree, o239/x1000, 0237a98d,
-- Submission/Obl/hs304_native_orbit_generator_isometry/RestrictedPlane.lean.
import Submission.Obl.hs304_connected_open_square_plane_transport.DoubleConstant
import Submission.Obl.hs304_regular_local_witt_signature.Orientation
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_connected_open_square_plane_transport

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Lib.HS304SemialgebraicWitt

noncomputable section

local instance planeDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance planeTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance planeLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- A coefficient square is unchanged by transporting its source
presentation through an isomorphism and a natural underlying comparison. -/
theorem conjugateCoefficientSquare {CC DD : Type*} [Category* CC] [Category* DD]
    (P : CC ⥤ CC) (J : CC ⥤ DD) (R : DD ⥤ DD) (η : P ⋙ J ≅ J ⋙ R)
    {A B : CC} (w : A ≅ B) (d : P.obj B ⟶ B) {K : DD}
    (q : J.obj B ⟶ K) (c : K ⟶ R.obj K)
    (hd : J.map d ≫ q ≫ c = (η.app B).hom ≫ R.map q) :
    J.map (P.map w.hom ≫ d ≫ w.inv) ≫ (J.map w.hom ≫ q) ≫ c =
      (η.app A).hom ≫ R.map (J.map w.hom ≫ q) := by
  have hn : J.map (P.map w.hom) ≫ (η.app B).hom =
      (η.app A).hom ≫ R.map (J.map w.hom) := η.hom.naturality w.hom
  have hw : J.map w.inv ≫ J.map w.hom = 𝟙 _ := by
    rw [← J.map_comp, Iso.inv_hom_id, J.map_id]
  calc
    _ = J.map (P.map w.hom) ≫ J.map d ≫ q ≫ c := by
      simp only [J.map_comp, Category.assoc]
      rw [← Category.assoc (J.map w.inv) (J.map w.hom), hw, Category.id_comp]
    _ = (J.map (P.map w.hom) ≫ (η.app B).hom) ≫ R.map q := by
      rw [hd]; simp only [Category.assoc]
    _ = _ := by rw [hn, R.map_comp]; simp only [Category.assoc]

variable {j : ℕ} (T : Geometry j)

/-- The literal sphere orientation restricted through the given inclusion
and the given open restriction functor. -/
def openOrientation (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (i : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hi : Topology.IsOpenEmbedding i) :
    (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form :=
  (T.localTheory.restrict _ _ i hi).toDualityFunctor.mapForm
    ((T.inclusionDuality _).toDualityFunctor.mapForm T.orientation)

/-- Use the accepted constant-line frame of the restricted orientation. -/
abbrev openOrientationConstantIso
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (i : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hi : Topology.IsOpenEmbedding i) :
    (localInclusion (T.localData (TestSpace.euclideanOpen (2 * j + 3) U))).obj
      (openOrientation T U i hi).obj ≅
    realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) U).top :=
  Submission.Obl.hs304_regular_local_witt_signature.restrictedOrientationIso
    T (TestSpace.euclideanOpen (2 * j + 3) U) i hi

/-- The accepted sphere plane is literally the native orthogonal double. -/
theorem spherePlane_eq_orthSum : spherePlane T = Form.orthSum T.orientation T.orientation := rfl

/-- Restriction of the exact sphere plane through the specified local
inclusion and restriction duality functors. -/
def openPlane (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (i : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hi : Topology.IsOpenEmbedding i) :
    (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form :=
  (T.localTheory.restrict _ _ i hi).toDualityFunctor.mapForm
    ((T.inclusionDuality _).toDualityFunctor.mapForm (spherePlane T))

/-- The actual restricted plane is the orthogonal double of the actual
restricted orientation, through the two specified biproduct comparisons. -/
def openPlaneDoubleIsometry (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (i : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hi : Topology.IsOpenEmbedding i) :
    (openPlane T U i hi).Isometry
      (Form.orthSum (openOrientation T U i hi) (openOrientation T U i hi)) := by
  let I := T.inclusionDuality (TestSpace.sphere (2 * j + 3))
  let R := T.localTheory.restrict _ _ i hi
  letI := I.additive
  letI := R.additive
  unfold openPlane openOrientation
  rw [spherePlane_eq_orthSum]
  exact Form.Isometry.trans
    (nativeMapIsometry R.toDualityFunctor
      (mapOrthSumIsometry I.toDualityFunctor T.orientation T.orientation))
    (mapOrthSumIsometry R.toDualityFunctor
      (I.toDualityFunctor.mapForm T.orientation) (I.toDualityFunctor.mapForm T.orientation))

end
end Submission.Obl.hs304_connected_open_square_plane_transport
