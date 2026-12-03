-- Adapted from this LOT tree, o247/x1187, commit 2a791557,
-- Submission/Obl/hs304_punctured_square_deck_isometry/SquarePlane.lean.
-- Adapted from this LOT tree, o239/x1000, 0237a98d,
-- Submission/Obl/hs304_native_orbit_generator_isometry/SquarePlane.lean.
import Submission.Obl.hs304_connected_open_square_plane_transport.RestrictedPlane

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_connected_open_square_plane_transport

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_local_orientation_underlying_normalization
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

local instance squarePlaneDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance squarePlaneAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance squarePlaneLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j)
  (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
  (i : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
    (TestSpace.sphere (2 * j + 3)).top)) (hi : Topology.IsOpenEmbedding i)

/-- The two-axis coefficient frame of the literal restricted sphere plane. -/
def openPlaneCoefficientIso :
    (localInclusion (T.localData (TestSpace.euclideanOpen (2 * j + 3) U))).obj
      (openPlane T U i hi).obj ≅
    Chart.coefficient (TestSpace.euclideanOpen (2 * j + 3) U).top :=
  (localInclusion (T.localData (TestSpace.euclideanOpen (2 * j + 3) U))).mapIso
      (openPlaneDoubleIsometry T U i hi).iso ≪≫
    localPlaneCoefficientIso (T.localData (TestSpace.euclideanOpen (2 * j + 3) U))
      (openOrientation T U i hi).obj (openOrientationConstantIso T U i hi)

/-- A square homeomorphism of a connected chart preserves the exact
restricted sphere plane, using the constant-line coefficient frame. -/
def openPlaneSquareIsometry (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (r : U ≃ₜ U) :
    let X := TestSpace.euclideanOpen (2 * j + 3) U
    let g := r.trans r
    ((T.localTheory.proper X X (g : C(U, U)) g.isProperMap).toDualityFunctor.mapForm
      (openPlane T U i hi)).Isometry (openPlane T U i hi) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let g := r.trans r
  let P := (T.localTheory.proper X X (g : C(U, U)) g.isProperMap).toDualityFunctor
  let a := openOrientation T U i hi
  let e := openOrientationConstantIso T U i hi
  let d : (P.mapForm (Form.orthSum a a)).Isometry (Form.orthSum a a) :=
    ⟨doubleConstantTransport T.localTheory (X := X) g a.obj e,
      doubleConstantTransport_preserves T.localTheory (X := X) g a e
        (square_constantTransport_preserves T.localTheory T.orientationTransport U hU r
          g.isProperMap a e)⟩
  let w := openPlaneDoubleIsometry T U i hi
  exact Form.Isometry.trans (nativeMapIsometry P w)
    (Form.Isometry.trans d (Form.Isometry.symm w))

set_option maxHeartbeats 1000000 in
/-- The square isometry satisfies the literal coefficient-one equation
in the two-axis frame of the restricted orientation line. -/
theorem openPlaneSquareIsometry_underlying
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3))))) (r : U ≃ₜ U) :
    let X := TestSpace.euclideanOpen (2 * j + 3) U
    let g := r.trans r
    let J := localInclusion (T.localData X)
    J.map (openPlaneSquareIsometry T U i hi hU r).iso.hom ≫
        (openPlaneCoefficientIso T U i hi).hom ≫
        HS304TestTopology.canonicalConstantDerivedPush ℝ
          HS304SheafCharacters.realComplexPlaneModule (TopCat.ofHom (g : C(U, U))) =
      ((T.localTheory.properUnderlying X X (g : C(U, U)) g.isProperMap).app
        (openPlane T U i hi).obj).hom ≫
        (derivedPush (TopCat.ofHom (g : C(U, U)))).map
          (openPlaneCoefficientIso T U i hi).hom := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let g := r.trans r
  let P := T.localTheory.proper X X (g : C(U, U)) g.isProperMap
  let J := localInclusion (T.localData X)
  let R := derivedPush (TopCat.ofHom (g : C(U, U)))
  let η := T.localTheory.properUnderlying X X (g : C(U, U)) g.isProperMap
  let a := openOrientation T U i hi
  let e := openOrientationConstantIso T U i hi
  let d := doubleConstantTransport T.localTheory (X := X) g a.obj e
  let w := (openPlaneDoubleIsometry T U i hi).iso
  let q := localPlaneCoefficientIso (T.localData X) a.obj e
  let c := HS304TestTopology.canonicalConstantDerivedPush ℝ
    HS304SheafCharacters.realComplexPlaneModule (TopCat.ofHom (g : C(U, U)))
  have hd := doubleConstantTransport_underlying T.localTheory (X := X) g a.obj e
  change J.map d.hom ≫ q.hom ≫ c = (η.app (a.obj ⊞ a.obj)).hom ≫ R.map q.hom at hd
  dsimp only
  dsimp only [openPlaneCoefficientIso]
  change J.map (P.functor.map w.hom ≫ d.hom ≫ w.inv) ≫
      (J.map w.hom ≫ q.hom) ≫ c =
    (η.app (openPlane T U i hi).obj).hom ≫ R.map (J.map w.hom ≫ q.hom)
  exact conjugateCoefficientSquare P.functor J R η w d.hom q.hom c hd

end
end Submission.Obl.hs304_connected_open_square_plane_transport
