-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/IntervalDegreeCalibration.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.IntervalProbe
import Submission.Obl.hs304_concrete_character_measures.Descent.IdentityScalars
import Submission.Obl.hs304_verdier_sphere_line.ConstantNonzero

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance intervalDegreeDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance intervalDegreeCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance intervalDegreeSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance intervalDegreePushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by dsimp [derivedPush]; infer_instance

/-- Shifts of the dual embedded one-ball supply actual pure probes
whose point image has nonzero cohomology in the next degree. -/
theorem chart_degree_raising_probes {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3))))) (q : ℤ) :
    ∃ (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top)
      (V : RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top),
      Nonempty (B.obj ≅ (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top) q).obj V) ∧
      ¬ IsZero ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) (q + 1)).obj
        ((derivedPush (TopCat.ofHom (ContinuousMap.const
          (TestSpace.euclideanOpen (2 * j + 3) U).top (⟨0, rfl⟩ : TestSpace.point.top)))).obj B.obj)) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let W := TestSpace.closedBall 1
  let D := (T.duality W).obj (T.ballObject 1)
  obtain ⟨k, hk⟩ := exists_closed_oneBall_in_chart (by omega : 0 < 2 * j + 3) U hU.nonempty
  let C := (T.push W X k).functor.obj D
  obtain ⟨V, ⟨eC⟩⟩ := pushedDualOneBall_iso_single T X k hk
  let d : ℤ := 2 * j + 3
  let s : ℤ := d - 1 - q
  let B := C⟦s⟧
  let f : C(X.top, TestSpace.point.top) := ContinuousMap.const _ ⟨0, rfl⟩
  let F := derivedPush (TopCat.ofHom f)
  let eSource : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) q).obj V :=
    ((testInclusion X.top).commShiftIso s).app C ≪≫
      (shiftFunctor _ s).mapIso eC ≪≫
      ((DerivedCategory.Plus.singleFunctors (RealSheaf X.top)).shiftIso s q (d - 1)
        (by dsimp [s]; omega)).app V
  let eImage : F.obj C.obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf TestSpace.point.top) d).obj
        (realConstant TestSpace.point.top) :=
    F.mapIso ((T.underlyingPush W X k).app D) ≪≫
      (derivedPushforwardCompIso ℝ (TopCat.ofHom k) (TopCat.ofHom f)).symm.app D.obj ≪≫
      dualOneBallPointIso T
  let ePoint : F.obj B.obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf TestSpace.point.top) (q + 1)).obj
        (realConstant TestSpace.point.top) :=
    F.mapIso (((testInclusion X.top).commShiftIso s).app C) ≪≫
      (F.commShiftIso s).app C.obj ≪≫ (shiftFunctor _ s).mapIso eImage ≪≫
      ((DerivedCategory.Plus.singleFunctors (RealSheaf TestSpace.point.top)).shiftIso
        s (q + 1) d (by dsimp [s]; omega)).app _
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) (q + 1)
  let eH : H.obj (F.obj B.obj) ≅ realConstant TestSpace.point.top :=
    H.mapIso ePoint ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf TestSpace.point.top)
        (q + 1)).app _
  have hne : ¬ IsZero (H.obj (F.obj B.obj)) := by
    intro h
    exact Submission.Obl.hs304_verdier_sphere_line.realConstant_id_ne_zero
      TestSpace.point.top ⟨0, rfl⟩ ((h.of_iso eH.symm).eq_of_src _ _)
  exact ⟨B, V, ⟨eSource⟩, hne⟩

/-- Every identity-core natural endomorphism on the connected chart has
one scalar in ALL cohomological degrees and after ALL outgoing pushes.
No shift compatibility of the natural endomorphism is assumed. -/
theorem identityChart_naturalEnd_homology_scalar_all_degrees {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (τ : 𝟭 (TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top) ⟶ 𝟭 _) :
    ∃ c : ℝ,
      (∀ (q : ℤ) (A : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top),
        (DerivedCategory.Plus.homologyFunctor (RealSheaf
          (TestSpace.euclideanOpen (2 * j + 3) U).top) q).map
          ((testInclusion (TestSpace.euclideanOpen (2 * j + 3) U).top).map (τ.app A)) = c • 𝟙 _) ∧
      ∀ (q : ℤ) (Y : TestSpace) (f : C(U, Y.top))
        (A : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top),
        (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
          ((derivedPush (TopCat.ofHom f)).map
            ((testInclusion (TestSpace.euclideanOpen (2 * j + 3) U).top).map (τ.app A))) = c • 𝟙 _ :=
  identityChart_naturalEnd_constant_scalar_of_probes T U hU
    (chart_degree_raising_probes T U hU) τ

end
end Submission.hs304_concrete_character_measures.Descent
