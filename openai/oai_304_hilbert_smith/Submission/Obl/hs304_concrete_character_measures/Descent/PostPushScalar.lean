-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/PostPushScalar.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CompactFactorization
import Submission.Obl.hs304_compact_character_class_covariance.ExactCohomologyScalar
import Submission.Lib.HS304DualityComponents

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DualityComparisons
open Submission.Lib.HS304DualityComponents
open Submission.Obl.hs304_compact_character_class_covariance

noncomputable section

local instance postPushDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance postPushCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance postPushSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X

/-- A genuine natural endomorphism of a chart-source push stays scalar
on cohomology after ANY further outgoing direct image. The scalar is
common to every compact source object. -/
theorem postPush_naturalEnd_homology_scalar {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (W Y : TestSpace) (k : C(U, W.top)) (f : C(W.top, Y.top)) (q : ℤ)
    (δ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor) :
    ∃ c : ℝ, ∀ B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
        ((derivedPush (TopCat.ofHom f)).map ((testInclusion W.top).map (δ.app B))) =
        c • 𝟙 _ := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let e := probePushIso T X W Y k f
  let τ := Functor.whiskerRight δ (testInclusion W.top ⋙ derivedPush (TopCat.ofHom f))
  let θ := e.inv ≫ τ ≫ e.hom
  obtain ⟨c, hc⟩ := chart_naturalEnd_homology_scalar T U hU Y (f.comp k) q θ
  refine ⟨c, ?_⟩
  intro B
  exact homology_map_scalar_of_conjugate
    (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q) (e.app B)
    (τ.app B) c (hc B)

/-- The same assertion retains the actual chosen native outgoing push,
using its specified underlying comparison. -/
theorem postNativePush_naturalEnd_homology_scalar {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (W Y : TestSpace) (k : C(U, W.top)) (f : C(W.top, Y.top)) (q : ℤ)
    (δ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor) :
    ∃ c : ℝ, ∀ B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
        ((testInclusion Y.top).map ((T.push W Y f).functor.map (δ.app B))) = c • 𝟙 _ := by
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q
  obtain ⟨c, hc⟩ := postPush_naturalEnd_homology_scalar T U hU W Y k f q δ
  refine ⟨c, ?_⟩
  intro B
  let e := (T.underlyingPush W Y f).app
    ((T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor.obj B)
  have he := (T.underlyingPush W Y f).hom.naturality (δ.app B)
  have hh : e.inv ≫ (testInclusion Y.top).map ((T.push W Y f).functor.map (δ.app B)) ≫
      e.hom = (derivedPush (TopCat.ofHom f)).map ((testInclusion W.top).map (δ.app B)) := by
    change (testInclusion Y.top).map ((T.push W Y f).functor.map (δ.app B)) ≫ e.hom =
      e.hom ≫ (derivedPush (TopCat.ofHom f)).map ((testInclusion W.top).map (δ.app B)) at he
    rw [he, Iso.inv_hom_id_assoc]
  exact homology_map_scalar_of_conjugate H e _ c (by rw [hh]; exact hc B)

/-- Actual target duality of the pushed defect is scalar on all source
objects as well. The scalar comes from the global dual transpose;
no preservation of ghost maps by duality is assumed. -/
theorem postNativePush_dual_homology_scalar {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (W Y : TestSpace) (k : C(U, W.top)) (f : C(W.top, Y.top)) (q : ℤ)
    (δ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor) :
    ∃ c : ℝ, ∀ B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
        ((testInclusion Y.top).map
          ((T.duality Y).map ((T.push W Y f).functor.map (δ.app B)))) = c • 𝟙 _ := by
  let G := T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k
  let F := T.push W Y f
  let H := testInclusion Y.top ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q
  obtain ⟨c, hc⟩ := postNativePush_naturalEnd_homology_scalar T U hU W Y k f q
    (dualityNatEnd G δ)
  refine ⟨c, ?_⟩
  intro B
  exact map_dualityNatEnd_dual_scalar G F H δ B c (hc _)

end
end Submission.hs304_concrete_character_measures.Descent
