-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/PostPushNormalization.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.PostPushScalar
import Submission.Obl.hs304_concrete_character_measures.Descent.ChartNativeScalar
import Submission.Lib.HS304PointWitt.PointCoefficients

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304DualityComparisons Submission.Lib.HS304DualityComponents
open Submission.Obl.hs304_compact_character_class_covariance

noncomputable section

local instance postPushNormalizationDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance postPushNormalizationCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance normalizationSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance normalizationAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance normalizationHomologyLinear (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf X) q
  change (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (RealSheaf X) q).Linear ℝ
  infer_instance

/-- A scalar cohomology map on an actual single is already that scalar
as a derived morphism. This statement is restricted to a pure object. -/
theorem ambientEnd_eq_scalar_of_single {X : TopCat.{0}} (A : Ambient X)
    (q : ℤ) (V : RealSheaf X)
    (e : A ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj V)
    (u : End A) (c : ℝ)
    (hc : (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map u = c • 𝟙 _) :
    u = c • 𝟙 A := by
  let e₀ := (DerivedCategory.Plus.ι).mapIso e
  letI : A.obj.IsGE q := DerivedCategory.TStructure.t.isGE_of_iso e₀.symm q
  letI : A.obj.IsLE q := DerivedCategory.TStructure.t.isLE_of_iso e₀.symm q
  apply ObjectProperty.hom_ext
  apply (Submission.Lib.HS304PointWitt.homology_map_bijective_of_pure A.obj A.obj q).1
  change (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map u =
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map (c • 𝟙 A)
  rw [(DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map_smul,
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map_id]
  exact hc

/-- The point probe makes the degreewise scalar of a native comparison
an exact scalar component, before any further outgoing direct image. -/
theorem nativePush_pointProbe_end_eq_scalar {j : ℕ} (T : Geometry j)
    (X W : TestSpace) (k : C(X.top, W.top)) (q : ℤ) (x : X.top)
    (δ : (T.push X W k).functor ⟶ (T.push X W k).functor) (c : ℝ)
    (hc : (DerivedCategory.Plus.homologyFunctor (RealSheaf W.top) q).map
      ((testInclusion W.top).map (δ.app (pointProbe T X q x))) = c • 𝟙 _) :
    (testInclusion W.top).map (δ.app (pointProbe T X q x)) = c • 𝟙 _ := by
  let B := pointProbe T X q x
  let e := (T.underlyingPush X W k).app B ≪≫ pointProbePushIso T X W k q x
  exact ambientEnd_eq_scalar_of_single _ q _ e _ c hc

/-- The same scalar works before and after an arbitrary outgoing push.
Point probes identify the two scalars; exactness of that outgoing push
on arbitrary objects is not required. -/
theorem postPush_homology_scalar_of_original_scalar {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (W Y : TestSpace) (k : C(U, W.top)) (f : C(W.top, Y.top)) (q : ℤ)
    (δ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor) (c : ℝ)
    (hc : ∀ B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf W.top) q).map
        ((testInclusion W.top).map (δ.app B)) = c • 𝟙 _) :
    ∀ B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
        ((derivedPush (TopCat.ofHom f)).map ((testInclusion W.top).map (δ.app B))) =
        c • 𝟙 _ := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let F := derivedPush (TopCat.ofHom f)
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q
  letI := Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear (TopCat.ofHom f)
  obtain ⟨d, hd⟩ := postPush_naturalEnd_homology_scalar T U hU W Y k f q δ
  obtain ⟨z, hz⟩ := hU.nonempty
  let x : U := ⟨z, hz⟩
  let B := pointProbe T X q x
  have hb := nativePush_pointProbe_end_eq_scalar T X W k q x δ c (hc B)
  have hbc : H.map (F.map ((testInclusion W.top).map (δ.app B))) = c • 𝟙 _ := by
    rw [hb, F.map_smul, F.map_id, H.map_smul, H.map_id]
  have hn : ¬ IsZero (H.obj (F.obj ((T.push X W k).functor.obj B).obj)) := by
    let e := F.mapIso ((T.underlyingPush X W k).app B) ≪≫
      (derivedPushforwardCompIso ℝ (TopCat.ofHom k) (TopCat.ofHom f)).symm.app B.obj
    intro h
    exact pointProbeCohomology_not_isZero T X Y (f.comp k) q x
      (h.of_iso (H.mapIso e).symm)
  have hdc : d = c := end_scalar_unique hn (hd B) hbc
  subst d
  exact hd

/-- Transfer the identified scalar through the specified native outgoing
push, keeping its actual underlying comparison. -/
theorem postNativePush_homology_scalar_of_original_scalar {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (W Y : TestSpace) (k : C(U, W.top)) (f : C(W.top, Y.top)) (q : ℤ)
    (δ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor) (c : ℝ)
    (hc : ∀ B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf W.top) q).map
        ((testInclusion W.top).map (δ.app B)) = c • 𝟙 _) :
    ∀ B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
        ((testInclusion Y.top).map ((T.push W Y f).functor.map (δ.app B))) = c • 𝟙 _ := by
  have h := postPush_homology_scalar_of_original_scalar T U hU W Y k f q δ c hc
  intro B
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q
  let e := (T.underlyingPush W Y f).app
    ((T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor.obj B)
  have hn := (T.underlyingPush W Y f).hom.naturality (δ.app B)
  have he : e.inv ≫ (testInclusion Y.top).map ((T.push W Y f).functor.map (δ.app B)) ≫
      e.hom = (derivedPush (TopCat.ofHom f)).map ((testInclusion W.top).map (δ.app B)) := by
    change (testInclusion Y.top).map ((T.push W Y f).functor.map (δ.app B)) ≫ e.hom =
      e.hom ≫ (derivedPush (TopCat.ofHom f)).map ((testInclusion W.top).map (δ.app B)) at hn
    rw [hn, Iso.inv_hom_id_assoc]
  exact homology_map_scalar_of_conjugate H e _ c (by rw [he]; exact h B)

/-- One pair of scalars controls a global defect and its ACTUAL dual
both before and after every native outgoing push. The scalars may depend
on the degree, but neither depends on the outgoing space or map. -/
theorem nativeChart_defect_scalars_independent_of_outgoing {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (W : TestSpace) (k : C(U, W.top)) (q : ℤ)
    (δ : (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) U) W k).functor) :
    ∃ c d : ℝ,
      (∀ B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top,
        (DerivedCategory.Plus.homologyFunctor (RealSheaf W.top) q).map
          ((testInclusion W.top).map (δ.app B)) = c • 𝟙 _) ∧
      (∀ B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top,
        (DerivedCategory.Plus.homologyFunctor (RealSheaf W.top) q).map
          ((testInclusion W.top).map ((T.duality W).map (δ.app B))) = d • 𝟙 _) ∧
      ∀ (Y : TestSpace) (f : C(W.top, Y.top))
        (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top),
        (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
            ((testInclusion Y.top).map ((T.push W Y f).functor.map (δ.app B))) = c • 𝟙 _ ∧
        (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
            ((testInclusion Y.top).map
              ((T.duality Y).map ((T.push W Y f).functor.map (δ.app B)))) = d • 𝟙 _ := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let P := T.push X W k
  let H := testInclusion W.top ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf W.top) q
  obtain ⟨c, hc⟩ := connectedChart_nativePush_homology_scalar T U hU W k δ q
  obtain ⟨d, hd⟩ := connectedChart_nativePush_homology_scalar T U hU W k
    (dualityNatEnd P δ) q
  refine ⟨c, d, hc, ?_, ?_⟩
  · intro B
    let e := P.compare B
    apply (cancel_epi (H.mapIso e).hom).mp
    change H.map e.hom ≫ H.map ((T.duality W).map (δ.app B)) = H.map e.hom ≫ (d • 𝟙 _)
    rw [← H.map_comp, ← dualityNatEnd_app_compare P δ B, H.map_comp]
    erw [hd ((T.duality X).obj B)]
    change (d • 𝟙 _) ≫ H.map e.hom = H.map e.hom ≫ (d • 𝟙 _)
    erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  · intro Y f B
    refine ⟨postNativePush_homology_scalar_of_original_scalar T U hU W Y k f q δ c hc B, ?_⟩
    exact map_dualityNatEnd_dual_scalar P (T.push W Y f)
      (testInclusion Y.top ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q)
      δ B d
      (postNativePush_homology_scalar_of_original_scalar T U hU W Y k f q
        (dualityNatEnd P δ) d hd _)

end
end Submission.hs304_concrete_character_measures.Descent
