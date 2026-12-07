-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeAdjointScalar.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
-- Adapted from this LOT tree, o239/x1230, commit 60a75db4,
-- Submission/Obl/hs304_native_orbit_generator_isometry/NativeAdjointScalar.lean.
import Submission.Obl.hs304_concrete_character_measures.Descent.AdjointNaturalEnd
import Submission.Obl.hs304_concrete_character_measures.Descent.SpherePushScalars
import Submission.Lib.HS304CharacterGeometry.Model

/-! The adjoint of a global comparison is scalar on actual native
cohomology, just as the original comparison is. This controls the dual
argument of a pairing; it does not identify derived ghosts with zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance nativeAdjointChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance nativeAdjointCoreTriangulated (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance nativeAdjointLocalTriangulated {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeAdjointSheafLinear (Z : TopCat.{0}) : Linear ℝ (RealSheaf Z) :=
  realSheafLinear Z
local instance nativeAdjointHomologyLinear (Z : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf Z) q).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf Z) q
  change (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (RealSheaf Z) q).Linear ℝ
  infer_instance

variable {j : ℕ} (T : Geometry j)

/-- The specified core inclusion followed by the specified puncturing. -/
def restrictedCoreFunctor (X : TestSpace) (b : X.top) :
    DualityFunctor (T.duality X) (T.localTheory.duality (puncture X b)) :=
  (T.inclusionDuality X).toDualityFunctor.comp
    (T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
      (punctureInclusion_open X b)).toDualityFunctor

/-- Its actual ambient comparison, natural on every core object. -/
def restrictedCoreUnderlyingIso (X : TestSpace) (b : X.top) :
    (restrictedCoreFunctor T X b).functor ⋙ localInclusion (T.localData (puncture X b)) ≅
      testInclusion X.top ⋙ restriction T X b :=
  Functor.isoWhiskerLeft (T.inclusionDuality X).functor
      (T.localTheory.restrictionUnderlying X (puncture X b) (punctureInclusion X b)
        (punctureInclusion_open X b)) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (T.inclusionUnderlying X) (localInclusion (T.localData X)))
      (restriction T X b)

/-- A natural endomorphism of the actual native sphere push becomes
one real scalar in every degree after the specified local restriction. -/
theorem restrictedPushNatEnd_homology_scalar (X : TestSpace) (b : X.top)
    (f : C((TestSpace.sphere (2 * j + 3)).top, X.top))
    (ω : (T.push _ X f).functor ⟶ (T.push _ X f).functor) (q : ℤ) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.sphere (2 * j + 3)).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q).map
        ((localInclusion (T.localData (puncture X b))).map
          ((restrictedCoreFunctor T X b).functor.map (ω.app A))) = c • 𝟙 _ := by
  let S := TestSpace.sphere (2 * j + 3)
  let P := T.push S X f
  let R := restriction T X b
  let H := restrictedCoreFunctor T X b
  let J := localInclusion (T.localData (puncture X b))
  let K := DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q
  let e := T.underlyingPush S X f
  let δ := e.inv ≫ Functor.whiskerRight ω (testInclusion X.top) ≫ e.hom
  obtain ⟨c, hc⟩ := restrictedSpherePush_homology_scalar T X b f δ q
  refine ⟨c, ?_⟩
  intro A
  let a := (restrictedCoreUnderlyingIso T X b).app (P.functor.obj A)
  let v := R.mapIso (e.app A)
  have hd : (testInclusion X.top).map (ω.app A) ≫ (e.app A).hom =
      (e.app A).hom ≫ δ.app A := by
    change (testInclusion X.top).map (ω.app A) ≫ (e.app A).hom =
      (e.app A).hom ≫ ((e.app A).inv ≫
        (testInclusion X.top).map (ω.app A) ≫ (e.app A).hom)
    simp only [Iso.hom_inv_id_assoc]
  have hn : J.map (H.functor.map (ω.app A)) ≫ (a ≪≫ v).hom =
      (a ≪≫ v).hom ≫ R.map (δ.app A) := by
    have ha := (restrictedCoreUnderlyingIso T X b).hom.naturality (ω.app A)
    change J.map (H.functor.map (ω.app A)) ≫ a.hom =
      a.hom ≫ R.map ((testInclusion X.top).map (ω.app A)) at ha
    simp only [Iso.trans_hom, ← Category.assoc, ha]
    change (a.hom ≫ R.map ((testInclusion X.top).map (ω.app A))) ≫
      R.map (e.app A).hom = _
    rw [Category.assoc, ← R.map_comp, hd, R.map_comp]
    simp only [v, Functor.mapIso_hom, Category.assoc]
  apply (cancel_mono (K.mapIso (a ≪≫ v)).hom).1
  change K.map (J.map (H.functor.map (ω.app A))) ≫ K.map (a ≪≫ v).hom =
    (c • 𝟙 _) ≫ K.map (a ≪≫ v).hom
  rw [← K.map_comp, hn, K.map_comp, hc A]
  rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- The preceding scalar theorem also applies to the FORM ADJOINT of
the same native component, without assuming duality preserves ghosts. -/
theorem restrictedPushNatEnd_adjoint_homology_scalar (X : TestSpace) (b : X.top)
    (f : C((TestSpace.sphere (2 * j + 3)).top, X.top))
    (ω : (T.push _ X f).functor ⟶ (T.push _ X f).functor)
    (A : (T.duality (TestSpace.sphere (2 * j + 3))).Form) (q : ℤ) :
    let B := (restrictedCoreFunctor T X b).mapForm ((T.push _ X f).mapForm A)
    let u := (restrictedCoreFunctor T X b).functor.map (ω.app A.obj)
    ∃ c : ℝ,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q).map
        ((localInclusion (T.localData (puncture X b))).map
          (B.pairing.hom ≫ (T.localTheory.duality (puncture X b)).map u ≫
            B.pairing.inv)) = c • 𝟙 _ := by
  let P := T.push _ X f
  let H := restrictedCoreFunctor T X b
  obtain ⟨c, hc⟩ := restrictedPushNatEnd_homology_scalar T X b f
    (dualityNatEnd P ω) q
  refine ⟨c, ?_⟩
  rw [← mapForm_adjoint H (P.mapForm A) (ω.app A.obj),
    ← dualityNatEnd_app_eq_adjoint P ω A]
  exact hc A.obj

end
end Submission.hs304_concrete_character_measures.Descent
