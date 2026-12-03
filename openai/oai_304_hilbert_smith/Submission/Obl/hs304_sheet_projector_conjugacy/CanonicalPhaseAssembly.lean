import Submission.Obl.hs304_sheet_projector_conjugacy.SheetCoefficientComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheetGeometry

noncomputable section

/-- A phase square on a fixed invertible coefficient model determines the
same square before that model, through a natural comparison. -/
theorem naturalIso_phase_square_of_coefficient
    {C D : Type*} [Category* C] [Category* D] (F G : C ⥤ D) (θ : F ≅ G)
    {A B : C} (c : A ≅ B) {P Q : D} (e : P ≅ F.obj A) (f : Q ≅ G.obj A)
    (u : P ⟶ P) (v : Q ⟶ Q) (r : G.obj B ⟶ G.obj B)
    (ht : u ≫ (e.hom ≫ F.map c.hom ≫ θ.hom.app B) =
      (e.hom ≫ F.map c.hom ≫ θ.hom.app B) ≫ r)
    (hs : v ≫ (f.hom ≫ G.map c.hom) = (f.hom ≫ G.map c.hom) ≫ r) :
    u ≫ (e ≪≫ θ.app A ≪≫ f.symm).hom =
      (e ≪≫ θ.app A ≪≫ f.symm).hom ≫ v := by
  let K := f.hom ≫ G.map c.hom
  let a := e ≪≫ θ.app A ≪≫ f.symm
  let L := e.hom ≫ F.map c.hom ≫ θ.hom.app B
  have hK : a.hom ≫ K = L := by
    change (e.hom ≫ θ.hom.app A ≫ f.inv) ≫ (f.hom ≫ G.map c.hom) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (fun q => e.hom ≫ q) (θ.hom.naturality c.hom).symm
  apply (cancel_mono K).mp
  calc
    _ = u ≫ L := by rw [Category.assoc, hK]
    _ = L ≫ r := ht
    _ = a.hom ≫ (K ≫ r) := by rw [← hK, Category.assoc]
    _ = a.hom ≫ (v ≫ K) := congrArg (fun q => a.hom ≫ q) hs.symm
    _ = _ := (Category.assoc _ _ _).symm

local instance canonicalPhaseDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance canonicalPhaseCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance canonicalPhaseLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance canonicalPhaseRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    [IsIso (planeCoefficientMap T)]

/-- The source coefficient phase after actual proper direct image. -/
def sheetSourceRawPhase (u : LocallyConstant (sourceOpen C h) Circle) :=
  (derivedPush (TopCat.ofHom (sheetSourceProjection C h))).map
    ((sourceOpenLcIso (TestSpace.sphere (2 * j + 3)).top (sourceOpen C h)).hom ≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of (sourceOpen C h))) 0).map
        (sourceRealMultiplier (TopCat.of (sourceOpen C h)) u) ≫
      (sourceOpenLcIso (TestSpace.sphere (2 * j + 3)).top (sourceOpen C h)).inv)

/-- Proper-underlying naturality pushes the literal source phase square
through the natural ambient source comparison. -/
theorem sheetSourceAmbientIso_phase (u : LocallyConstant (sourceOpen C h) Circle) :
    (localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))).map
        ((sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h) u).hom) ≫
      ((sheetSourceAmbientIso T C h).hom.app (spherePlane T).obj ≫
        ((topologicalRestriction ℝ (sourceOpen C h)).rightDerivedFunctorPlus ⋙
          derivedPush (TopCat.ofHom (sheetSourceProjection C h))).map (planeCoefficientMap T)) =
      ((sheetSourceAmbientIso T C h).hom.app (spherePlane T).obj ≫
        ((topologicalRestriction ℝ (sourceOpen C h)).rightDerivedFunctorPlus ⋙
          derivedPush (TopCat.ofHom (sheetSourceProjection C h))).map (planeCoefficientMap T)) ≫
        sheetSourceRawPhase C h u := by
  let U := sourceOpen C h
  let X := TestSpace.sphere (2 * j + 3)
  let Y := puncture X (h C.infinity)
  let G := derivedPush (TopCat.ofHom (sheetSourceProjection C h))
  let τ := T.localTheory.properUnderlying (openSpace X U) Y
    (sheetSourceProjection C h) (sheetSourceProjection_proper C h)
  let k := (sourceNativeAmbientIso T U).hom.app (spherePlane T).obj ≫
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map (planeCoefficientMap T)
  have hτ := τ.hom.naturality (sourceCircleIso T U u).hom
  have hphase := sourceNativeAmbientIso_phase T U u
  have hg := congrArg G.map hphase
  simp only [CategoryTheory.Functor.map_comp] at hg
  have hc := congrArg (fun q => q ≫ G.map k) hτ
  simp only [Functor.comp_map, Category.assoc] at hc
  calc
    _ = τ.hom.app (sourceForm T U).obj ≫
        (G.map ((localInclusion (T.localData (openSpace X U))).map
          (sourceCircleIso T U u).hom) ≫ G.map k) := by
      simpa only [sheetSourceAmbientIso, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app,
        isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
        Functor.comp_map, Functor.comp_obj, sheetProperFunctor, sourceNativeRestriction,
        sourceForm, DualityFunctor.mapForm, CategoryTheory.Functor.map_comp, Category.assoc,
        k, G, τ, U, X, Y] using hc
    _ = _ := by
      simpa only [sheetSourceAmbientIso, sheetSourceRawPhase, Iso.trans_hom,
        Iso.app_hom, NatTrans.comp_app, isoWhiskerLeft_hom, isoWhiskerRight_hom,
        whiskerLeft_app, whiskerRight_app, Functor.comp_map, Functor.comp_obj,
        sheetProperFunctor, sourceNativeRestriction, sourceForm, DualityFunctor.mapForm,
        CategoryTheory.Functor.map_comp, Category.assoc, k, G, τ, U, X, Y] using
          congrArg (fun q => τ.hom.app (sourceForm T U).obj ≫ q) hg

/-- The remaining coefficient square lifts through the two natural ambient
comparisons to the exact native plane square. -/
theorem sheetCanonicalSquare_of_native_coefficients
    (u : LocallyConstant (sourceOpen C h) Circle)
    (v : (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).obj ⟶
      (spectralForm T C (TestSpace.sphere (2 * j + 3)) h).obj)
    (ht :
      let X := TestSpace.sphere (2 * j + 3)
      let U := puncturedOpen X (h C.infinity)
      let F := derivedPush (TopCat.ofHom (C.testMap X h)) ⋙
        (topologicalRestriction ℝ U).rightDerivedFunctorPlus
      let θ := composedOpenPushIso (TopCat.ofHom C.collapse) (TopCat.ofHom C.orbitMap)
        (TopCat.ofHom h) U
      let k := (sheetTargetAmbientIso T C h).hom.app (spherePlane T).obj ≫
        F.map (planeCoefficientMap T) ≫ θ.hom.app (Chart.coefficient X.top)
      (localInclusion (T.localData (puncture X (h C.infinity)))).map v ≫ k =
        k ≫ sheetSourceRawPhase C h u) :
    (localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))).map v ≫
        (sheetCanonicalAmbientComparison T C h).hom.app (spherePlane T).obj =
      (sheetCanonicalAmbientComparison T C h).hom.app (spherePlane T).obj ≫
        (localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))).map
          ((sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h) u).hom) := by
  let X := TestSpace.sphere (2 * j + 3)
  let U := puncturedOpen X (h C.infinity)
  let F := derivedPush (TopCat.ofHom (C.testMap X h)) ⋙
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus
  let G := (topologicalRestriction ℝ (sourceOpen C h)).rightDerivedFunctorPlus ⋙
    derivedPush (TopCat.ofHom (sheetSourceProjection C h))
  let θ := composedOpenPushIso (TopCat.ofHom C.collapse) (TopCat.ofHom C.orbitMap)
    (TopCat.ofHom h) U
  let J := localInclusion (T.localData (puncture X (h C.infinity)))
  have hn := naturalIso_phase_square_of_coefficient F G θ (asIso (planeCoefficientMap T))
    ((sheetTargetAmbientIso T C h).app (spherePlane T).obj)
    ((sheetSourceAmbientIso T C h).app (spherePlane T).obj)
    (J.map v) (J.map ((sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h) u).hom))
    (sheetSourceRawPhase C h u) ht (sheetSourceAmbientIso_phase T C h u)
  simpa only [sheetCanonicalAmbientComparison, Iso.trans_hom, Iso.app_hom,
    Iso.app_inv, Iso.symm_hom, NatTrans.comp_app, isoWhiskerLeft_hom,
    whiskerLeft_app, θ, J, X, U, Category.assoc] using hn

end
end Submission.Obl.hs304_sheet_projector_conjugacy
