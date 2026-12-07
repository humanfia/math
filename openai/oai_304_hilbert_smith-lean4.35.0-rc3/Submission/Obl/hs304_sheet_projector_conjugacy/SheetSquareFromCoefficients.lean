import Submission.Obl.hs304_sheet_projector_conjugacy.CanonicalPhaseAssembly
import Submission.Obl.hs304_sheet_projector_conjugacy.SheetSourceAssembly

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheetGeometry

noncomputable section

local instance squareFromCoefficientDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance squareFromCoefficientCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance squareFromCoefficientLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance squareFromCoefficientRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
    [IsIso (C.kappa T (TestSpace.sphere (2 * j + 3)) h)]
    {n : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → h y = h C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ n))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ n)) (CommGroup.primaryComponent Circle p)) (a : ZMod (p ^ n))

/-- The one original-restriction coefficient equation remaining after the
canonical collapse/orbit/test unit calculations. -/
def OriginalSheetCoefficientSquare : Prop :=
  let X := TestSpace.sphere (2 * j + 3)
  let U := puncturedOpen X (h C.infinity)
  let B := Chart.coefficient X.top
  let D := puncturedRestrictionIso T X (h C.infinity)
  let θ := composedOpenPushIso (TopCat.ofHom C.collapse) (TopCat.ofHom C.orbitMap)
    (TopCat.ofHom h) U
  let q := C.modelComparison T X h ≫
    D.hom.app ((derivedPush (TopCat.ofHom (C.testMap X h))).obj B) ≫ θ.hom.app B
  (ambientSheetIso T C X h ht hinfty β hβ χ a).hom ≫ q =
    q ≫ sheetSourceRawPhase C h (sourceSheetPhase C h ht hinfty β hβ χ a)

/-- The original coefficient equation gives exactly the native ambient
source square required by the final isometry assembly. -/
theorem sheetCanonicalSquare_of_original_coefficients
    (hcoeff : OriginalSheetCoefficientSquare T C h ht hinfty β hβ χ a) :
    (localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))).map
        (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom ≫
      (sheetCanonicalAmbientComparison T C h).hom.app (spherePlane T).obj =
      (sheetCanonicalAmbientComparison T C h).hom.app (spherePlane T).obj ≫
        (localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))).map
          ((sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h)
            (sourceSheetPhase C h ht hinfty β hβ χ a)).hom) := by
  apply sheetCanonicalSquare_of_native_coefficients T C h
    (sourceSheetPhase C h ht hinfty β hβ χ a)
    (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom
  let X := TestSpace.sphere (2 * j + 3)
  let U := puncturedOpen X (h C.infinity)
  let B := Chart.coefficient X.top
  let D := puncturedRestrictionIso T X (h C.infinity)
  let F := derivedPush (TopCat.ofHom (C.testMap X h)) ⋙
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus
  let θ := composedOpenPushIso (TopCat.ofHom C.collapse) (TopCat.ofHom C.orbitMap)
    (TopCat.ofHom h) U
  let k := (sheetTargetAmbientIso T C h).hom.app (spherePlane T).obj ≫
    F.map (planeCoefficientMap T) ≫ θ.hom.app B
  let q := C.modelComparison T X h ≫
    D.hom.app ((derivedPush (TopCat.ofHom (C.testMap X h))).obj B) ≫ θ.hom.app B
  let e := orbitToNativeIso T C X h
  let J := localInclusion (T.localData (puncture X (h C.infinity)))
  let v := J.map (nativeSheetIso T C X h ht hinfty β hβ χ a).hom
  let w := (ambientSheetIso T C X h ht hinfty β hβ χ a).hom
  let r := sheetSourceRawPhase C h (sourceSheetPhase C h ht hinfty β hβ χ a)
  have he : e.hom ≫ (totalAmbientIso T C X h).hom = C.modelComparison T X h := by
    change (C.modelComparison T X h ≫ (totalAmbientIso T C X h).inv) ≫
      (totalAmbientIso T C X h).hom = _
    calc
      _ = C.modelComparison T X h ≫
          ((totalAmbientIso T C X h).inv ≫ (totalAmbientIso T C X h).hom) := Category.assoc _ _ _
      _ = C.modelComparison T X h ≫ 𝟙 _ :=
        congrArg (fun z => C.modelComparison T X h ≫ z) (totalAmbientIso T C X h).inv_hom_id
      _ = _ := Category.comp_id _
  have hd : (sheetTargetAmbientIso T C h).hom.app (spherePlane T).obj ≫
      F.map (planeCoefficientMap T) = (totalAmbientIso T C X h).hom ≫
        D.hom.app ((derivedPush (TopCat.ofHom (C.testMap X h))).obj B) := by
    simpa only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, asIso_hom] using
      congrArg Iso.hom (sheetTargetAmbientIso_coefficient T C h)
  have hk : e.hom ≫ k = q := by
    calc
      _ = (e.hom ≫ (totalAmbientIso T C X h).hom) ≫
          D.hom.app ((derivedPush (TopCat.ofHom (C.testMap X h))).obj B) ≫ θ.hom.app B := by
        simpa only [k, Category.assoc] using
          congrArg (fun z => e.hom ≫ z ≫ θ.hom.app B) hd
      _ = _ := congrArg (fun z => z ≫
        D.hom.app ((derivedPush (TopCat.ofHom (C.testMap X h))).obj B) ≫ θ.hom.app B) he
  have hv : w ≫ e.hom = e.hom ≫ v := by
    have hm := congrArg (fun z => e.hom ≫ z)
      (nativeSheetIso_map T C X h ht hinfty β hβ χ a)
    exact (hm.trans (Iso.hom_inv_id_assoc e (w ≫ e.hom))).symm
  change v ≫ k = k ≫ r
  apply (cancel_epi e.hom).mp
  calc
    _ = (w ≫ e.hom) ≫ k := by
      simpa only [Category.assoc] using (congrArg (fun z => z ≫ k) hv).symm
    _ = w ≫ q := (Category.assoc _ _ _).trans (congrArg (fun z => w ≫ z) hk)
    _ = q ≫ r := hcoeff
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun z => z ≫ r) hk.symm

/-- The remaining coefficient premise already implies the entire frozen
isometry and simultaneous-projector conclusion. -/
theorem sheetConjugacy_atTest_of_original_coefficients
    (S : SpectralData T C (TestSpace.sphere (2 * j + 3)) h)
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow n b)
    (hcoeff : OriginalSheetCoefficientSquare T C h ht hinfty β hβ χ a) :
    let A := elementaryForm
      (T.localTheory.duality (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))
      (spectralForm T C (TestSpace.sphere (2 * j + 3)) h)
    ∃ f : A.Isometry A, ∀ E : Set (CommGroup.primaryComponent Circle p),
      S.projectors.projector ((fun z => χ a * z) '' E) ≫ f.iso.hom =
        f.iso.hom ≫ S.projectors.projector E :=
  sheetConjugacy_atTest_of_ambient_source_square T C h S ht hinfty β hβ heq χ a
    (sheetCanonicalAmbientComparison T C h)
    (sheetCanonicalSquare_of_original_coefficients T C h ht hinfty β hβ χ a hcoeff)

end
end Submission.Obl.hs304_sheet_projector_conjugacy
