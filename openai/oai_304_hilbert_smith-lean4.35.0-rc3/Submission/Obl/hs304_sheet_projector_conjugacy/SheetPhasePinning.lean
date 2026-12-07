import Submission.Obl.hs304_sheet_projector_conjugacy.SheetSquareFromCoefficients
import Submission.Obl.hs304_sheet_projector_conjugacy.AmbientOrbitPhase
import Submission.Obl.hs304_sheet_projector_conjugacy.PhaseNormalization
import Submission.Obl.hs304_sheet_projector_conjugacy.ComposedPhase
import Submission.Obl.hs304_sheet_projector_conjugacy.OrbitPhaseIdentification

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304SheetGeometry
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance sheetPhasePinningDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance sheetPhasePinningRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance sheetPhasePinningRestrictionExact {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
    [IsIso (C.kappa T (TestSpace.sphere (2 * j + 3)) h)]
    {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → h y = h C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p)) (a : ZMod (p ^ k))

/-- The canonical punctured orbit automorphism is the literal orbit phase
through the original cochain-pinned restriction comparison. -/
theorem ambientSheetIso_canonical_phase :
    let X := TestSpace.sphere (2 * j + 3)
    let U := puncturedOpen X (h C.infinity)
    let u := sheetMultiplierOverOpen C (orbitTestOpen C X h)
      (orbitTestOpen_subset C X h V ht) hinfty β hβ χ a
    (ambientSheetIso T C X h ht hinfty β hβ χ a).hom ≫
        (puncturedRestrictionIso T X (h C.infinity)).hom.app (C.orbitObject X h) =
      (puncturedRestrictionIso T X (h C.infinity)).hom.app (C.orbitObject X h) ≫
        (testOpenOrbitPhase (TopCat.ofHom C.orbitMap) (TopCat.ofHom h) U u).hom := by
  dsimp only
  let X := TestSpace.sphere (2 * j + 3)
  let U := puncturedOpen X (h C.infinity)
  let A := (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj
    C.orbitCoefficient
  let d := (puncturedRestrictionIso T X (h C.infinity)).hom.app (C.orbitObject X h)
  let e := (derivedPushforwardOpenRestrictionIso ℝ (TopCat.ofHom h) U).app A
  let n := (ambientSheetIso T C X h ht hinfty β hβ χ a).hom
  have hraw := ambientSheetIso_raw_orbit_phase T C X h ht hinfty β hβ χ a
  have hr := intertwines_of_postcompose_iso d e n _ hraw
  simpa only [testOpenOrbitPhase, d, e, n, X, U, A, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Category.assoc,
    Chart.orbitCoefficient, canonicalRealOrbitCoefficientSheaf,
    topologicalRestriction, Chart.orbitMap, constantModuleSheaf, orbitTestOpen] using hr

/-- The phase on the actual sphere preimage is exactly the pullback of
the original restricted orbit-sheet phase, in its fixed source coefficient model. -/
theorem sheetSourceRawPhase_eq_pulled_phase :
    let X := TestSpace.sphere (2 * j + 3)
    let U := puncturedOpen X (h C.infinity)
    let c := TopCat.ofHom C.collapse
    let q := TopCat.ofHom C.orbitMap
    let t := TopCat.ofHom h
    let U₁ := (Opens.map q).obj ((Opens.map t).obj U)
    let U₀ := (Opens.map c).obj U₁
    let u := sheetMultiplierOverOpen C (orbitTestOpen C X h)
      (orbitTestOpen_subset C X h V ht) hinfty β hβ χ a
    (derivedPush (restrictedProjection (c ≫ q ≫ t) U)).map
        (derivedRestrictedConstantPlanePhase X.top U₀
          (u.comap (restrictedProjection c U₁).hom)).hom =
      sheetSourceRawPhase C h (sourceSheetPhase C h ht hinfty β hβ χ a) := by
  dsimp only
  convert (sheetSourceRawPhase_eq_derived C h
    (sourceSheetPhase C h ht hinfty β hβ χ a)).symm using 1 <;> rfl

/-- The original two comparisons are exactly the two original coefficient
units, with their prescribed composition maps. -/
theorem chart_orbitCollapseUnit :
    C.orbitComparison (TestSpace.sphere (2 * j + 3)) h ≫
        C.collapseComparison (TestSpace.sphere (2 * j + 3)) h =
      orbitCollapseUnit (TopCat.ofHom C.collapse) (TopCat.ofHom C.orbitMap) (TopCat.ofHom h) := by
  simp only [Chart.orbitComparison, Chart.collapseComparison, Chart.orbitUnit,
    orbitCollapseUnit, Category.assoc]
  rfl

/-- The exact original coefficient square, now with every unit and open
comparison fixed, before the native isometry/correction assembly. -/
theorem original_sheet_coefficient_square :
    OriginalSheetCoefficientSquare T C h ht hinfty β hβ χ a := by
  let X := TestSpace.sphere (2 * j + 3)
  let U := puncturedOpen X (h C.infinity)
  let D := puncturedRestrictionIso T X (h C.infinity)
  let R := (topologicalRestriction ℝ U).rightDerivedFunctorPlus
  let B := Chart.coefficient X.top
  let θ := composedOpenPushIso (TopCat.ofHom C.collapse) (TopCat.ofHom C.orbitMap)
    (TopCat.ofHom h) U
  let N := C.orbitComparison X h ≫ C.collapseComparison X h
  let u := sheetMultiplierOverOpen C (orbitTestOpen C X h)
    (orbitTestOpen_subset C X h V ht) hinfty β hβ χ a
  let P := testOpenOrbitPhase (TopCat.ofHom C.orbitMap) (TopCat.ofHom h) U u
  let O := (ambientSheetIso T C X h ht hinfty β hβ χ a).hom
  let r := sheetSourceRawPhase C h (sourceSheetPhase C h ht hinfty β hβ χ a)
  have hmodel : C.modelComparison T X h ≫
      D.hom.app ((derivedPush (TopCat.ofHom (C.testMap X h))).obj B) =
    D.hom.app (C.orbitObject X h) ≫ R.map N := by
    simpa only [Chart.modelComparison, Chart.kappa, N, Functor.map_comp] using
      D.hom.naturality N
  have hphase : O ≫ D.hom.app (C.orbitObject X h) =
      D.hom.app (C.orbitObject X h) ≫ P.hom :=
    ambientSheetIso_canonical_phase T C h ht hinfty β hβ χ a
  have hcanonical : P.hom ≫ R.map N ≫ θ.hom.app B =
      R.map N ≫ θ.hom.app B ≫ r := by
    let c := TopCat.ofHom C.collapse
    let q := TopCat.ofHom C.orbitMap
    let t := TopCat.ofHom h
    let U₁ := (Opens.map q).obj ((Opens.map t).obj U)
    let U₀ := (Opens.map c).obj U₁
    let N₀ := orbitCollapseUnit c q t
    let r₀ := (derivedPush (restrictedProjection (c ≫ q ≫ t) U)).map
      (derivedRestrictedConstantPlanePhase X.top U₀
        (u.comap (restrictedProjection c U₁).hom)).hom
    have hN : R.map N = R.map N₀ := congrArg R.map (chart_orbitCollapseUnit C h)
    have hs : r₀ = r := sheetSourceRawPhase_eq_pulled_phase C h ht hinfty β hβ χ a
    have hc : P.hom ≫ R.map N₀ ≫ θ.hom.app B = R.map N₀ ≫ θ.hom.app B ≫ r₀ :=
      composedOrbitCollapse_phase c q t U u
    calc
      _ = P.hom ≫ R.map N₀ ≫ θ.hom.app B :=
        congrArg (fun z => P.hom ≫ z ≫ θ.hom.app B) hN
      _ = R.map N₀ ≫ θ.hom.app B ≫ r₀ := hc
      _ = R.map N₀ ≫ θ.hom.app B ≫ r :=
        congrArg (fun z => R.map N₀ ≫ θ.hom.app B ≫ z) hs
      _ = _ := congrArg (fun z => z ≫ θ.hom.app B ≫ r) hN.symm

  change O ≫ (C.modelComparison T X h ≫
      D.hom.app ((derivedPush (TopCat.ofHom (C.testMap X h))).obj B) ≫ θ.hom.app B) =
    (C.modelComparison T X h ≫
      D.hom.app ((derivedPush (TopCat.ofHom (C.testMap X h))).obj B) ≫ θ.hom.app B) ≫ r
  calc
    _ = O ≫ D.hom.app (C.orbitObject X h) ≫ R.map N ≫ θ.hom.app B := by
      simpa only [Category.assoc] using congrArg (fun z => O ≫ z ≫ θ.hom.app B) hmodel
    _ = D.hom.app (C.orbitObject X h) ≫ (P.hom ≫ R.map N ≫ θ.hom.app B) := by
      simpa only [Category.assoc] using congrArg (fun z => z ≫ R.map N ≫ θ.hom.app B) hphase
    _ = D.hom.app (C.orbitObject X h) ≫ (R.map N ≫ θ.hom.app B ≫ r) :=
      congrArg (fun z => D.hom.app (C.orbitObject X h) ≫ z) hcanonical
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun z => z ≫ θ.hom.app B ≫ r) hmodel.symm

end
end Submission.Obl.hs304_sheet_projector_conjugacy
