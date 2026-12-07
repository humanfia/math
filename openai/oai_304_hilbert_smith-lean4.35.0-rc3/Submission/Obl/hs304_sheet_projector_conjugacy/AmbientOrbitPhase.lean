import Submission.Obl.hs304_sheet_projector_conjugacy.OrbitPhaseIdentification
import Submission.Obl.hs304_sheet_projector_conjugacy.OpenPhaseTransport
import Submission.Obl.hs304_sheet_projector_conjugacy.AmbientMultiplier

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance ambientOrbitPhaseDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance ambientOrbitPhaseRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance ambientOrbitPhaseRestrictionExact {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- Before the exact-single normalization, the literal ambient orbit
multiplier is exactly the canonical restricted derived orbit phase. -/
theorem ambientSheetIso_raw_orbit_phase {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))
    {n : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → t y = t C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ n))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ n)) (CommGroup.primaryComponent Circle p)) (a : ZMod (p ^ n)) :
    let O := puncturedOpen X (t C.infinity)
    let W := orbitTestOpen C X t
    let A := (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj
      C.orbitCoefficient
    let k := (puncturedRestrictionIso T X (t C.infinity)).hom.app (C.orbitObject X t) ≫
      (derivedPushforwardOpenRestrictionIso ℝ (TopCat.ofHom t) O).hom.app A
    (ambientSheetIso T C X t ht hinfty β hβ χ a).hom ≫ k =
      k ≫ (derivedPush (restrictedProjection (TopCat.ofHom t) O)).map
        (derivedRestrictedOrbitPlanePhase (TopCat.ofHom C.orbitMap) W
          (sheetMultiplierOverOpen C W (orbitTestOpen_subset C X t V ht)
            hinfty β hβ χ a)).hom := by
  let O := puncturedOpen X (t C.infinity)
  let W := orbitTestOpen C X t
  letI : (coefficientRestriction ℝ W).Additive := ⟨by intros; rfl⟩
  letI : (coefficientRestriction ℝ W).PreservesHomology :=
    openRestriction_exact ℝ (openInclusion W) (openInclusion_isOpenEmbedding W)
  let G := derivedPush (restrictedProjection (TopCat.ofHom t) O)
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of W)) 0
  let σ := exactDerivedSingleIso
    (C := RealSheaf (TopCat.of C.Orbit)) (D := RealSheaf (TopCat.of W))
    (coefficientRestriction ℝ W) 0 C.orbitCoefficient
  let k := (puncturedRestrictionIso T X (t C.infinity)).app (C.orbitObject X t) ≪≫
    (derivedPushforwardOpenRestrictionIso ℝ (TopCat.ofHom t) O).app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj C.orbitCoefficient)
  let e := orbitOpenModelIso T C X t
  let m := sheetRealIso C W (orbitTestOpen_subset C X t V ht) hinfty β hβ χ a
  let v := (ambientSheetIso T C X t ht hinfty β hβ χ a).hom
  have he : e.hom = k.hom ≫ G.map σ.hom := by
    simp only [e, k, orbitOpenModelIso, Iso.trans_hom, Iso.app_hom,
      Functor.mapIso_hom, Category.assoc]
    rfl
  have hv : v ≫ e.hom = e.hom ≫ G.map (S.map m.hom) := by
    change (e.hom ≫ G.map (S.map m.hom) ≫ e.inv) ≫ e.hom = _
    calc
      _ = e.hom ≫ G.map (S.map m.hom) ≫ (e.inv ≫ e.hom) := by
        simp only [Category.assoc]
      _ = e.hom ≫ G.map (S.map m.hom) ≫ 𝟙 _ :=
        congrArg (fun q => e.hom ≫ G.map (S.map m.hom) ≫ q) e.inv_hom_id
      _ = _ := by simp only [Category.comp_id]
  have hm := congrArg (fun f => G.map (S.map f.hom))
    (sheetRealIso_eq_restrictedOrbitPlanePhase C W (orbitTestOpen_subset C X t V ht)
      hinfty β hβ χ a)
  have hc : v ≫ (k.hom ≫ G.map σ.hom) = (k.hom ≫ G.map σ.hom) ≫
      G.map (S.map (restrictedOrbitPlanePhase (TopCat.ofHom C.orbitMap) W
        (sheetMultiplierOverOpen C W (orbitTestOpen_subset C X t V ht) hinfty β hβ χ a)).hom) := by
    calc
      _ = v ≫ e.hom := congrArg (fun q => v ≫ q) he.symm
      _ = e.hom ≫ G.map (S.map m.hom) := hv
      _ = _ := congrArg₂ (fun q r => q ≫ r) he hm
  have hr := intertwines_of_postcompose_iso k.hom (G.mapIso σ) v _ hc
  simpa only [derivedRestrictedOrbitPlanePhase, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    CategoryTheory.Functor.map_comp, Category.assoc, k, σ, S, G, O, W, v,
    Chart.orbitCoefficient, Submission.Lib.HS304SheafCharacters.canonicalRealOrbitCoefficientSheaf,
    topologicalRestriction, Chart.orbitMap, constantModuleSheaf] using hr

end
end Submission.Obl.hs304_sheet_projector_conjugacy
