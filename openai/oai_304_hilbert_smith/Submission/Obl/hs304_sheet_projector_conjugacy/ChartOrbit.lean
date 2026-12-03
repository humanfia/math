import Submission.Obl.hs304_sheet_projector_conjugacy.RestrictedOrbit
import Submission.Lib.HS304TestTopology.RegionSheafShift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)

local instance : AddAction (PadicInt p) C.W := C.action
local instance : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance : ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction

/-- Restrict the sheet multiplier to any open subset of the labelled
region, including the preimage of a punctured test target. -/
def sheetMultiplierOverOpen {k : ℕ} {V : Set C.Orbit}
    (U : Opens (TopCat.of C.Orbit)) (hUV : (U : Set C.Orbit) ⊆ V)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) :
    LocallyConstant ((TopCat.ofHom C.orbitMap) ⁻¹' (U : Set C.Orbit)) Circle :=
  (regionCharacterMultiplier C hinfty β hβ χ a).comap
    ⟨fun x => ⟨x.1, hUV x.2⟩, by fun_prop⟩

/-- The original inverse generator gives the inverse finite-character
shift. This fixes the direction in the frozen conjugacy equation. -/
theorem sheetMultiplierOverOpen_generator {k : ℕ} {V : Set C.Orbit}
    (U : Opens (TopCat.of C.Orbit)) (hUV : (U : Set C.Orbit) ⊆ V)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow k b)
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) (x : (TopCat.ofHom C.orbitMap) ⁻¹' (U : Set C.Orbit)) :
    sheetMultiplierOverOpen C U hUV hinfty β hβ χ a
        (restrictedUpstairsMap (TopCat.ofHom C.orbitMap) U
          (chartTranslation (-1 : PadicInt p)) (chart_orbitMap_vadd C (-1)) x) =
      ((χ a : CommGroup.primaryComponent Circle p) : Circle)⁻¹ *
        sheetMultiplierOverOpen C U hUV hinfty β hβ χ a x := by
  have h := regionCharacterMultiplier_vadd C hinfty β hβ heq χ a (-1)
    (⟨x.1, hUV x.2⟩ : sheetRegion C V)
  change regionCharacterMultiplier C hinfty β hβ χ a
      ((-1 : PadicInt p) +ᵥ (⟨x.1, hUV x.2⟩ : sheetRegion C V)) =
    ((χ a : CommGroup.primaryComponent Circle p) : Circle)⁻¹ *
      regionCharacterMultiplier C hinfty β hβ χ a ⟨x.1, hUV x.2⟩
  simpa only [map_neg, map_one, mul_neg, mul_one, AddChar.map_neg_eq_inv,
    Subgroup.coe_inv] using h

/-- The multiplier is an actual automorphism of the restricted original
complex orbit coefficient sheaf. -/
def sheetComplexIso {k : ℕ} {V : Set C.Orbit}
    (U : Opens (TopCat.of C.Orbit)) (hUV : (U : Set C.Orbit) ⊆ V)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) :
    (coefficientRestriction ℂ U).obj (orbitCoefficientSheaf (p := p) (X := OnePoint C.W)) ≅
      (coefficientRestriction ℂ U).obj
        (orbitCoefficientSheaf (p := p) (X := OnePoint C.W)) :=
  restrictedCoefficientMultiplier (TopCat.ofHom C.orbitMap) U
    (sheetMultiplierOverOpen C U hUV hinfty β hβ χ a)

/-- Every pinned complex character-subset projector is conjugated on the
same open restriction, without assuming that the character is injective. -/
theorem sheetComplexIso_projector {k : ℕ} {V : Set C.Orbit}
    (U : Opens (TopCat.of C.Orbit)) (hUV : (U : Set C.Orbit) ⊆ V)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow k b)
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) (E : Set (CommGroup.primaryComponent Circle p)) :
    (coefficientRestriction ℂ U).map
        (sheafCharacterProjector orbitCoefficientSheaf orbitGenerator p
          (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic
          (Chart.complexRoot '' ((fun z => χ a * z) '' E))) ≫
        (sheetComplexIso C U hUV hinfty β hβ χ a).hom =
      (sheetComplexIso C U hUV hinfty β hβ χ a).hom ≫
        (coefficientRestriction ℂ U).map
          (sheafCharacterProjector orbitCoefficientSheaf orbitGenerator p
            (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic
            (Chart.complexRoot '' E)) := by
  let f := (sheetComplexIso C U hUV hinfty β hβ χ a).hom
  have hf : f ≫ (coefficientRestriction ℂ U).map orbitGenerator =
      ((((χ a)⁻¹ : CommGroup.primaryComponent Circle p) : Circle) : ℂ) •
        ((coefficientRestriction ℂ U).map orbitGenerator ≫ f) := by
    exact restrictedCoefficientMultiplier_twist (TopCat.ofHom C.orbitMap) U
      (chartTranslation (-1 : PadicInt p)) (chart_orbitMap_vadd C (-1))
      (sheetMultiplierOverOpen C U hUV hinfty β hβ χ a)
      (((χ a : CommGroup.primaryComponent Circle p) : Circle)⁻¹)
      (sheetMultiplierOverOpen_generator C U hUV hinfty β hβ heq χ a)
  have h := restrictedProjector_twist U orbitCoefficientSheaf orbitGenerator
    orbitCoefficientStalk_locally_periodic (χ a)⁻¹ f hf ((fun z => χ a * z) '' E)
  have hE : (fun z => (χ a)⁻¹ * z) '' ((fun z => χ a * z) '' E) = E := by
    rw [Set.image_image]
    simpa only [inv_mul_cancel_left, id_eq] using Set.image_id E
  simpa only [hE] using h

/-- Restriction of the base and restriction of coefficients commute in the
explicit sectionwise models. -/
def realRestrictionScalarIso {Y : TopCat.{0}} (U : Opens Y)
    (F : Y.Sheaf (ModuleCat.{0} ℂ)) :
    (coefficientRestriction ℝ U).obj
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) Y).obj F) ≅
      (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).obj
        ((coefficientRestriction ℂ U).obj F) := Iso.refl _

/-- The exact comparison from the restricted canonical real orbit sheaf
to the restricted complex model with its scalars forgotten. -/
def sheetRealModelIso (U : Opens (TopCat.of C.Orbit)) :
    (coefficientRestriction ℝ U).obj C.orbitCoefficient ≅
      (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).obj
        ((coefficientRestriction ℂ U).obj
          (orbitCoefficientSheaf (p := p) (X := OnePoint C.W))) :=
  (coefficientRestriction ℝ U).mapIso
    (canonicalRealOrbitCoefficientSheafIso (p := p) (X := OnePoint C.W)) ≪≫
    realRestrictionScalarIso U orbitCoefficientSheaf

private theorem mapConjugate_hom {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {X Y : A} (e : X ≅ Y) (v : Y ⟶ Y) :
    F.map (e.hom ≫ v ≫ e.inv) ≫ F.map e.hom = F.map e.hom ≫ F.map v := by
  rw [← F.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact F.map_comp _ _

private theorem intertwinerTransfer {A : Type*} [Category* A] {X Y : A}
    (e : X ≅ Y) (P Q : X ⟶ X) (P' Q' v : Y ⟶ Y)
    (hP : P ≫ e.hom = e.hom ≫ P') (hQ : Q ≫ e.hom = e.hom ≫ Q')
    (hv : P' ≫ v = v ≫ Q') :
    P ≫ (e.hom ≫ v ≫ e.inv) = (e.hom ≫ v ≫ e.inv) ≫ Q := by
  have hi : e.inv ≫ Q = Q' ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, hQ, Iso.inv_hom_id_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc P e.hom, hP]
  simp only [Category.assoc]
  rw [hi, ← Category.assoc P' v, hv, Category.assoc]

/-- Every restricted canonical real projector has the exact complex
projector as its coefficient model. -/
theorem sheetRealModelIso_projector (U : Opens (TopCat.of C.Orbit))
    (E : Set (CommGroup.primaryComponent Circle p)) :
    (coefficientRestriction ℝ U).map (C.orbitProjector E) ≫
        (sheetRealModelIso C U).hom =
      (sheetRealModelIso C U).hom ≫
        (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).map
          ((coefficientRestriction ℂ U).map
            (sheafCharacterProjector orbitCoefficientSheaf orbitGenerator p
              (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic
              (Chart.complexRoot '' E))) := by
  exact mapConjugate_hom (coefficientRestriction ℝ U)
    (canonicalRealOrbitCoefficientSheafIso (p := p) (X := OnePoint C.W))
    ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of C.Orbit)).map
      (sheafCharacterProjector orbitCoefficientSheaf orbitGenerator p
        (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic
        (Chart.complexRoot '' E)))

/-- The actual restricted canonical real orbit coefficient multiplier. -/
def sheetRealIso {k : ℕ} {V : Set C.Orbit}
    (U : Opens (TopCat.of C.Orbit)) (hUV : (U : Set C.Orbit) ⊆ V)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) :
    (coefficientRestriction ℝ U).obj C.orbitCoefficient ≅
      (coefficientRestriction ℝ U).obj C.orbitCoefficient :=
  sheetRealModelIso C U ≪≫
    (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).mapIso
      (sheetComplexIso C U hUV hinfty β hβ χ a) ≪≫
    (sheetRealModelIso C U).symm

/-- All real orbit projectors in the exact canonical model satisfy the
finite-character conjugacy equation on the selected open set. -/
theorem sheetRealIso_projector {k : ℕ} {V : Set C.Orbit}
    (U : Opens (TopCat.of C.Orbit)) (hUV : (U : Set C.Orbit) ⊆ V)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow k b)
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ k)) (E : Set (CommGroup.primaryComponent Circle p)) :
    (coefficientRestriction ℝ U).map (C.orbitProjector ((fun z => χ a * z) '' E)) ≫
        (sheetRealIso C U hUV hinfty β hβ χ a).hom =
      (sheetRealIso C U hUV hinfty β hβ χ a).hom ≫
        (coefficientRestriction ℝ U).map (C.orbitProjector E) := by
  let R := coefficientRestriction ℝ U
  let S := moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)
  let e := sheetRealModelIso C U
  let m := sheetComplexIso C U hUV hinfty β hβ χ a
  let P (D : Set (CommGroup.primaryComponent Circle p)) :=
    (coefficientRestriction ℂ U).map
      (sheafCharacterProjector orbitCoefficientSheaf orbitGenerator p
        (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic
        (Chart.complexRoot '' D))
  have he (D : Set (CommGroup.primaryComponent Circle p)) :
      R.map (C.orbitProjector D) ≫ e.hom = e.hom ≫ S.map (P D) :=
    sheetRealModelIso_projector C U D
  have hm : S.map (P ((fun z => χ a * z) '' E)) ≫ S.map m.hom =
      S.map m.hom ≫ S.map (P E) := by
    have h := congrArg S.map
      (sheetComplexIso_projector C U hUV hinfty β hβ heq χ a E)
    simpa only [Functor.map_comp] using h
  exact intertwinerTransfer e
    (R.map (C.orbitProjector ((fun z => χ a * z) '' E))) (R.map (C.orbitProjector E))
    (S.map (P ((fun z => χ a * z) '' E))) (S.map (P E)) (S.map m.hom)
    (he _) (he _) hm

end
end Submission.Obl.hs304_sheet_projector_conjugacy
