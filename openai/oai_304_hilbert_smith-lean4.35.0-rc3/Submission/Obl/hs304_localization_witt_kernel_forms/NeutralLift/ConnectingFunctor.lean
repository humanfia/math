-- Adapted from this LOT tree, obligation o237, session x0850,
-- commit be8f73a5c5bfd73435b5b07da65fce22f4a45079, file Submission/Obl/hs304_localization_neutral_form_lift/ConnectingFunctor.lean.
-- Original provenance comments are retained below.
-- Adapted from this LOT tree, o185, session x0669, commit 2cb23d3.
-- Source: Submission/Obl/hs304_open_support_witt_exactness/ConnectingFunctor.lean.
-- This helper was unaccepted when adapted; imports are accepted libraries and local helpers.
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.ConnectingTranspose
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.SymmetricRoofs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B]
  {D : Duality C} {E : Duality B} (F : ExactDualityFunctor D E)

local instance : F.functor.CommShift ℤ := F.commShift
local instance : F.functor.Additive := F.additive
local instance : D.functor.Additive := D.additive
local instance : E.functor.Additive := E.additive
local instance : (categoricalDuality D).functor.CommShift ℤ := D.commShift
local instance : (categoricalDuality E).functor.CommShift ℤ := E.commShift

/-- Map a connecting morphism using both specified comparisons. -/
noncomputable def mapConnecting {L M : C} (δ : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    E.obj (F.functor.obj L) ⟶ (F.functor.obj M)⟦(1 : ℤ)⟧ :=
  (F.toDualityFunctor.compare L).inv ≫ F.functor.map δ ≫
    (F.functor.commShiftIso (1 : ℤ)).hom.app M

/-- Exact duality functors preserve the transpose of connecting maps. -/
theorem mapConnecting_transpose {L M : C} (δ : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    mapConnecting F (connectingTranspose D δ) =
      connectingTranspose E (mapConnecting F δ) := by
  let K := connectingTriangle D L M δ
  let K' := connectingTriangle E (F.functor.obj L) (F.functor.obj M)
    (mapConnecting F δ)
  let FK := F.functor.mapTriangle.obj K
  let e : FK ≅ K' := Triangle.isoMk _ _ (Iso.refl _)
    ((F.functor.map_isZero (isZero_zero C)).iso (isZero_zero B))
    (F.toDualityFunctor.compare L) (by
      change F.functor.map (0 : M ⟶ (0 : C)) ≫ _ =
        𝟙 (F.functor.obj M) ≫ (0 : F.functor.obj M ⟶ (0 : B))
      simp) (by
      change F.functor.map (0 : (0 : C) ⟶ D.obj L) ≫ _ = _ ≫ (0 : (0 : B) ⟶ _)
      simp) (by
      change (F.functor.map δ ≫ _) ≫ (shiftFunctor B (1 : ℤ)).map (𝟙 _) =
        (F.toDualityFunctor.compare L).hom ≫
          (F.toDualityFunctor.compare L).inv ≫ F.functor.map δ ≫ _
      rw [(shiftFunctor B (1 : ℤ)).map_id, Category.comp_id, Iso.hom_inv_id_assoc]
      rfl)
  let P := Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentFunctor F.toDualityFunctor
  let : P.functor.CommShift ℤ := F.commShift
  let : P.Exact := Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentFunctor_exact F
  let μ : D.obj M ⟶ (D.obj (D.obj L))⟦(1 : ℤ)⟧ := (D.dualTriangle K).mor₃
  let μF : E.obj (F.functor.obj M) ⟶
      (E.obj (F.functor.obj (D.obj L)))⟦(1 : ℤ)⟧ := (E.dualTriangle FK).mor₃
  let μ' : E.obj (F.functor.obj M) ⟶
      (E.obj (E.obj (F.functor.obj L)))⟦(1 : ℤ)⟧ := (E.dualTriangle K').mor₃
  have hF := (P.dualTriangleComparison K).hom.comm₃
  change (F.functor.map μ ≫ (F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj (D.obj L))) ≫
      (shiftFunctor B (1 : ℤ)).map (F.toDualityFunctor.compare (D.obj L)).hom =
    (F.toDualityFunctor.compare M).hom ≫ μF at hF
  have hμ := ((categoricalDuality E).dualTriangleFunctor.map e.hom.op).comm₃
  change μ' ≫ (shiftFunctor B (1 : ℤ)).map (E.map (F.toDualityFunctor.compare L).hom) =
    E.map (𝟙 (F.functor.obj M)) ≫ μF at hμ
  rw [E.map_id, Category.id_comp] at hμ
  have hη : (F.toDualityFunctor.compare (D.obj L)).inv ≫
      F.functor.map (D.eta L).inv =
      E.map (F.toDualityFunctor.compare L).inv ≫ (E.eta (F.functor.obj L)).inv := by
    let a := F.functor.mapIso (D.eta L) ≪≫ F.toDualityFunctor.compare (D.obj L)
    let b := E.eta (F.functor.obj L) ≪≫ E.functor.mapIso (F.toDualityFunctor.compare L).op
    have h : a = b := Iso.ext (F.coherent L)
    exact congrArg Iso.inv h
  change (F.toDualityFunctor.compare M).inv ≫
      F.functor.map (μ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).inv) ≫
      (F.functor.commShiftIso (1 : ℤ)).hom.app L =
    μ' ≫ (shiftFunctor B (1 : ℤ)).map (E.eta (F.functor.obj L)).inv
  rw [F.functor.map_comp, Category.assoc,
    F.functor.commShiftIso_hom_naturality (D.eta L).inv]
  have hFinv : F.functor.map μ ≫
      (F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj (D.obj L)) =
      (F.toDualityFunctor.compare M).hom ≫ μF ≫
        (shiftFunctor B (1 : ℤ)).map (F.toDualityFunctor.compare (D.obj L)).inv := by
    simpa only [Category.assoc, Functor.mapIso_inv] using
      (Iso.eq_comp_inv ((shiftFunctor B (1 : ℤ)).mapIso
        (F.toDualityFunctor.compare (D.obj L)))).mpr hF
  calc
    _ = μF ≫ (shiftFunctor B (1 : ℤ)).map
        ((F.toDualityFunctor.compare (D.obj L)).inv ≫ F.functor.map (D.eta L).inv) := by
      rw [← Category.assoc (F.functor.map μ), hFinv]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, CategoryTheory.Functor.map_comp]
    _ = μF ≫ (shiftFunctor B (1 : ℤ)).map
        (E.map (F.toDualityFunctor.compare L).inv ≫ (E.eta (F.functor.obj L)).inv) := by rw [hη]
    _ = _ := by
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← hμ]
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, ← E.map_comp,
        Iso.inv_hom_id, E.map_id]
      rw [Category.id_comp]

theorem mapConnecting_add {L M : C} (δ ε : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    mapConnecting F (δ + ε) = mapConnecting F δ + mapConnecting F ε := by
  simp only [mapConnecting, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

theorem mapConnecting_congruence {L L' : C} (r : L ⟶ L')
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) :
    mapConnecting F (D.map r ≫ δ ≫ (shiftFunctor C (1 : ℤ)).map r) =
      E.map (F.functor.map r) ≫ mapConnecting F δ ≫
        (shiftFunctor B (1 : ℤ)).map (F.functor.map r) := by
  have hr := F.comparison.inv.naturality r.op
  change E.map (F.functor.map r) ≫ (F.toDualityFunctor.compare L).inv =
    (F.toDualityFunctor.compare L').inv ≫ F.functor.map (D.map r) at hr
  simp only [mapConnecting, F.functor.map_comp, Category.assoc]
  rw [F.functor.commShiftIso_hom_naturality r, ← Category.assoc,
    ← Category.assoc, ← hr]
  simp only [Category.assoc]

/-- Equality after mapping connecting morphisms is precisely equality after
the underlying functor. -/
theorem mapConnecting_eq_iff {L M : C} (δ ε : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    mapConnecting F δ = mapConnecting F ε ↔ F.functor.map δ = F.functor.map ε := by
  constructor
  · intro h
    apply (cancel_mono ((F.functor.commShiftIso (1 : ℤ)).hom.app M)).mp
    apply (cancel_epi (F.toDualityFunctor.compare L).inv).mp
    simpa only [mapConnecting, Category.assoc] using h
  · intro h
    simp only [mapConnecting, h]

/-- Averaging keeps a connecting map whose image was already symmetric. -/
theorem mapConnecting_symmetrize [Linear ℚ C] {L : C}
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hδ : connectingTranspose E (mapConnecting F δ) = mapConnecting F δ) :
    mapConnecting F (symmetrizeConnecting D δ) = mapConnecting F δ := by
  have ht : F.functor.map (connectingTranspose D δ) = F.functor.map δ := by
    apply (mapConnecting_eq_iff F _ _).mp
    rw [mapConnecting_transpose, hδ]
  have hadd : F.functor.map (δ + connectingTranspose D δ) = F.functor.map (δ + δ) := by
    simp only [Functor.map_add, ht]
  have h := map_smul_eq F.functor hadd (1 / 2 : ℚ)
  have hs : (1 / 2 : ℚ) • (δ + δ) = δ := by
    rw [← two_smul ℚ, smul_smul]
    norm_num
  apply (mapConnecting_eq_iff F _ _).mpr
  simpa only [symmetrizeConnecting, hs] using h

end Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift
