-- Adapted from this LOT tree, obligation o237, session x0850,
-- commit be8f73a5c5bfd73435b5b07da65fce22f4a45079, file Submission/Obl/hs304_localization_neutral_form_lift/ConnectingRoofs.lean.
-- Original provenance comments are retained below.
-- Adapted from this LOT tree, o185, session x0669, commit 2cb23d3.
-- Source: Submission/Obl/hs304_open_support_witt_exactness/ConnectingRoofs.lean.
-- This helper was unaccepted when adapted; imports are accepted libraries and local helpers.
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.ConnectingFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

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

/-- A localized self-dual connecting map comes from an actual self-dual
connecting map after changing its object by an isomorphism in the quotient. -/
theorem symmetric_connecting_roof [Linear ℚ C] (hD : D.IsExact)
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (L : C)
    (a : E.obj (F.functor.obj L) ⟶ (F.functor.obj L)⟦(1 : ℤ)⟧)
    (ha : connectingTranspose E a = a) :
    ∃ (L' : C) (r : L ⟶ L') (δ : D.obj L' ⟶ L'⟦(1 : ℤ)⟧),
      IsIso (F.functor.map r) ∧ connectingTranspose D δ = δ ∧
      mapConnecting F δ = E.map (F.functor.map r) ≫ a ≫
        (shiftFunctor B (1 : ℤ)).map (F.functor.map r) := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction F.functor W
    ((F.toDualityFunctor.compare L).hom ≫ a ≫
      (F.functor.commShiftIso (1 : ℤ)).inv.app L)
  have ht : F.functor.map φ.f = F.functor.map φ.s ≫
      (F.toDualityFunctor.compare L).hom ≫ a ≫
        (F.functor.commShiftIso (1 : ℤ)).inv.app L := by
    rw [hφ]
    exact (φ.map_s_comp_map F.functor (Localization.inverts F.functor W)).symm
  let L' := D.obj φ.X'
  let r : L ⟶ L' := (D.eta L).hom ≫ D.map φ.s
  have hr : (D.eta φ.X').hom ≫ D.map r = φ.s := by
    dsimp only [r]
    rw [D.map_comp, ← Category.assoc,
      ← show φ.s ≫ (D.eta (D.obj L)).hom =
        (D.eta φ.X').hom ≫ D.map (D.map φ.s) from D.bidual.hom.naturality φ.s,
      Category.assoc, D.coherence]
    exact Category.comp_id φ.s
  have hs : (D.eta φ.X').inv ≫ φ.s = D.map r :=
    (Iso.inv_comp_eq (D.eta φ.X')).mpr hr.symm
  have : IsIso (F.functor.map φ.s) := Localization.inverts F.functor W φ.s φ.hs
  have : IsIso (E.map (F.functor.map φ.s)) := by
    dsimp only [Duality.map]
    infer_instance
  have : IsIso (F.functor.map (D.map φ.s) ≫
      (F.toDualityFunctor.compare φ.X').hom) := by
    rw [F.toDualityFunctor.naturality]
    infer_instance
  have : IsIso (F.functor.map (D.map φ.s)) :=
    IsIso.of_isIso_comp_right _ (F.toDualityFunctor.compare φ.X').hom
  have : IsIso (F.functor.map r) := by
    dsimp only [r]
    rw [F.functor.map_comp]
    infer_instance
  let b₀ : D.obj L' ⟶ L⟦(1 : ℤ)⟧ := (D.eta φ.X').inv ≫ φ.f
  have hb₀ : F.functor.map b₀ = F.functor.map (D.map r) ≫
      (F.toDualityFunctor.compare L).hom ≫ a ≫
        (F.functor.commShiftIso (1 : ℤ)).inv.app L := by
    dsimp only [b₀]
    rw [F.functor.map_comp, ht, ← Category.assoc (F.functor.map (D.eta φ.X').inv),
      ← F.functor.map_comp, hs]
  let b : D.obj L' ⟶ L'⟦(1 : ℤ)⟧ := b₀ ≫ (shiftFunctor C (1 : ℤ)).map r
  have hb : mapConnecting F b = E.map (F.functor.map r) ≫ a ≫
      (shiftFunctor B (1 : ℤ)).map (F.functor.map r) := by
    dsimp only [mapConnecting, b]
    rw [F.functor.map_comp, Category.assoc,
      F.functor.commShiftIso_hom_naturality r, ← Category.assoc (F.functor.map b₀), hb₀]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Category.assoc (F.functor.map (D.map r)), F.toDualityFunctor.naturality r]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hsym : connectingTranspose E (mapConnecting F b) = mapConnecting F b := by
    rw [hb, connectingTranspose_congruence, ha]
  refine ⟨L', r, symmetrizeConnecting D b, inferInstance,
    symmetrizeConnecting_fixed D hD b, ?_⟩
  rw [mapConnecting_symmetrize F b hsym, hb]

end Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift
