-- Adapted from this LOT tree, obligation o237, session x0850,
-- commit be8f73a5c5bfd73435b5b07da65fce22f4a45079, file Submission/Obl/hs304_localization_neutral_form_lift/NeutralLift.lean.
-- Original provenance comments are retained below.
-- Adapted from this LOT tree, o185, session x0669, commit 2cb23d3.
-- Source: Submission/Obl/hs304_open_support_witt_exactness/NeutralLift.lean.
-- This helper was unaccepted when adapted; imports are accepted libraries and local helpers.
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.ConnectingRoofs
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.NeutralCompletion
import Mathlib.CategoryTheory.Localization.Linear

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

universe u v u' v'

section Reindex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] (D : Duality C)

/-- Changing the lagrangian object transports the entire distinguished
triangle with its connecting morphism. -/
theorem lagrangian_reindex_distinguished (A : D.Form) {L M : C}
    (i : L ⟶ A.obj) (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : A.lagrangianTriangle L i δ ∈ distTriang C) (e : L ≅ M) :
    A.lagrangianTriangle M (e.inv ≫ i)
      (D.map e.hom ≫ δ ≫ (shiftFunctor C (1 : ℤ)).map e.hom) ∈ distTriang C := by
  let T := A.lagrangianTriangle L i δ
  let T' := A.lagrangianTriangle M (e.inv ≫ i)
    (D.map e.hom ≫ δ ≫ (shiftFunctor C (1 : ℤ)).map e.hom)
  let eT : T ≅ T' := Triangle.isoMk _ _ e (Iso.refl _)
    (D.functor.mapIso e.symm.op) (by
      change i ≫ 𝟙 A.obj = e.hom ≫ e.inv ≫ i
      simp only [Category.comp_id, Iso.hom_inv_id_assoc]) (by
      change (A.pairing.hom ≫ D.map i) ≫ D.map e.inv =
        𝟙 A.obj ≫ (A.pairing.hom ≫ D.map (e.inv ≫ i))
      simp only [D.map_comp, Category.id_comp, Category.assoc]) (by
      change δ ≫ (shiftFunctor C (1 : ℤ)).map e.hom =
        D.map e.inv ≫ D.map e.hom ≫ δ ≫ (shiftFunctor C (1 : ℤ)).map e.hom
      rw [← Category.assoc (D.map e.inv), ← D.map_comp, e.hom_inv_id, D.map_id,
        Category.id_comp])
  exact Pretriangulated.isomorphic_distinguished _ hT _ eT.symm

end Reindex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasBinaryBiproducts B]
  {D : Duality C} {E : Duality B} (F : ExactDualityFunctor D E)

local instance : F.functor.CommShift ℤ := F.commShift
local instance : F.functor.Additive := F.additive
local instance : (categoricalDuality D).functor.CommShift ℤ := D.commShift
local instance : (categoricalDuality E).functor.CommShift ℤ := E.commShift

/-- Lift a neutral completion whose lagrangian object is already in the
specified functor's image. -/
theorem neutral_form_lift_at_image_lagrangian [Linear ℚ C] [Linear ℚ B]
    (hD : D.IsExact) (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (N : E.Form) (L : C)
    (i : F.functor.obj L ⟶ N.obj)
    (a : E.obj (F.functor.obj L) ⟶ (F.functor.obj L)⟦(1 : ℤ)⟧)
    (hT : N.lagrangianTriangle (F.functor.obj L) i a ∈ distTriang B)
    (ha : connectingTranspose E a = a) :
    ∃ M : D.Form, M.IsNeutral ∧ Nonempty ((F.toDualityFunctor.mapForm M).Isometry N) := by
  obtain ⟨L', r, δ, hr, hδ, hmap⟩ := symmetric_connecting_roof F hD W L a ha
  let := hr
  obtain ⟨M, t, hM, hd, hneutral⟩ := exists_neutral_of_connecting D hD δ hδ
  let LM : M.Lagrangian := {
    obj := L'
    inclusion := t
    connecting := δ
    distinguished := hM
    selfdual := hd }
  let P := Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentFunctor F.toDualityFunctor
  let : P.functor.CommShift ℤ := F.commShift
  let : P.Exact := Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentFunctor_exact F
  let LFM : (F.toDualityFunctor.mapForm M).Lagrangian := sheafLagrangian E
    (P.mapLagrangian (categoricalForm D M) (categoricalLagrangian D LM))
  let er : F.functor.obj L ≅ F.functor.obj L' := asIso (F.functor.map r)
  have hN := lagrangian_reindex_distinguished E N i a hT er
  change N.lagrangianTriangle (F.functor.obj L') (er.inv ≫ i)
    (E.map (F.functor.map r) ≫ a ≫
      (shiftFunctor B (1 : ℤ)).map (F.functor.map r)) ∈ distTriang B at hN
  rw [← hmap] at hN
  exact ⟨M, hneutral, lagrangian_completions_isometric E _ N LFM (er.inv ≫ i) hN⟩

/-- Every actual neutral form of an additive exact-duality localization
lifts, up to actual isometry, to an actual neutral source form. -/
theorem neutral_form_lift [Linear ℚ C] (hD : D.IsExact)
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (N : E.Form) (hN : N.IsNeutral) :
    ∃ M : D.Form, M.IsNeutral ∧ Nonempty ((F.toDualityFunctor.mapForm M).Isometry N) := by
  let := Localization.linear ℚ F.functor W
  let := Localization.essSurj F.functor W
  obtain ⟨LN⟩ := hN
  let L := F.functor.objPreimage LN.obj
  let e : LN.obj ≅ F.functor.obj L := (F.functor.objObjPreimageIso LN.obj).symm
  let a : E.obj (F.functor.obj L) ⟶ (F.functor.obj L)⟦(1 : ℤ)⟧ :=
    E.map e.hom ≫ LN.connecting ≫ (shiftFunctor B (1 : ℤ)).map e.hom
  have ha : connectingTranspose E a = a := by
    have hδ : connectingTranspose E LN.connecting = LN.connecting :=
      (connectingTranspose_fixed_iff E LN.connecting).mpr LN.selfdual
    dsimp only [a]
    rw [connectingTranspose_congruence, hδ]
  exact neutral_form_lift_at_image_lagrangian F hD W N L (e.inv ≫ LN.inclusion) a
    (lagrangian_reindex_distinguished E N LN.inclusion LN.connecting LN.distinguished e) ha

end Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift
