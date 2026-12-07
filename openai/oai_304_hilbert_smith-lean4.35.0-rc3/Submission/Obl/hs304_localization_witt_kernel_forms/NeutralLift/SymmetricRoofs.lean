-- Adapted from this LOT tree, obligation o237, session x0850,
-- commit be8f73a5c5bfd73435b5b07da65fce22f4a45079, file Submission/Obl/hs304_localization_neutral_form_lift/SymmetricRoofs.lean.
-- Original provenance comments are retained below.
-- Adapted from this LOT tree, o185, session x0669, commit 2cb23d3.
-- Source: Submission/Obl/hs304_open_support_witt_exactness/SymmetricRoofs.lean.
-- This helper was unaccepted when adapted; imports are accepted libraries and local helpers.
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.FormsBridge
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

/-- A functor's kernel on morphisms is stable under source scalars:
scalar multiplication is composition with the scalar identity. -/
theorem map_smul_eq [Linear ℚ C] (F : C ⥤ B) {X Y : C}
    {f g : X ⟶ Y} (h : F.map f = F.map g) (r : ℚ) :
    F.map (r • f) = F.map (r • g) := by
  have hf : r • f = (r • 𝟙 X) ≫ f := by simp only [Linear.smul_comp, Category.id_comp]
  have hg : r • g = (r • 𝟙 X) ≫ g := by simp only [Linear.smul_comp, Category.id_comp]
  rw [hf, hg, F.map_comp, F.map_comp, h]

theorem symmetric_pullback (E : Duality B) {X Y : B}
    (a : X ⟶ E.obj X) (ha : a = (E.eta X).hom ≫ E.map a) (f : Y ⟶ X) :
    f ≫ a ≫ E.map f = (E.eta Y).hom ≫ E.map (f ≫ a ≫ E.map f) := by
  calc
    _ = (f ≫ (E.eta X).hom) ≫ E.map a ≫ E.map f := by
      simpa only [Category.assoc] using congrArg (fun z => f ≫ z ≫ E.map f) ha
    _ = ((E.eta Y).hom ≫ E.map (E.map f)) ≫ E.map a ≫ E.map f := by
      rw [show f ≫ (E.eta X).hom = (E.eta Y).hom ≫ E.map (E.map f) from
        E.bidual.hom.naturality f]
    _ = _ := by simp only [E.map_comp, Category.assoc]

end Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift
