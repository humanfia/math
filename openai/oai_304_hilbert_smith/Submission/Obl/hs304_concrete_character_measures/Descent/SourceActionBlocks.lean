-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/SourceActionBlocks.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_regular_ball_global_form_normalization.PairingVanishing

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_regular_ball_global_form_normalization

noncomputable section

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {L : Type u'} [Category.{v'} L] [Preadditive L] [HasShift L ℤ]
  {D : Duality C} {E : Duality L}

/-- Translate an actual compact-source class through a compatible proper
comparison and the inverse of the supplied source isometry. -/
def translatedCoreClass (I : DualityFunctor D E) (P : DualityFunctor D D)
    (Q : DualityFunctor E E) (α : (P.comp I).CompatibleIso (I.comp Q))
    (A : E.Form) (e : A.Isometry (Q.mapForm A))
    {B : C} (a : I.functor.obj B ⟶ A.obj) : I.functor.obj (P.functor.obj B) ⟶ A.obj :=
  (α.iso.app B).hom ≫ Q.functor.map a ≫ e.iso.inv

/-- The supplied source isometry transforms every actual core pairing
block by the specified core proper functor, including its full duality
comparison. Neither compact test object needs to carry a form. -/
theorem source_isometry_translates_core_pairing_block
    (I : DualityFunctor D E) (P : DualityFunctor D D) (Q : DualityFunctor E E)
    (α : (P.comp I).CompatibleIso (I.comp Q))
    (A : E.Form) (e : A.Isometry (Q.mapForm A))
    {B C₀ : C} (a : I.functor.obj C₀ ⟶ A.obj) (b : I.functor.obj B ⟶ A.obj)
    (z : C₀ ⟶ D.obj B)
    (hz : I.functor.map z ≫ (I.compare B).hom =
      a ≫ A.pairing.hom ≫ E.map b) :
    translatedCoreClass I P Q α A e a ≫ A.pairing.hom ≫
        E.map (translatedCoreClass I P Q α A e b) =
      I.functor.map (P.functor.map z ≫ (P.compare B).hom) ≫
        (I.compare (P.functor.obj B)).hom := by
  have he : e.iso.inv ≫ A.pairing.hom ≫ E.map e.iso.inv = (Q.mapForm A).pairing.hom := by
    have h := congrArg (fun w => e.iso.inv ≫ w ≫ E.map e.iso.inv) e.preserves
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, ← E.map_comp,
      Iso.inv_hom_id, E.map_id, Category.comp_id] using h.symm
  have hmid : (I.comp Q).functor.map z ≫ ((I.comp Q).compare B).hom =
      Q.functor.map a ≫ (Q.mapForm A).pairing.hom ≫ E.map (Q.functor.map b) := by
    change Q.functor.map (I.functor.map z) ≫
      (Q.functor.map (I.compare B).hom ≫ (Q.compare (I.functor.obj B)).hom) = _
    rw [← Category.assoc, ← Q.functor.map_comp, hz]
    exact (map_pairing_block Q A a b).symm
  have hc : (α.iso.app C₀).hom ≫
      (I.comp Q).functor.map z ≫ ((I.comp Q).compare B).hom ≫ E.map (α.iso.app B).hom =
        (P.comp I).functor.map z ≫ ((P.comp I).compare B).hom := by
    rw [← Category.assoc]
    erw [← α.iso.hom.naturality z]
    simp only [Category.assoc]
    erw [α.coherent B]
  calc
    _ = (α.iso.app C₀).hom ≫
        (Q.functor.map a ≫ (Q.mapForm A).pairing.hom ≫ E.map (Q.functor.map b)) ≫
          E.map (α.iso.app B).hom := by
      simp only [translatedCoreClass, E.map_comp, Category.assoc]
      rw [reassoc_of% he]
    _ = (α.iso.app C₀).hom ≫
        ((I.comp Q).functor.map z ≫ ((I.comp Q).compare B).hom) ≫
          E.map (α.iso.app B).hom :=
      congrArg (fun w => (α.iso.app C₀).hom ≫ w ≫ E.map (α.iso.app B).hom) hmid.symm
    _ = (P.comp I).functor.map z ≫ ((P.comp I).compare B).hom := by
      simpa only [Category.assoc] using hc
    _ = _ := by
      rw [I.functor.map_comp]
      change I.functor.map (P.functor.map z) ≫
        (I.functor.map (P.compare B).hom ≫ (I.compare (P.functor.obj B)).hom) = _
      exact (Category.assoc _ _ _).symm

end
end Submission.hs304_concrete_character_measures.Descent
