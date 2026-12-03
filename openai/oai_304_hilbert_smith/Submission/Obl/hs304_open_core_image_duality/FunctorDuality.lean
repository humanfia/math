-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/FunctorDuality.lean. Earlier source credits are retained below.
import Submission.Lib.HS304SheafWitt.Forms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_open_core_image_duality

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  {A : Type u₃} [Category.{v₃} A] [Preadditive A] [HasShift A ℤ]
  {D : Duality C} {E : Duality B} {H : Duality A}

noncomputable section

/-- Change the underlying functor by a natural isomorphism, keeping its pairing. -/
abbrev transportDualityFunctor (G : DualityFunctor D E) (F : C ⥤ B)
    (a : F ≅ G.functor) : DualityFunctor D E where
  functor := F
  comparison := NatIso.ofComponents
    (fun X => a.app (D.obj X.unop) ≪≫ G.compare X.unop ≪≫
      E.functor.mapIso (a.app X.unop).op) (by
    intro X Y f
    change F.map (D.map f.unop) ≫
        ((a.app (D.obj Y.unop)).hom ≫ (G.compare Y.unop).hom ≫
          E.map (a.app Y.unop).hom) =
      ((a.app (D.obj X.unop)).hom ≫ (G.compare X.unop).hom ≫
          E.map (a.app X.unop).hom) ≫ E.map (F.map f.unop)
    calc
      _ = (a.app (D.obj X.unop)).hom ≫
          (G.functor.map (D.map f.unop) ≫ (G.compare Y.unop).hom) ≫
            E.map (a.app Y.unop).hom := by
        simp only [Category.assoc, Iso.app_hom, a.hom.naturality_assoc]
      _ = (a.app (D.obj X.unop)).hom ≫
          ((G.compare X.unop).hom ≫ E.map (G.functor.map f.unop)) ≫
            E.map (a.app Y.unop).hom := by rw [G.naturality]
      _ = _ := by
        simp only [Category.assoc, ← E.map_comp, Iso.app_hom, a.hom.naturality])
  coherent := by
    intro X
    change F.map (D.eta X).hom ≫
        ((a.app (D.obj (D.obj X))).hom ≫ (G.compare (D.obj X)).hom ≫
          E.map (a.app (D.obj X)).hom) =
      (E.eta (F.obj X)).hom ≫
        E.map ((a.app (D.obj X)).hom ≫ (G.compare X).hom ≫ E.map (a.app X).hom)
    calc
      _ = (a.app X).hom ≫
          (G.functor.map (D.eta X).hom ≫ (G.compare (D.obj X)).hom) ≫
            E.map (a.app (D.obj X)).hom := by
        simp only [Category.assoc, Iso.app_hom, a.hom.naturality_assoc]
      _ = (a.app X).hom ≫
          ((E.eta (G.functor.obj X)).hom ≫ E.map (G.compare X).hom) ≫
            E.map (a.app (D.obj X)).hom := by rw [G.coherent]
      _ = _ := by
        simp only [Duality.map_comp, Category.assoc]
        have h : (a.app X).hom ≫ (E.eta (G.functor.obj X)).hom =
            (E.eta (F.obj X)).hom ≫ E.map (E.map (a.app X).hom) :=
          E.bidual.hom.naturality (a.app X).hom
        rw [← Category.assoc (a.app X).hom, h, Category.assoc]

/-- The original isomorphism preserves the transported pairing. -/
def transportDualityFunctorComparison (G : DualityFunctor D E) (F : C ⥤ B)
    (a : F ≅ G.functor) :
    DualityFunctor.CompatibleIso (transportDualityFunctor G F a) G where
  iso := a
  coherent _ := rfl

variable (J : DualityFunctor E H) (hJ : J.functor.FullyFaithful)
  (F : C ⥤ B) (G : DualityFunctor D H)
  (a : F ⋙ J.functor ≅ G.functor)

/-- The comparison reflected through a fully faithful duality functor. -/
def reflectedComparison (X : C) : F.obj (D.obj X) ≅ E.obj (F.obj X) :=
  hJ.preimageIso ((transportDualityFunctor G (F ⋙ J.functor) a).compare X ≪≫
    (J.compare (F.obj X)).symm)

@[reassoc]
theorem reflectedComparison_map (X : C) :
    J.functor.map (reflectedComparison J hJ F G a X).hom ≫
      (J.compare (F.obj X)).hom =
        ((transportDualityFunctor G (F ⋙ J.functor) a).compare X).hom := by
  simp only [reflectedComparison, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A duality comparison can be reflected through a fully faithful functor. -/
abbrev reflectDualityFunctor : DualityFunctor D E where
  functor := F
  comparison := NatIso.ofComponents (fun X => reflectedComparison J hJ F G a X.unop) (by
    intro X Y f
    change F.map (D.map f.unop) ≫ (reflectedComparison J hJ F G a Y.unop).hom =
      (reflectedComparison J hJ F G a X.unop).hom ≫ E.map (F.map f.unop)
    apply hJ.map_injective
    apply (cancel_mono (J.compare (F.obj Y.unop)).hom).mp
    simp only [Functor.map_comp, Category.assoc, reflectedComparison_map]
    change (transportDualityFunctor G (F ⋙ J.functor) a).functor.map (D.map f.unop) ≫
      ((transportDualityFunctor G (F ⋙ J.functor) a).compare Y.unop).hom = _
    rw [(transportDualityFunctor G (F ⋙ J.functor) a).naturality f.unop]
    rw [J.naturality (F.map f.unop), ← Category.assoc,
      reflectedComparison_map J hJ F G a X.unop]
    rfl)
  coherent := by
    intro X
    change F.map (D.eta X).hom ≫ (reflectedComparison J hJ F G a (D.obj X)).hom =
      (E.eta (F.obj X)).hom ≫ E.map (reflectedComparison J hJ F G a X).hom
    apply hJ.map_injective
    apply (cancel_mono (J.compare (F.obj (D.obj X))).hom).mp
    simp only [Functor.map_comp, Category.assoc, reflectedComparison_map]
    change (transportDualityFunctor G (F ⋙ J.functor) a).functor.map (D.eta X).hom ≫
      ((transportDualityFunctor G (F ⋙ J.functor) a).compare (D.obj X)).hom = _
    rw [(transportDualityFunctor G (F ⋙ J.functor) a).coherent X]
    rw [← reflectedComparison_map J hJ F G a X]
    rw [H.map_comp, J.naturality, ← Category.assoc
      (J.functor.map (E.eta (F.obj X)).hom), J.coherent]
    simp only [Category.assoc]
    rfl

/-- Reflection preserves the prescribed comparison with the larger category. -/
def reflectDualityFunctorComparison :
    DualityFunctor.CompatibleIso
      ((reflectDualityFunctor J hJ F G a).comp J) G where
  iso := a
  coherent X := (reflectedComparison_map J hJ F G a X).symm

end
end Submission.Obl.hs304_open_core_image_duality
