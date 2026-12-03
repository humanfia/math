-- Adapted from: here:o218
-- Exact translated dualities and functors developed by session x0781, commits 828c5b3 and 5ee4cc1.
import Submission.Lib.HS304TranslatedDuality.TranslatedFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304TranslatedDuality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
  {A : Type u₃} [Category.{v₃} A] [HasShift A ℤ] [Preadditive A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [HasZeroObject A] [Pretriangulated A]
  {D : Duality C} {E : Duality B} {H : Duality A}

/-- A shift-compatible comparison retains its pairing compatibility after
translation. The compatibility with shifts is an explicit premise. -/
def translatedCompatibleIso (hD : D.IsExact) (hE : E.IsExact)
    (F G : ExactDualityFunctor D E)
    (e : DualityFunctor.CompatibleIso F.toDualityFunctor G.toDualityFunctor)
    (he : letI := F.commShift; letI := G.commShift;
      NatTrans.CommShift e.iso.hom ℤ) :
    DualityFunctor.CompatibleIso (translatedFunctor hD hE F).toDualityFunctor
      (translatedFunctor hD hE G).toDualityFunctor where
  iso := e.iso
  coherent := by
    let := F.commShift
    let := G.commShift
    let := he
    intro X
    change e.iso.hom.app ((D.obj X)⟦(1 : ℤ)⟧) ≫
      (translatedComparison G).hom.app (op X) ≫
        (E.map (e.iso.hom.app X))⟦(1 : ℤ)⟧' =
      (translatedComparison F).hom.app (op X)
    rw [translatedComparison_hom_app, translatedComparison_hom_app]
    have hs := NatTrans.shift_app_comm e.iso.hom (1 : ℤ) (D.obj X)
    have hc := congrArg (shiftFunctor B (1 : ℤ)).map (e.coherent X)
    calc
      _ = (F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X) ≫
          (e.iso.hom.app (D.obj X))⟦(1 : ℤ)⟧' ≫
            ((G.toDualityFunctor.compare X).hom)⟦(1 : ℤ)⟧' ≫
              (E.map (e.iso.hom.app X))⟦(1 : ℤ)⟧' := by
        simpa only [Category.assoc] using
          congrArg (fun z => z ≫ ((G.toDualityFunctor.compare X).hom)⟦(1 : ℤ)⟧' ≫
            (E.map (e.iso.hom.app X))⟦(1 : ℤ)⟧') hs.symm
      _ = _ := by
        simpa only [Iso.app_hom, Functor.map_comp, Category.assoc] using
          congrArg (fun z => (F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X) ≫ z) hc

/-- A shift-compatible identity comparison remains an identity comparison
for the neighboring duality. -/
def translatedIdentityComparison (hD : D.IsExact) (F : ExactDualityFunctor D D)
    (e : DualityFunctor.IdentityComparison F.toDualityFunctor)
    (he : letI := F.commShift; NatTrans.CommShift e.iso.hom ℤ) :
    DualityFunctor.IdentityComparison (translatedFunctor hD hD F).toDualityFunctor where
  iso := e.iso
  coherent := by
    let := F.commShift
    let := he
    intro X
    change e.iso.hom.app ((D.obj X)⟦(1 : ℤ)⟧) ≫
      (D.map (e.iso.hom.app X))⟦(1 : ℤ)⟧' = (translatedComparison F).hom.app (op X)
    rw [translatedComparison_hom_app]
    have hs := NatTrans.shift_app_comm e.iso.hom (1 : ℤ) (D.obj X)
    simp only [Functor.commShiftIso_id_hom_app, Functor.id_obj, Category.comp_id] at hs
    have hc := congrArg (shiftFunctor C (1 : ℤ)).map (e.coherent X)
    calc
      _ = ((F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X) ≫
          (e.iso.hom.app (D.obj X))⟦(1 : ℤ)⟧') ≫
            (D.map (e.iso.hom.app X))⟦(1 : ℤ)⟧' := by rw [hs]
      _ = _ := by
        simpa only [Iso.app_hom, Functor.map_comp, Category.assoc] using
          congrArg (fun z => (F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X) ≫ z) hc

/-- Translation respects composition when the comparison of underlying
exact functors respects shifts. -/
def translatedCompositionComparison (hD : D.IsExact) (hE : E.IsExact) (hH : H.IsExact)
    (F : ExactDualityFunctor D E) (G : ExactDualityFunctor E H)
    (K : ExactDualityFunctor D H)
    (e : DualityFunctor.CompositionComparison F.toDualityFunctor G.toDualityFunctor
      K.toDualityFunctor)
    (he : letI := F.commShift; letI := G.commShift; letI := K.commShift;
      NatTrans.CommShift e.iso.hom ℤ) :
    DualityFunctor.CompositionComparison (translatedFunctor hD hE F).toDualityFunctor
      (translatedFunctor hE hH G).toDualityFunctor
      (translatedFunctor hD hH K).toDualityFunctor where
  iso := e.iso
  coherent := by
    let := F.commShift
    let := G.commShift
    let := K.commShift
    let := he
    intro X
    change e.iso.hom.app ((D.obj X)⟦(1 : ℤ)⟧) ≫
      (translatedComparison K).hom.app (op X) ≫
        (H.map (e.iso.hom.app X))⟦(1 : ℤ)⟧' =
      G.functor.map ((translatedComparison F).hom.app (op X)) ≫
        (translatedComparison G).hom.app (op (F.functor.obj X))
    rw [translatedComparison_hom_app, translatedComparison_hom_app,
      translatedComparison_hom_app, Functor.map_comp]
    have hs := NatTrans.shift_app_comm e.iso.hom (1 : ℤ) (D.obj X)
    rw [Functor.commShiftIso_comp_hom_app] at hs
    have hc := congrArg (shiftFunctor A (1 : ℤ)).map (e.coherent X)
    have hn := G.functor.commShiftIso_hom_naturality (F.toDualityFunctor.compare X).hom (1 : ℤ)
    calc
      _ = (G.functor.map ((F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X)) ≫
          (G.functor.commShiftIso (1 : ℤ)).hom.app (F.functor.obj (D.obj X))) ≫
          (e.iso.hom.app (D.obj X))⟦(1 : ℤ)⟧' ≫
          ((K.toDualityFunctor.compare X).hom)⟦(1 : ℤ)⟧' ≫
          (H.map (e.iso.hom.app X))⟦(1 : ℤ)⟧' := by
        simpa only [Category.assoc] using
          congrArg (fun z => z ≫ ((K.toDualityFunctor.compare X).hom)⟦(1 : ℤ)⟧' ≫
            (H.map (e.iso.hom.app X))⟦(1 : ℤ)⟧') hs.symm
      _ = G.functor.map ((F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X)) ≫
          (G.functor.commShiftIso (1 : ℤ)).hom.app (F.functor.obj (D.obj X)) ≫
            (G.functor.map (F.toDualityFunctor.compare X).hom)⟦(1 : ℤ)⟧' ≫
              ((G.toDualityFunctor.compare (F.functor.obj X)).hom)⟦(1 : ℤ)⟧' := by
        simpa only [Iso.app_hom, Functor.map_comp, Category.assoc] using
          congrArg (fun z => G.functor.map
            ((F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X)) ≫
            (G.functor.commShiftIso (1 : ℤ)).hom.app (F.functor.obj (D.obj X)) ≫ z) hc
      _ = _ := by
        simpa only [Category.assoc] using
          congrArg (fun z => G.functor.map
            ((F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X)) ≫ z ≫
            ((G.toDualityFunctor.compare (F.functor.obj X)).hom)⟦(1 : ℤ)⟧') hn.symm

end

end Submission.Lib.HS304TranslatedDuality
