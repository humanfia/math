import Submission.Lib.HS304SheafWitt.Forms

set_option autoImplicit false

namespace Submission.Obl.hs304_proper_germ_quotient_identity

open CategoryTheory
open Submission.Lib.HS304SheafWitt

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

/-- Pairing compatibility of two roof components is equivalent to an
equality of actual morphisms after applying the duality functor. -/
theorem pairing_roof_iff (H : DualityFunctor D D) (F : DualityFunctor D E)
    (A C₀ C₁ : C)
    (s₀ : C₀ ⟶ H.functor.obj A) (t₀ : C₀ ⟶ A)
    (s₁ : C₁ ⟶ H.functor.obj (D.obj A)) (t₁ : C₁ ⟶ D.obj A)
    (q₀ : F.functor.obj (H.functor.obj A) ⟶ F.functor.obj A)
    (q₁ : F.functor.obj (H.functor.obj (D.obj A)) ⟶ F.functor.obj (D.obj A))
    [IsIso (F.functor.map s₀)] [IsIso (F.functor.map s₁)]
    (hq₀ : F.functor.map s₀ ≫ q₀ = F.functor.map t₀)
    (hq₁ : F.functor.map s₁ ≫ q₁ = F.functor.map t₁) :
    (q₁ ≫ (F.compare A).hom ≫ E.map q₀ = (F.functor.map (H.compare A).hom ≫ (F.compare (H.functor.obj A)).hom)) ↔
      F.functor.map (t₁ ≫ D.map t₀) =
        F.functor.map (s₁ ≫ (H.compare A).hom ≫ D.map s₀) := by
  have hleft : F.functor.map s₁ ≫
      (q₁ ≫ (F.compare A).hom ≫ E.map q₀) ≫ E.map (F.functor.map s₀) =
      F.functor.map (t₁ ≫ D.map t₀) ≫ (F.compare C₀).hom := by
    simp only [Category.assoc]
    rw [reassoc_of% hq₁, ← E.map_comp, hq₀]
    simpa only [Functor.map_comp, Category.assoc] using
      congrArg (fun z => F.functor.map t₁ ≫ z) (F.naturality t₀).symm
  have hright : F.functor.map s₁ ≫ (F.functor.map (H.compare A).hom ≫ (F.compare (H.functor.obj A)).hom) ≫
      E.map (F.functor.map s₀) =
      F.functor.map (s₁ ≫ (H.compare A).hom ≫ D.map s₀) ≫
        (F.compare C₀).hom := by
    change F.functor.map s₁ ≫
      (F.functor.map (H.compare A).hom ≫ (F.compare (H.functor.obj A)).hom) ≫
        E.map (F.functor.map s₀) = _
    simpa only [Functor.map_comp, Category.assoc] using
      congrArg (fun z => F.functor.map s₁ ≫ F.functor.map (H.compare A).hom ≫ z)
        (F.naturality s₀).symm
  constructor
  · intro h
    apply (cancel_mono (F.compare C₀).hom).mp
    exact hleft.symm.trans ((congrArg (fun z =>
      F.functor.map s₁ ≫ z ≫ E.map (F.functor.map s₀)) h).trans hright)
  · intro h
    haveI : IsIso (E.map (F.functor.map s₀)) := by
      dsimp [Duality.map]
      infer_instance
    apply (cancel_epi (F.functor.map s₁)).mp
    apply (cancel_mono (E.map (F.functor.map s₀))).mp
    simpa only [Category.assoc] using hleft.trans
      ((congrArg (fun z => z ≫ (F.compare C₀).hom) h).trans hright.symm)

end Submission.Obl.hs304_proper_germ_quotient_identity
