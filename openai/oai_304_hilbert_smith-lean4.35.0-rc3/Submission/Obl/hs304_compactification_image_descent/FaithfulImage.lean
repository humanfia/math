import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compactification_image_descent

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

section Categories
variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]

/-- A functor whose composite with a fully faithful functor is fully faithful
is fully faithful on that functor's essential image. -/
theorem map_bijective_on_essImage (O : A ⥤ B) (K : B ⥤ C)
    (hO : O.FullyFaithful) (hOK : (O ⋙ K).FullyFaithful)
    {X Y : B} (hX : O.essImage X) (hY : O.essImage Y) :
    Function.Bijective (K.map : (X ⟶ Y) → _) := by
  rcases hX with ⟨x, ⟨e⟩⟩
  rcases hY with ⟨y, ⟨f⟩⟩
  let t : (X ⟶ Y) ≃ (K.obj X ⟶ K.obj Y) :=
    ((Iso.homCongr e.symm f.symm).trans
      (hO.homEquiv.symm.trans hOK.homEquiv)).trans
        (Iso.homCongr (K.mapIso e) (K.mapIso f))
  have ht : (K.map : (X ⟶ Y) → _) = t := by
    funext a
    change K.map a = K.map e.inv ≫
      K.map (O.map (hO.preimage (e.hom ≫ a ≫ f.inv))) ≫ K.map f.hom
    rw [hO.map_preimage]
    simp only [← K.map_comp, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [ht]
  exact t.bijective

end Categories

section Duality
variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {T : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} T]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive T]
  [HasShift A ℤ] [HasShift B ℤ] [HasShift C ℤ] [HasShift T ℤ]
  {D : Duality A} {E : Duality B} {H : Duality C} {J : Duality T}

/-- The essential image of a duality-preserving functor is stable under duality. -/
theorem essImage_dual (O : DualityFunctor D E) {X : B}
    (hX : O.functor.essImage X) : O.functor.essImage (E.obj X) := by
  rcases hX with ⟨x, ⟨e⟩⟩
  exact ⟨D.obj x, ⟨O.compare x ≪≫ E.functor.mapIso e.op.symm⟩⟩

/-- Pairing comparisons can be lifted through a functor which is fully faithful
on a duality-stable essential image. The functor need not be fully faithful
on the entire target category. -/
noncomputable def liftCompatibleIsoOnImage
    (O : DualityFunctor D E) (K : DualityFunctor E J)
    (hO : O.functor.FullyFaithful) (hOK : (O.functor ⋙ K.functor).FullyFaithful)
    (F G : DualityFunctor H E)
    (hF : ∀ X : C, O.functor.essImage (F.functor.obj X))
    (hG : ∀ X : C, O.functor.essImage (G.functor.obj X))
    (c : DualityFunctor.CompatibleIso (F.comp K) (G.comp K)) :
    DualityFunctor.CompatibleIso F G := by
  let φ {X Y : B} (hX : O.functor.essImage X) (hY : O.functor.essImage Y) :
      (K.functor.obj X ⟶ K.functor.obj Y) ≃ (X ⟶ Y) :=
    (Equiv.ofBijective K.functor.map
      (map_bijective_on_essImage O.functor K.functor hO hOK hX hY)).symm
  have hφ {X Y : B} (hX : O.functor.essImage X) (hY : O.functor.essImage Y)
      (a : K.functor.obj X ⟶ K.functor.obj Y) : K.functor.map (φ hX hY a) = a :=
    (Equiv.ofBijective K.functor.map
      (map_bijective_on_essImage O.functor K.functor hO hOK hX hY)).apply_symm_apply a
  have hinj {X Y : B} (hX : O.functor.essImage X) (hY : O.functor.essImage Y) :
      Function.Injective (K.functor.map : (X ⟶ Y) → _) :=
    (map_bijective_on_essImage O.functor K.functor hO hOK hX hY).injective
  let q : ∀ X : C, F.functor.obj X ≅ G.functor.obj X := fun X =>
    { hom := φ (hF X) (hG X) (c.iso.app X).hom
      inv := φ (hG X) (hF X) (c.iso.app X).inv
      hom_inv_id := by
        apply hinj (hF X) (hF X)
        rw [K.functor.map_comp, hφ (hF X) (hG X), hφ (hG X) (hF X), K.functor.map_id]
        exact (c.iso.app X).hom_inv_id
      inv_hom_id := by
        apply hinj (hG X) (hG X)
        rw [K.functor.map_comp, hφ (hG X) (hF X), hφ (hF X) (hG X), K.functor.map_id]
        exact (c.iso.app X).inv_hom_id }
  let t : F.functor ≅ G.functor := NatIso.ofComponents q (by
    intro X Y a
    apply hinj (hF X) (hG Y)
    simp only [Functor.map_comp]
    change K.functor.map (F.functor.map a) ≫
      K.functor.map (φ (hF Y) (hG Y) (c.iso.app Y).hom) =
        K.functor.map (φ (hF X) (hG X) (c.iso.app X).hom) ≫
          K.functor.map (G.functor.map a)
    rw [hφ (hF Y) (hG Y), hφ (hF X) (hG X)]
    exact c.iso.hom.naturality a)
  have ht (X : C) : K.functor.map (t.app X).hom = (c.iso.app X).hom :=
    hφ (hF X) (hG X) (c.iso.app X).hom
  refine { iso := t, coherent := ?_ }
  intro X
  apply hinj (hF (H.obj X)) (essImage_dual O (hF X))
  apply (cancel_mono (K.compare (F.functor.obj X)).hom).1
  simp only [Functor.map_comp, Category.assoc]
  rw [K.naturality (t.app X).hom]
  have hc := c.coherent X
  change (c.iso.app (H.obj X)).hom ≫
    (K.functor.map (G.compare X).hom ≫ (K.compare (G.functor.obj X)).hom) ≫
      J.map (c.iso.app X).hom =
        K.functor.map (F.compare X).hom ≫ (K.compare (F.functor.obj X)).hom at hc
  simpa only [Category.assoc, ht] using hc

end Duality

end Submission.Obl.hs304_compactification_image_descent
