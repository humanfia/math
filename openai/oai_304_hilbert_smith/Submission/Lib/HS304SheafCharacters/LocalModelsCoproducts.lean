-- Adapted from: here:o004
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Coproduct preservation from local target models

A functor preserves coproducts if every target is isomorphic to a local
model and the functor is bijective on morphisms into every such model.
This is the universal-property argument used for derived localization.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D]

/-- A preserved coproduct exists in the target as soon as it exists in
the source. -/
theorem hasCoproduct_of_preservesCoproduct (Q : C ⥤ D) {ι : Type*}
    (F : ι → C) [HasCoproduct F] [PreservesColimit (Discrete.functor F) Q] :
    HasCoproduct (fun i => Q.obj (F i)) := by
  have : HasColimit (Discrete.functor F ⋙ Q) :=
    ⟨⟨⟨_, isColimitOfPreserves Q (coproductIsCoproduct F)⟩⟩⟩
  exact hasColimit_of_iso (Discrete.compNatIsoDiscrete F Q).symm

/-- Target local models suffice to preserve an arbitrary existing
coproduct; no coproduct in the target is assumed in advance. -/
def coproduct_isColimit_of_localModels (Q : C ⥤ D) (P : C → Prop)
    (hmodels : ∀ Y : D, ∃ Z : C, P Z ∧ Nonempty (Q.obj Z ≅ Y))
    (hbij : ∀ (A Z : C), P Z → Function.Bijective (Q.map : (A ⟶ Z) → _))
    {ι : Type*} (F : ι → C) [HasCoproduct F] :
    IsColimit (Cofan.mk (Q.obj (∐ F)) (fun i => Q.map (Sigma.ι F i))) := by
  choose Z hZ e using hmodels
  let E (Y : D) : Q.obj (Z Y) ≅ Y := (e Y).some
  let lift (s : Cofan (fun i => Q.obj (F i))) (i : ι) : F i ⟶ Z s.pt :=
    (hbij (F i) (Z s.pt) (hZ s.pt)).surjective (s.ι.app ⟨i⟩ ≫ (E s.pt).inv) |>.choose
  have hlift (s : Cofan (fun i => Q.obj (F i))) (i : ι) :
      Q.map (lift s i) = s.ι.app ⟨i⟩ ≫ (E s.pt).inv :=
    (hbij (F i) (Z s.pt) (hZ s.pt)).surjective (s.ι.app ⟨i⟩ ≫ (E s.pt).inv) |>.choose_spec
  refine Cofan.IsColimit.mk _
    (fun s => Q.map (Sigma.desc (lift s)) ≫ (E s.pt).hom) ?_ ?_
  · intro s i
    change Q.map (Sigma.ι F i) ≫ (Q.map (Sigma.desc (lift s)) ≫ (E s.pt).hom) = s.ι.app ⟨i⟩
    rw [← Category.assoc, ← Q.map_comp, Sigma.ι_comp_desc, hlift, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · intro s m hm
    change ∀ i : ι, Q.map (Sigma.ι F i) ≫ m = s.ι.app ⟨i⟩ at hm
    obtain ⟨u, hu⟩ := (hbij (∐ F) (Z s.pt) (hZ s.pt)).surjective
      (m ≫ (E s.pt).inv)
    have hdesc : u = Sigma.desc (lift s) := by
      apply Sigma.hom_ext
      intro i
      apply (hbij (F i) (Z s.pt) (hZ s.pt)).injective
      rw [Q.map_comp, hu, ← Category.assoc, hm, Sigma.ι_comp_desc, hlift]
    rw [← hdesc, hu, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A functor with enough local target models preserves existing coproducts. -/
theorem preservesCoproduct_of_localModels (Q : C ⥤ D) (P : C → Prop)
    (hmodels : ∀ Y : D, ∃ Z : C, P Z ∧ Nonempty (Q.obj Z ≅ Y))
    (hbij : ∀ (A Z : C), P Z → Function.Bijective (Q.map : (A ⟶ Z) → _))
    {ι : Type*} (F : ι → C) [HasCoproduct F] :
    PreservesColimit (Discrete.functor F) Q := by
  apply preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct F)
  exact (isColimitMapCoconeCofanMkEquiv Q F (Sigma.ι F)).symm
    (coproduct_isColimit_of_localModels Q P hmodels hbij F)

end

end Submission.Lib.HS304SheafCharacters
