-- Adapted from: here:o008
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace Submission.Lib.LocalizationCoproducts

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
  [W.HasLeftCalculusOfFractions] [W.HasRightCalculusOfFractions]
  {J : Type w} [HasCoproductsOfShape J C]
  (hsum : ∀ {X Y : J → C} (s : ∀ j, X j ⟶ Y j),
    (∀ j, W (s j)) → IsIso (L.map (Limits.Sigma.map s)))

include W hsum

/-- Coproduct injections remain jointly epic after a localization admitting both calculi of
fractions, provided coproducts of denominators are inverted. -/
lemma localization_coproduct_hom_ext (X : J → C) (Y : C)
    (f g : L.obj (∐ X) ⟶ L.obj Y)
    (h : ∀ j, L.map (Limits.Sigma.ι X j) ≫ f = L.map (Limits.Sigma.ι X j) ≫ g) : f = g := by
  obtain ⟨φ, rfl, rfl⟩ := Localization.exists_leftFraction₂ L W f g
  have h' (j : J) : L.map (Limits.Sigma.ι X j ≫ φ.f) =
      L.map (Limits.Sigma.ι X j ≫ φ.f') := by
    simpa only [Functor.map_comp, MorphismProperty.LeftFraction.map,
      MorphismProperty.LeftFraction₂.fst, MorphismProperty.LeftFraction₂.snd,
      assoc, IsIso.inv_hom_id, comp_id]
      using congrArg (fun a => a ≫ L.map φ.s) (h j)
  choose T s hs heq using fun j =>
    (MorphismProperty.map_eq_iff_precomp L W _ _).1 (h' j)
  have : IsIso (L.map (Limits.Sigma.map s)) := hsum s hs
  have he : Limits.Sigma.map s ≫ φ.f = Limits.Sigma.map s ≫ φ.f' := by
    apply Limits.Sigma.hom_ext
    intro j
    simpa only [Limits.Sigma.ι_map_assoc, assoc] using heq j
  apply (cancel_mono (L.map φ.s)).1
  simp only [MorphismProperty.LeftFraction.map,
    MorphismProperty.LeftFraction₂.fst, MorphismProperty.LeftFraction₂.snd,
    assoc, IsIso.inv_hom_id, comp_id]
  apply (cancel_epi (L.map (Limits.Sigma.map s))).1
  simpa only [← L.map_comp] using congrArg L.map he

/-- Maps from localized summands to a localized object assemble to a map from the
localized coproduct. -/
lemma localization_coproduct_exists_desc (X : J → C) (Y : C)
    (f : ∀ j, L.obj (X j) ⟶ L.obj Y) :
    ∃ g : L.obj (∐ X) ⟶ L.obj Y, ∀ j, L.map (Limits.Sigma.ι X j) ≫ g = f j := by
  choose φ hφ using fun j => Localization.exists_rightFraction L W (f j)
  let s := Limits.Sigma.map (fun j => (φ j).s)
  have : IsIso (L.map s) := hsum _ (fun j => (φ j).hs)
  refine ⟨inv (L.map s) ≫ L.map (Limits.Sigma.desc (fun j => (φ j).f)), fun j => ?_⟩
  apply (cancel_epi (L.map (φ j).s)).1
  calc
    L.map (φ j).s ≫ L.map (Limits.Sigma.ι X j) ≫
        (inv (L.map s) ≫ L.map (Limits.Sigma.desc (fun j => (φ j).f))) =
      L.map (Limits.Sigma.ι (fun j => (φ j).X') j) ≫
        L.map s ≫ inv (L.map s) ≫ L.map (Limits.Sigma.desc (fun j => (φ j).f)) := by
          rw [← L.map_comp_assoc, ← Limits.Sigma.ι_map (fun j => (φ j).s) j, L.map_comp]
          simp only [assoc]
          rfl
    _ = L.map (φ j).f := by simp [← L.map_comp]
    _ = L.map (φ j).s ≫ f j := by
      rw [hφ j, MorphismProperty.RightFraction.map_s_comp_map]

/-- Arbitrary targets can be replaced by objects in the essential image. -/
lemma localization_coproduct_exists_desc' (X : J → C) (Y : D)
    (f : ∀ j, L.obj (X j) ⟶ Y) :
    ∃ g : L.obj (∐ X) ⟶ Y, ∀ j, L.map (Limits.Sigma.ι X j) ≫ g = f j := by
  have := Localization.essSurj L W
  let e := L.objObjPreimageIso Y
  obtain ⟨g, hg⟩ := localization_coproduct_exists_desc L W hsum X (L.objPreimage Y)
    (fun j => f j ≫ e.inv)
  refine ⟨g ≫ e.hom, fun j => ?_⟩
  rw [← assoc, hg j]
  simp

/-- Arbitrary coproducts descend through a localization with calculi of fractions when
coproducts of denominators are inverted. -/
def localizationCoproductIsColimit (X : J → C) :
    IsColimit (Cofan.mk (L.obj (∐ X)) (fun j => L.map (Limits.Sigma.ι X j))) := by
  have := Localization.essSurj L W
  let h := fun s : Cofan (fun j => L.obj (X j)) =>
    localization_coproduct_exists_desc' L W hsum X s.pt s.inj
  refine Cofan.IsColimit.mk _ (fun s => (h s).choose) (fun s j => (h s).choose_spec j) ?_
  intro s m hm
  apply (cancel_mono (L.objObjPreimageIso s.pt).inv).1
  apply localization_coproduct_hom_ext L W hsum
  intro j
  change L.map (Limits.Sigma.ι X j) ≫ m ≫ _ =
    L.map (Limits.Sigma.ι X j) ≫ (h s).choose ≫ _
  change ∀ j, L.map (Limits.Sigma.ι X j) ≫ m = s.inj j at hm
  rw [← assoc, ← assoc, hm j, (h s).choose_spec j]

lemma localization_preservesCoproducts : PreservesColimitsOfShape (Discrete J) L := by
  have (X : J → C) : PreservesColimit (Discrete.functor X) L :=
    preservesColimit_of_preserves_colimit_cocone (colimit.isColimit _) <|
      (Cofan.isColimitMapCoconeEquiv L X (colimit.cocone _)).symm
        (localizationCoproductIsColimit L W hsum X)
  exact preservesColimitsOfShape_of_discrete L

end Submission.Lib.LocalizationCoproducts
