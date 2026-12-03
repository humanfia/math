import Mathlib.CategoryTheory.Adjunction.Mates

namespace Submission.Obl.hs304_compact_cylinder_neutral.MateTransport

open CategoryTheory CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇

variable {A₀ : Type u₀} {B₀ : Type u₁} {C₀ : Type u₂} {D₀ : Type u₃}
  {A : Type u₄} {B : Type u₅} {C : Type u₆} {D : Type u₇}
  [Category.{v₀} A₀] [Category.{v₁} B₀] [Category.{v₂} C₀] [Category.{v₃} D₀]
  [Category.{v₄} A] [Category.{v₅} B] [Category.{v₆} C] [Category.{v₇} D]
  {L₀ : A₀ ⥤ B₀} {R₀ : B₀ ⥤ A₀} {M₀ : C₀ ⥤ D₀} {N₀ : D₀ ⥤ C₀}
  {L : A ⥤ B} {R : B ⥤ A} {M : C ⥤ D} {N : D ⥤ C}
  {F₀ : A₀ ⥤ C₀} {G₀ : B₀ ⥤ D₀} {F : A ⥤ C} {G : B ⥤ D}
  {QA : A₀ ⥤ A} {QB : B₀ ⥤ B} {QC : C₀ ⥤ C} {QD : D₀ ⥤ D}

/-- Mate transport through comparison transformations. The hypotheses are
exactly the unit compatibility for the two adjunctions and compatibility
of the square of right adjoints. No invertibility is needed for this identity. -/
theorem mate_fac (a₀ : L₀ ⊣ R₀) (b₀ : M₀ ⊣ N₀) (a : L ⊣ R) (b : M ⊣ N)
    (αL : QA ⋙ L ⟶ L₀ ⋙ QB) (βR : R₀ ⋙ QA ⟶ QB ⋙ R)
    (αM : QC ⋙ M ⟶ M₀ ⋙ QD) (βN : N₀ ⋙ QC ⟶ QD ⋙ N)
    (βF : F₀ ⋙ QC ⟶ QA ⋙ F) (βG : G₀ ⋙ QD ⟶ QB ⋙ G)
    (e₀ : R₀ ⋙ F₀ ⟶ G₀ ⋙ N₀) (e : R ⋙ F ⟶ G ⋙ N)
    (m₀ : F₀ ⋙ M₀ ⟶ L₀ ⋙ G₀) (m : F ⋙ M ⟶ L ⋙ G)
    (hL : ∀ X : A₀, a.unit.app (QA.obj X) ≫ R.map (αL.app X) =
      QA.map (a₀.unit.app X) ≫ βR.app (L₀.obj X))
    (hM : ∀ X : C₀, b.unit.app (QC.obj X) ≫ N.map (αM.app X) =
      QC.map (b₀.unit.app X) ≫ βN.app (M₀.obj X))
    (he : ∀ X : B₀, βF.app (R₀.obj X) ≫ F.map (βR.app X) ≫ e.app (QB.obj X) =
      QC.map (e₀.app X) ≫ βN.app (G₀.obj X) ≫ N.map (βG.app X))
    (hm₀ : ∀ X : A₀, F₀.map (a₀.unit.app X) ≫ e₀.app (L₀.obj X) =
      b₀.unit.app (F₀.obj X) ≫ N₀.map (m₀.app X))
    (hm : ∀ X : A, F.map (a.unit.app X) ≫ e.app (L.obj X) =
      b.unit.app (F.obj X) ≫ N.map (m.app X))
    (X : A₀) :
    M.map (βF.app X) ≫ m.app (QA.obj X) ≫ G.map (αL.app X) =
      αM.app (F₀.obj X) ≫ QD.map (m₀.app X) ≫ βG.app (L₀.obj X) := by
  apply (b.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_apply, Functor.map_comp]
  rw [b.unit_naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [← reassoc_of% (hm (QA.obj X))]
  erw [← e.naturality]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  rw [← F.map_comp_assoc, hL, F.map_comp]
  have hβF := βF.naturality (a₀.unit.app X)
  change QC.map (F₀.map (a₀.unit.app X)) ≫ βF.app (R₀.obj (L₀.obj X)) =
    βF.app X ≫ F.map (QA.map (a₀.unit.app X)) at hβF
  simp only [Category.assoc]
  rw [← reassoc_of% hβF]
  rw [he]
  rw [← QC.map_comp_assoc, hm₀, QC.map_comp, Category.assoc]
  have hβN := βN.naturality (m₀.app X)
  change QC.map (N₀.map (m₀.app X)) ≫ βN.app (G₀.obj (L₀.obj X)) =
    βN.app (M₀.obj (F₀.obj X)) ≫ N.map (QD.map (m₀.app X)) at hβN
  rw [reassoc_of% hβN, ← reassoc_of% (hM (F₀.obj X))]

end Submission.Obl.hs304_compact_cylinder_neutral.MateTransport
