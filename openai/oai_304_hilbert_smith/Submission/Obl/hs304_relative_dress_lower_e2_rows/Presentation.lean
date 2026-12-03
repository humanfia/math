import Submission.Obl.hs304_relative_dress_lower_e2_rows.ModelColumns

/-! Transport of the explicit Dress model through the presentation in the frozen statement. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (V : SimplicialObject TopCat.{0})
    (e : ∀ a : SimplexCategoryᵒᵖ, V.obj a ≃ₜ DressModel.RowSpace p a.unop)
    (he : ∀ (a c : SimplexCategoryᵒᵖ) (f : a ⟶ c) (x : V.obj a),
      (e c (V.map f x)).val = (e a x).val.comp (SimplexCategory.toTop₀.map f.unop).hom)

/-- Restriction-compatible presentation homeomorphisms give a simplicial isomorphism. -/
def rowPresentationIso : V ≅ DressModel.rowSpaces p :=
  NatIso.ofComponents (fun a => TopCat.isoOfHomeo (e a)) (by
    intro a c f
    ext x : 1
    exact Subtype.ext (he a c f x))

/-- The presentation isomorphism respects the common-value projection. -/
theorem rowPresentationIso_projection
    (ε : V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of B))
    (hε : ∀ (a : SimplexCategoryᵒᵖ) (x : V.obj a)
      (y : SimplexCategory.toTop₀.obj a.unop), ε.app a x = p ((e a x).val y)) :
    (rowPresentationIso p V e he).hom ≫ DressModel.rowProjection p = ε := by
  ext a x
  exact (hε a x _).symm

/-- The functor forming the two chain directions, with singular degree outside. -/
def dressPresentationFunctor (R : Type) [Ring R] :
    SimplicialObject TopCat.{0} ⥤
      HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ TopCat.{0} (ChainComplex (ModuleCat.{0} R) ℕ)).obj
    (DressModel.chains R) ⋙
    AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} R) ℕ) ⋙
    HomologicalComplex₂.flipFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)

/-- The horizontal cone is unchanged by a compatible presentation. -/
def presentationConeIso (R : Type) [Ring R]
    (ε : V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of B))
    (hε : ∀ (a : SimplexCategoryᵒᵖ) (x : V.obj a)
      (y : SimplexCategory.toTop₀.obj a.unop), ε.app a x = p ((e a x).val y)) :
    homotopyCofiber ((dressPresentationFunctor R).map ε) ≅ DressModel.relativeDress R p := by
  let F := dressPresentationFunctor R
  refine homotopyCofiber.mapArrowIso (F.map ε) (F.map (DressModel.rowProjection p))
    (fun j => ⟨j + 1, rfl⟩)
    (Arrow.isoMk (F.mapIso (rowPresentationIso p V e he)) (Iso.refl _) ?_)
  change F.map (rowPresentationIso p V e he).hom ≫ F.map (DressModel.rowProjection p) =
    F.map ε ≫ 𝟙 _
  rw [Category.comp_id, ← F.map_comp, rowPresentationIso_projection p V e he ε hε]

end Submission.Obl.hs304_relative_dress_lower_e2_rows
