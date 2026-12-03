/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/Model.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Mathlib

/- Adapted from the same-obligation explicit model by session x0377,
commit 1717ae0, Submission/Lib/HS304RelativeDress.lean. This owned module
allows direct assembly of o094 while library intake is unavailable. -/

/-!
# The relative Dress bicomplex

This module contains only explicit constructions. For a continuous map `p`,
`rowSpaces p` is the simplicial space of simplex maps into the total space
whose projection is constant. Singular chains in the other direction and
alternating face maps give the commuting bicomplex `dress R p`.

The base model uses the constant simplicial space on `B`; it is the Dress
model of the identity map after identifying constant maps with their values.
`relativeDress R p` is the horizontal homotopy cofiber of the projection.
The outer complex index is horizontal and the inner index is vertical.
No lifting, comparison, acyclicity, or spectral sequence theorem is assumed.

These constructions are shared by the relative rational model in o094 and
potential integral Dress constructions such as o099. They were written in
session x0377, following the row-space description discussed with x0331.
-/

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows.DressModel
noncomputable section
open CategoryTheory Opposite

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- The ordinary topological simplex, without a universe lift. -/
abbrev Simplex (n : SimplexCategory) := SimplexCategory.toTop₀.obj n

/-- Maps from a simplex whose projection is constant. -/
abbrev RowSpace (p : C(E, B)) (n : SimplexCategory) :=
  {f : C(Simplex n, E) // ∀ x y, p (f x) = p (f y)}

/-- Restriction along a simplex map preserves constant projection. -/
def restrictRow (p : C(E, B)) {n m : SimplexCategory} (f : n ⟶ m) :
    C(RowSpace p m, RowSpace p n) where
  toFun u := ⟨u.1.comp (SimplexCategory.toTop₀.map f).hom,
    fun _ _ => u.2 _ _⟩
  continuous_toFun := ((ContinuousMap.continuous_precomp _).comp
    continuous_subtype_val).subtype_mk _

/-- The simplicial space underlying the horizontal-row description. -/
def rowSpaces (p : C(E, B)) : SimplicialObject TopCat.{0} where
  obj n := TopCat.of (RowSpace p n.unop)
  map f := TopCat.ofHom (restrictRow p f.unop)
  map_id n := by
    ext u x
    simp [restrictRow]
  map_comp f g := by
    ext u x
    change u.1 ((SimplexCategory.toTop₀.map (g.unop ≫ f.unop)) x) =
      u.1 ((SimplexCategory.toTop₀.map f.unop)
        ((SimplexCategory.toTop₀.map g.unop) x))
    rw [Functor.map_comp]
    rfl

/-- The common value of the projected map. -/
def projectRow (p : C(E, B)) (n : SimplexCategory) : C(RowSpace p n, B) where
  toFun u := p (u.1 (Classical.choice (inferInstance : Nonempty (Simplex n))))
  continuous_toFun := p.continuous.comp
    ((continuous_eval_const _).comp continuous_subtype_val)

/-- Projection to the constant simplicial base space. -/
def rowProjection (p : C(E, B)) :
    rowSpaces p ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of B) where
  app n := TopCat.ofHom (projectRow p n.unop)
  naturality {n m} f := by
    ext u
    exact u.property _ _

/-- Unnormalised singular chains with coefficients in the regular module. -/
def chains (R : Type) [Ring R] : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
    (ModuleCat.of R R)

/-- The commuting first-quadrant Dress bicomplex. -/
def dress (R : Type) [Ring R] (p : C(E, B)) :
    HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  HomologicalComplex₂.flip
    ((AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} R) ℕ)).obj
      (rowSpaces p ⋙ chains R))

/-- The base bicomplex, constant in the vertical simplicial direction. -/
def baseDress (R : Type) [Ring R] (B : Type) [TopologicalSpace B] :
    HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  HomologicalComplex₂.flip
    ((AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} R) ℕ)).obj
      (((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of B)) ⋙ chains R))

/-- Projection of the Dress bicomplex to the base model. -/
def dressProjection (R : Type) [Ring R] (p : C(E, B)) : dress R p ⟶ baseDress R B :=
  (HomologicalComplex₂.flipFunctor (ModuleCat.{0} R)
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).map
    ((AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} R) ℕ)).map
      (Functor.whiskerRight (rowProjection p) (chains R)))

/-- The horizontal cone. Its shifted source term has horizontal degree one. -/
def relativeDress (R : Type) [Ring R] (p : C(E, B)) :
    HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  HomologicalComplex.homotopyCofiber (dressProjection R p)

end
end Submission.Obl.hs304_relative_dress_lower_e2_rows.DressModel
