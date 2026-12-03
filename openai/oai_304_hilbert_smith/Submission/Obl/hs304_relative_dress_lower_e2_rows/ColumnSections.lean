/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/ColumnSections.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.Transpose
import Submission.Obl.hs304_relative_dress_lower_e2_rows.SimplexInstances
import Submission.Obl.hs304_relative_dress_lower_e2_rows.SimplicialCoproduct
import Submission.Obl.hs304_relative_dress_lower_e2_rows.SingularColumns

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open scoped Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

scoped instance smallSimplexLocallyCompact (n : SimplexCategory) :
    LocallyCompactSpace (SimplexCategory.toTop₀.obj n) :=
  finiteSimplexLocallyCompactSpace (Fin (n.len + 1))

/-- The vertical simplicial set in a fixed horizontal degree of Dress's model. -/
def rowColumnSSet (p : C(E, B)) (s : ℕ) : SSet.{0} where
  obj n := (TopCat.toSSet.obj
    (TopCat.of (ConstantRowSpace p (SimplexCategory.toTop₀.obj n.unop)))).obj (op ⦋s⦌)
  map f := (TopCat.toSSet.map (TopCat.ofHom
    (constantRowPrecomp p (SimplexCategory.toTop₀.map f.unop).hom))).app (op ⦋s⦌)
  map_id n := by
    have h : TopCat.ofHom
        (constantRowPrecomp p (SimplexCategory.toTop₀.map (𝟙 n).unop).hom) =
        𝟙 (TopCat.of (ConstantRowSpace p (SimplexCategory.toTop₀.obj n.unop))) := by
      ext u x
      simp [constantRowPrecomp]
    rw [h, TopCat.toSSet.map_id]
    rfl
  map_comp f g := by
    have h : TopCat.ofHom
        (constantRowPrecomp p (SimplexCategory.toTop₀.map (f ≫ g).unop).hom) =
        TopCat.ofHom (constantRowPrecomp p (SimplexCategory.toTop₀.map f.unop).hom) ≫
          TopCat.ofHom (constantRowPrecomp p (SimplexCategory.toTop₀.map g.unop).hom) := by
      ext u x
      change u.1 ((SimplexCategory.toTop₀.map (g.unop ≫ f.unop)) x) =
        u.1 ((SimplexCategory.toTop₀.map f.unop)
          ((SimplexCategory.toTop₀.map g.unop) x))
      rw [SimplexCategory.toTop₀.map_comp]
      rfl
    rw [h, TopCat.toSSet.map_comp]
    rfl

/-- The family of singular simplicial sets of actual section spaces. -/
def sectionSingularFamily (p : C(E, B)) (s : ℕ)
    (σ : C(SimplexCategory.toTop₀.obj ⦋s⦌, B)) : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of (SectionSpace p σ))

/-- The row/section transpose, including the singular-set universe lifts. -/
def rowColumnSectionEquiv (p : C(E, B)) (s : ℕ) (n : SimplexCategoryᵒᵖ) :
    (rowColumnSSet p s).obj n ≃
      (sigmaSSet (sectionSingularFamily p s)).obj n :=
  (TopCat.toSSetObjEquiv _ (op ⦋s⦌)).trans
    ((rowSectionEquiv p (Classical.choice
      (inferInstance : Nonempty (SimplexCategory.toTop₀.obj n.unop)))).trans
      (Equiv.sigmaCongrRight (fun σ => (TopCat.toSSetObjEquiv
        (TopCat.of (SectionSpace p σ)) n).symm)))

/-- The transpose commutes with restriction in the vertical simplex. -/
theorem rowColumnSectionEquiv_naturality (p : C(E, B)) (s : ℕ)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : (rowColumnSSet p s).obj n) :
    rowColumnSectionEquiv p s m ((rowColumnSSet p s).map f x) =
      (sigmaSSet (sectionSingularFamily p s)).map f (rowColumnSectionEquiv p s n x) := by
  apply (Equiv.sigmaCongrRight (fun σ =>
    TopCat.toSSetObjEquiv (TopCat.of (SectionSpace p σ)) m)).injective
  let t₀ := Classical.choice (inferInstance : Nonempty (SimplexCategory.toTop₀.obj n.unop))
  let t₀' := Classical.choice (inferInstance : Nonempty (SimplexCategory.toTop₀.obj m.unop))
  let τ := TopCat.toSSetObjEquiv _ (op ⦋s⦌) x
  let k := (SimplexCategory.toTop₀.map f.unop).hom
  change rowSectionEquiv p t₀' ((constantRowPrecomp p k).comp τ) =
    ⟨rowBase p t₀ τ, (rowToSection p t₀ τ).comp k⟩
  exact rowSectionEquiv_vertical p t₀ t₀' τ k

/-- Each Dress column is the disjoint union of the singular section complexes. -/
def rowColumnSectionIso (p : C(E, B)) (s : ℕ) :
    rowColumnSSet p s ≅ sigmaSSet (sectionSingularFamily p s) :=
  NatIso.ofComponents (fun n => (rowColumnSectionEquiv p s n).toIso) (by
    intro n m f
    ext x
    exact rowColumnSectionEquiv_naturality p s f x)

/-- Horizontal restriction of singular simplices in a Dress column. -/
def rowColumnRestrict (p : C(E, B)) {s s' : ℕ} (f : ⦋s'⦌ ⟶ ⦋s⦌) :
    rowColumnSSet p s ⟶ rowColumnSSet p s' where
  app n := (TopCat.toSSet.obj
    (TopCat.of (ConstantRowSpace p (SimplexCategory.toTop₀.obj n.unop)))).map f.op
  naturality n m g :=
    ((TopCat.toSSet.map (TopCat.ofHom
      (constantRowPrecomp p (SimplexCategory.toTop₀.map g.unop).hom))).naturality f.op).symm

/-- Restriction of base simplices and their lift spaces, as a reindexing map
of the disjoint-union singular simplicial sets. -/
def sectionColumnRestrict (p : C(E, B)) {s s' : ℕ} (f : ⦋s'⦌ ⟶ ⦋s⦌) :
    sigmaSSet (sectionSingularFamily p s) ⟶ sigmaSSet (sectionSingularFamily p s') :=
  sigmaSSetReindexMap (sectionSingularFamily p s) (sectionSingularFamily p s')
    (fun σ => σ.comp (SimplexCategory.toTop₀.map f).hom)
    (fun σ => TopCat.toSSet.map
      (TopCat.ofHom (sectionPrecomp p σ (SimplexCategory.toTop₀.map f).hom)))

/-- The column decomposition also commutes with horizontal restriction. -/
theorem rowColumnSectionIso_restrict (p : C(E, B)) {s s' : ℕ} (f : ⦋s'⦌ ⟶ ⦋s⦌) :
    rowColumnRestrict p f ≫ (rowColumnSectionIso p s').hom =
      (rowColumnSectionIso p s).hom ≫ sectionColumnRestrict p f := by
  ext n x
  apply (Equiv.sigmaCongrRight (fun σ =>
    TopCat.toSSetObjEquiv (TopCat.of (SectionSpace p σ)) n)).injective
  let t₀ := Classical.choice (inferInstance : Nonempty (SimplexCategory.toTop₀.obj n.unop))
  let τ := TopCat.toSSetObjEquiv _ (op ⦋s⦌) x
  let k := (SimplexCategory.toTop₀.map f).hom
  change rowSectionEquiv p t₀ (τ.comp k) =
    ⟨(rowBase p t₀ τ).comp k, (sectionPrecomp p (rowBase p t₀ τ) k).comp
      (rowToSection p t₀ τ)⟩
  exact rowSectionEquiv_horizontal p t₀ τ k

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
