/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/ColumnHomology.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.ColumnSections
import Submission.Obl.hs304_relative_dress_lower_e2_rows.HomologyCoproduct
import Submission.Obl.hs304_relative_dress_lower_e2_rows.SectionHomology

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open scoped Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
  [AB4OfSize.{0} C] {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- Homology of a Dress column is the coproduct of the homology of the
actual lift spaces over its base simplices. -/
def rowColumnHomologyIso (p : C(E, B)) (M : C) (s t : ℕ) :
    (rowColumnSSet p s).homology M t ≅
      ∐ (fun σ : C(SimplexCategory.toTop₀.obj ⦋s⦌, B) =>
        ((AlgebraicTopology.singularHomologyFunctor C t).obj M).obj
          (TopCat.of (SectionSpace p σ))) :=
  (SSet.homologyFunctor M t).mapIso (rowColumnSectionIso p s) ≪≫
    sigmaSSetHomologyIso (sectionSingularFamily p s) M t

/-- Vanishing of every section summand gives vanishing of the column. -/
theorem rowColumn_homology_isZero (p : C(E, B)) (M : C) (s t : ℕ)
    (h : ∀ σ : C(SimplexCategory.toTop₀.obj ⦋s⦌, B),
      IsZero (((AlgebraicTopology.singularHomologyFunctor C t).obj M).obj
        (TopCat.of (SectionSpace p σ)))) :
    IsZero ((rowColumnSSet p s).homology M t) := by
  apply IsZero.of_iso _ (rowColumnHomologyIso p M s t)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Sigma.hom_ext
  intro σ
  exact (h σ).eq_of_src _ _

/-- In a path-connected base, vanishing of the homology of one strict
fiber implies the same vanishing for sections over any simplex. -/
theorem sectionSimplex_homology_isZero [PathConnectedSpace B]
    (p : C(E, B)) (hp : HasFullHLP p) (b : B) (M : C) (s t : ℕ)
    (hF : IsZero (((AlgebraicTopology.singularHomologyFunctor C t).obj M).obj
      (TopCat.of (Fiber p b)))) (σ : C(SimplexCategory.toTop₀.obj ⦋s⦌, B)) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor C t).obj M).obj
      (TopCat.of (SectionSpace p σ))) := by
  let a₀ : SimplexCategory.toTop₀.obj ⦋s⦌ := Classical.choice inferInstance
  let P := hp.pathLifting
  let α := PathConnectedSpace.somePath (σ a₀) b
  let F := (AlgebraicTopology.singularHomologyFunctor C t).obj M
  haveI : IsIso (F.map (TopCat.ofHom (P.normalizedSectionMap σ a₀ α))) :=
    normalizedSection_homology_isIso M t hp P σ a₀
      (simplexContraction a₀) (simplexContraction_fixed a₀) α
  exact hF.of_iso (asIso (F.map (TopCat.ofHom (P.normalizedSectionMap σ a₀ α))))

/-- The lower positive fiber-homology hypothesis kills each Dress column
in that same vertical degree. -/
theorem rowColumn_homology_isZero_of_fiber [PathConnectedSpace B]
    (p : C(E, B)) (hp : HasFullHLP p) (b : B) (M : C) (s t : ℕ)
    (hF : IsZero (((AlgebraicTopology.singularHomologyFunctor C t).obj M).obj
      (TopCat.of (Fiber p b)))) :
    IsZero ((rowColumnSSet p s).homology M t) :=
  rowColumn_homology_isZero p M s t
    (sectionSimplex_homology_isZero p hp b M s t hF)

/-- Horizontal faces restrict a section and reindex its base simplex.
The coproduct identification is natural for these exact maps. -/
theorem rowColumnHomologyIso_restrict (p : C(E, B)) (M : C) (t : ℕ)
    {s s' : ℕ} (f : ⦋s'⦌ ⟶ ⦋s⦌) :
    SSet.homologyMap (rowColumnRestrict p f) M t ≫ (rowColumnHomologyIso p M s' t).hom =
      (rowColumnHomologyIso p M s t).hom ≫
        Sigma.map' (fun σ => σ.comp (SimplexCategory.toTop₀.map f).hom)
          (fun σ => ((AlgebraicTopology.singularHomologyFunctor C t).obj M).map
            (TopCat.ofHom (sectionPrecomp p σ (SimplexCategory.toTop₀.map f).hom))) := by
  change SSet.homologyMap (rowColumnRestrict p f) M t ≫
      (SSet.homologyMap (rowColumnSectionIso p s').hom M t ≫
        (sigmaSSetHomologyIso (sectionSingularFamily p s') M t).hom) =
    (SSet.homologyMap (rowColumnSectionIso p s).hom M t ≫
      (sigmaSSetHomologyIso (sectionSingularFamily p s) M t).hom) ≫ _
  rw [← SSet.homologyMap_comp_assoc, rowColumnSectionIso_restrict,
    SSet.homologyMap_comp_assoc, sectionColumnRestrict, sigmaSSetHomologyIso_naturality]
  simp only [Category.assoc]
  rfl

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
