/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/ColumnZero.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.ColumnSections
import Submission.Obl.hs304_relative_dress_lower_e2_rows.HomologyZero
import Submission.Obl.hs304_relative_dress_lower_e2_rows.SectionConnectivity

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open scoped Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {J : Type}

/-- Projection of a simplicial disjoint union to its discrete summand index. -/
def sigmaSSetProjection (X : J → SSet.{0}) :
    sigmaSSet X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj J where
  app n := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := by ext ⟨j, x⟩; rfl

/-- A disjoint union of degreewise singleton simplicial sets is the
constant simplicial set on the summand index. -/
def sigmaUniqueSSetIso (X : J → SSet.{0}) [∀ j n, Unique ((X j).obj n)] :
    sigmaSSet X ≅ (Functor.const SimplexCategoryᵒᵖ).obj J :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := Sigma.fst
      invFun := fun j => ⟨j, default⟩
      left_inv := by
        rintro ⟨j, x⟩
        change (⟨j, default⟩ : Σ j, (X j).obj n) = ⟨j, x⟩
        exact congrArg (fun z : (X j).obj n => (⟨j, z⟩ : Σ j, (X j).obj n))
          (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }) (by
    intro n m f
    ext ⟨j, x⟩
    rfl)

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
  [AB4OfSize.{0} C]

/-- For path-connected summands, projection to their index induces an
isomorphism in degree-zero homology. -/
theorem singularSigmaProjection_homologyZero_isIso
    (X : J → TopCat.{0}) [∀ j, PathConnectedSpace (X j)] (M : C) :
    IsIso (SSet.homologyMap
      (sigmaSSetProjection (fun j => TopCat.toSSet.obj (X j))) M 0) := by
  let Y : J → SSet.{0} := fun _ => TopCat.toSSet.obj (TopCat.of PUnit.{1})
  let f : ∀ j, TopCat.toSSet.obj (X j) ⟶ Y j := fun j =>
    TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const (X j) PUnit.unit))
  let uY : ∀ (j : J) (n : SimplexCategoryᵒᵖ), Unique ((Y j).obj n) :=
    fun _ n =>
      { default := (TopCat.toSSetObjEquiv (TopCat.of PUnit.{1}) n).symm
          (ContinuousMap.const _ PUnit.unit)
        uniq x := by
          apply (TopCat.toSSetObjEquiv (TopCat.of PUnit.{1}) n).injective
          ext a }
  let e : sigmaSSet Y ≅ (Functor.const SimplexCategoryᵒᵖ).obj J :=
    @sigmaUniqueSSetIso J Y uY
  haveI : IsIso (SSet.homologyMap (sigmaSSetMap (fun j => TopCat.toSSet.obj (X j)) f) M 0) :=
    sigmaSSetHomologyMap_isIso (fun j => TopCat.toSSet.obj (X j)) M 0 f
      (fun j => singular_homologyZero_isIso M
        (TopCat.ofHom (ContinuousMap.const (X j) PUnit.unit)))
  have h : sigmaSSetProjection (fun j => TopCat.toSSet.obj (X j)) =
      sigmaSSetMap (fun j => TopCat.toSSet.obj (X j)) f ≫ e.hom := by
    ext n ⟨j, x⟩
    rfl
  rw [h, SSet.homologyMap_comp]
  infer_instance

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- The base-simplex projection of a vertical Dress column. -/
def rowColumnBaseMap (p : C(E, B)) (s : ℕ) :
    rowColumnSSet p s ⟶ (Functor.const SimplexCategoryᵒᵖ).obj
      C(SimplexCategory.toTop₀.obj ⦋s⦌, B) :=
  (rowColumnSectionIso p s).hom ≫ sigmaSSetProjection (sectionSingularFamily p s)

/-- Path connectivity of one strict fiber makes the base projection of
every Dress column an isomorphism on zeroth homology. -/
theorem rowColumnBaseMap_homologyZero_isIso [PathConnectedSpace B]
    (p : C(E, B)) (hp : HasFullHLP p) (b : B) [PathConnectedSpace (Fiber p b)]
    (M : C) (s : ℕ) :
    IsIso (SSet.homologyMap (rowColumnBaseMap p s) M 0) := by
  let a₀ : SimplexCategory.toTop₀.obj ⦋s⦌ := Classical.choice inferInstance
  haveI (σ : C(SimplexCategory.toTop₀.obj ⦋s⦌, B)) :
      PathConnectedSpace (SectionSpace p σ) :=
    section_pathConnectedSpace hp b σ a₀ (simplexContraction a₀)
  haveI : IsIso (SSet.homologyMap
      (sigmaSSetProjection (sectionSingularFamily p s)) M 0) :=
    singularSigmaProjection_homologyZero_isIso
      (fun σ => TopCat.of (SectionSpace p σ)) M
  change IsIso (SSet.homologyMap
    ((rowColumnSectionIso p s).hom ≫ sigmaSSetProjection (sectionSingularFamily p s)) M 0)
  rw [SSet.homologyMap_comp]
  infer_instance

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
