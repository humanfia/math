/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/ModelColumns.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.Model
import Submission.Obl.hs304_relative_dress_lower_e2_rows.ColumnHomology
import Submission.Obl.hs304_relative_dress_lower_e2_rows.ColumnZero
import Submission.Obl.hs304_relative_dress_lower_e2_rows.ConeLowerRows

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open scoped Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- Identify the model's vertical columns with the section-column simplicial sets. -/
def dressColumnIso (R : Type) [Ring R] (p : C(E, B)) (s : ℕ) :
    (DressModel.dress R p).X s ≅ (rowColumnSSet p s).chainComplex (ModuleCat.of R R) :=
  singularColumnChainIso (DressModel.rowSpaces p) (ModuleCat.of R R) s

/-- Identify columns of the base model with their constant-column simplicial sets. -/
def baseDressColumnIso (R : Type) [Ring R] (s : ℕ) :
    (DressModel.baseDress R B).X s ≅
      (singularColumn ((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of B)) s).chainComplex
        (ModuleCat.of R R) :=
  singularColumnChainIso ((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of B))
    (ModuleCat.of R R) s

/-- The actual simplicial projection of one Dress column. -/
def modelColumnProjection (p : C(E, B)) (s : ℕ) :
    rowColumnSSet p s ⟶
      singularColumn ((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of B)) s :=
  Functor.whiskerRight (Functor.whiskerRight (DressModel.rowProjection p) TopCat.toSSet)
    ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋s⦌))

/-- Express the base's singular simplices as ordinary continuous simplex maps. -/
def baseSimplexColumnIso (s : ℕ) :
    singularColumn ((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of B)) s ≅
      (Functor.const SimplexCategoryᵒᵖ).obj C(SimplexCategory.toTop₀.obj ⦋s⦌, B) :=
  constantSpaceColumnIso (TopCat.of B) s ≪≫
    NatIso.ofComponents (fun _ => (TopCat.toSSetObjEquiv (TopCat.of B) (op ⦋s⦌)).toIso)
      (by cat_disch)

/-- The column projection in the model is exactly the base-index projection
under the row/section transpose. -/
theorem modelColumnProjection_baseSimplexColumnIso (p : C(E, B)) (s : ℕ) :
    modelColumnProjection p s ≫ (baseSimplexColumnIso (B := B) s).hom =
      rowColumnBaseMap p s := by
  ext n x
  rfl

/-- Column chain comparisons commute with the actual Dress projection. -/
theorem dressColumnIso_projection (R : Type) [Ring R] (p : C(E, B)) (s : ℕ) :
    (DressModel.dressProjection R p).f s ≫ (baseDressColumnIso R s).hom =
      (dressColumnIso R p s).hom ≫
        SSet.chainComplexMap (modelColumnProjection p s) (ModuleCat.of R R) := by
  ext t : 1
  change (((DressModel.chains R).map ((DressModel.rowProjection p).app (op ⦋t⦌))).f s) ≫
      𝟙 _ = 𝟙 _ ≫
        (((DressModel.chains R).map ((DressModel.rowProjection p).app (op ⦋t⦌))).f s)
  simp only [Category.comp_id, Category.id_comp]

/-- Positive-degree vanishing transfers from the actual fiber to the
vertical homology of the model's Dress columns. -/
theorem dressColumn_homology_isZero (R : Type) [Ring R] [PathConnectedSpace B]
    (p : C(E, B)) (hp : HasFullHLP p) (b : B) (s t : ℕ)
    (hF : IsZero (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} R) t).obj
      (ModuleCat.of R R)).obj (TopCat.of (Fiber p b)))) :
    IsZero (((DressModel.dress R p).X s).homology t) :=
  (rowColumn_homology_isZero_of_fiber p hp b (ModuleCat.of R R) s t hF).of_iso
    ((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) t).mapIso (dressColumnIso R p s))

/-- All positive vertical homology groups of the base model vanish. -/
theorem baseDressColumn_homology_isZero (R : Type) [Ring R] (s t : ℕ) (ht : t ≠ 0) :
    IsZero (((DressModel.baseDress R B).X s).homology t) :=
  (constantSpaceColumn_homology_isZero (TopCat.of B) (ModuleCat.of R R) s t ht).of_iso
    ((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) t).mapIso (baseDressColumnIso R s))

/-- The simplicial projection of a Dress column is an isomorphism on H0. -/
theorem modelColumnProjection_homologyZero_isIso (R : Type) [Ring R]
    [PathConnectedSpace B] (p : C(E, B)) (hp : HasFullHLP p) (b : B)
    [PathConnectedSpace (Fiber p b)] (s : ℕ) :
    IsIso (SSet.homologyMap (modelColumnProjection p s) (ModuleCat.of R R) 0) := by
  haveI : IsIso (SSet.homologyMap
      (modelColumnProjection p s ≫ (baseSimplexColumnIso (B := B) s).hom)
      (ModuleCat.of R R) 0) := by
    rw [modelColumnProjection_baseSimplexColumnIso]
    exact rowColumnBaseMap_homologyZero_isIso p hp b (ModuleCat.of R R) s
  rw [SSet.homologyMap_comp] at this
  exact IsIso.of_isIso_comp_right _
    (SSet.homologyMap (baseSimplexColumnIso (B := B) s).hom (ModuleCat.of R R) 0)

/-- The actual model projection is a vertical H0 isomorphism in every column. -/
theorem dressProjection_vertical_homologyZero_isIso (R : Type) [Ring R]
    [PathConnectedSpace B] (p : C(E, B)) (hp : HasFullHLP p) (b : B)
    [PathConnectedSpace (Fiber p b)] (s : ℕ) :
    IsIso (homologyMap ((DressModel.dressProjection R p).f s) 0) := by
  haveI : IsIso (SSet.homologyMap (modelColumnProjection p s) (ModuleCat.of R R) 0) :=
    modelColumnProjection_homologyZero_isIso R p hp b s
  have hs := congrArg (fun f => homologyMap f 0) (dressColumnIso_projection R p s)
  simp only [homologyMap_comp] at hs
  haveI : IsIso (homologyMap ((DressModel.dressProjection R p).f s) 0 ≫
      homologyMap (baseDressColumnIso (B := B) R s).hom 0) := by
    rw [hs]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (homologyMap (baseDressColumnIso (B := B) R s).hom 0)

/-- All lower E2 rows of the relative Dress model vanish under the lower
fiber-homology hypothesis. The proof works over any coefficient ring. -/
theorem relativeDress_lower_e2_vanish (R : Type) [Ring R] [PathConnectedSpace B]
    (p : C(E, B)) (hp : HasFullHLP p) (b : B) [PathConnectedSpace (Fiber p b)] (n : ℕ)
    (hF : ∀ k, 0 < k → k < n →
      IsZero (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} R) k).obj
        (ModuleCat.of R R)).obj (TopCat.of (Fiber p b))))
    (s t : ℕ) (ht : t < n) :
    IsZero ((((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) t).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (DressModel.relativeDress R p)).homology s) :=
  homotopyCofiber_lower_e2_vanish (DressModel.dressProjection R p) n
    (dressProjection_vertical_homologyZero_isIso R p hp b)
    (fun j k hk hkn => dressColumn_homology_isZero R p hp b j k (hF k hk hkn))
    (fun j k hk _ => baseDressColumn_homology_isZero R j k (ne_of_gt hk)) s t ht

/-- The lower-row result in the concrete module formulation used by the frozen statement. -/
theorem relativeDress_lower_e2_subsingleton (R : Type) [Ring R] [PathConnectedSpace B]
    (p : C(E, B)) (hp : HasFullHLP p) (b : B) [PathConnectedSpace (Fiber p b)] (n : ℕ)
    (hF : ∀ k, 0 < k → k < n →
      Subsingleton (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} R) k).obj
        (ModuleCat.of R R)).obj (TopCat.of (Fiber p b))))
    (s t : ℕ) (ht : t < n) :
    Subsingleton ((((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) t).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (DressModel.relativeDress R p)).homology s) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (relativeDress_lower_e2_vanish R p hp b n
      (fun k hk hkn => ModuleCat.isZero_iff_subsingleton.mpr (hF k hk hkn)) s t ht)

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
