/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/SingularColumns.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.HomologicalBicomplex

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]

/-- Fix a singular simplex degree in a simplicial topological space. -/
def singularColumn (V : SimplicialObject TopCat.{0}) (s : ℕ) : SSet.{0} :=
  V ⋙ TopCat.toSSet ⋙ (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋s⦌)

/-- After fixing the singular degree, the other chain direction is the
ordinary chain complex of a simplicial set. -/
def singularColumnChainIso (V : SimplicialObject TopCat.{0}) (M : C) (s : ℕ) :
    (HomologicalComplex₂.flip
      ((AlgebraicTopology.alternatingFaceMapComplex (ChainComplex C ℕ)).obj
        (V ⋙ (AlgebraicTopology.singularChainComplexFunctor C).obj M))).X s ≅
      (singularColumn V s).chainComplex M :=
  (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
    (HomologicalComplex.eval C (ComplexShape.down ℕ) s)).app
      (V ⋙ (AlgebraicTopology.singularChainComplexFunctor C).obj M)

/-- Columns of a constant simplicial space are constant simplicial sets. -/
def constantSpaceColumnIso (X : TopCat.{0}) (s : ℕ) :
    singularColumn ((Functor.const SimplexCategoryᵒᵖ).obj X) s ≅
      (Functor.const SimplexCategoryᵒᵖ).obj ((TopCat.toSSet.obj X).obj (op ⦋s⦌)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro n m f
    simp [singularColumn])

/-- Chains of a constant simplicial set form the alternating-identity complex. -/
def constantSSetChainIso (S : Type) (M : C) :
    SSet.chainComplex ((Functor.const SimplexCategoryᵒᵖ).obj S) M ≅
      ChainComplex.alternatingConst.obj (∐ (fun _ : S => M)) := by
  let e : (Functor.const SimplexCategoryᵒᵖ).obj S ⋙ sigmaConst.obj M ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (∐ (fun _ : S => M)) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro n m f
      change (sigmaConst.obj M).map (𝟙 S) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      simp only [Category.comp_id, Category.id_comp]
      exact (sigmaConst.obj M).map_id S)
  exact (AlgebraicTopology.alternatingFaceMapComplex C).mapIso e ≪≫
    AlgebraicTopology.alternatingFaceMapComplexConst.app _

/-- A constant simplicial set has no positive homology. -/
theorem constantSSet_homology_isZero [HasZeroObject C] [CategoryWithHomology C]
    (S : Type) (M : C) (q : ℕ) (hq : q ≠ 0) :
    IsZero (SSet.homology ((Functor.const SimplexCategoryᵒᵖ).obj S) M q) :=
  ((ChainComplex.alternatingConst_exactAt (∐ (fun _ : S => M)) q hq).isZero_homology).of_iso
    ((HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) q).mapIso
      (constantSSetChainIso S M))

/-- The vertical homology of the constant base bicomplex vanishes in
positive degrees. -/
theorem constantSpaceColumn_homology_isZero [HasZeroObject C] [CategoryWithHomology C]
    (X : TopCat.{0}) (M : C) (s q : ℕ) (hq : q ≠ 0) :
    IsZero ((singularColumn ((Functor.const SimplexCategoryᵒᵖ).obj X) s).homology M q) :=
  (constantSSet_homology_isZero _ M q hq).of_iso
    ((SSet.homologyFunctor M q).mapIso (constantSpaceColumnIso X s))

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
