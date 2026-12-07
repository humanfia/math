import Submission.Obl.hs304_doldkan_homology_sequential_colimits.ExactColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_doldkan_homology_sequential_colimits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
  {J : Type} [SmallCategory J]

/-- Simplicial chains preserve colimits, since each degree is a coproduct of coefficients. -/
lemma simplicialChainsPreservesColimits (R : C) :
    PreservesColimitsOfShape J ((SSet.chainComplexFunctor.{0} C).obj R) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro i
  change PreservesColimitsOfShape J
    ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋i⦌) ⋙ sigmaConst.obj R)
  infer_instance

/-- Simplicial homology preserves any small shape of exact colimits. -/
lemma simplicialHomologyPreservesColimits [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] (R : C) (q : ℕ) :
    PreservesColimitsOfShape J (SSet.homologyFunctor.{0} R q) := by
  let _ := simplicialChainsPreservesColimits (J := J) R
  let _ := complexHomologyPreservesColimits (J := J) (C := C) (ComplexShape.down ℕ) q
  change PreservesColimitsOfShape J
    ((SSet.chainComplexFunctor.{0} C).obj R ⋙
      HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) q)
  infer_instance

end Submission.Obl.hs304_doldkan_homology_sequential_colimits
