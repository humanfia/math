-- Inlined 2026-11-12 into the derived_solidification seed from dglib-lot (the Mathlib 5e0c4e5 port of a Lean
-- library of differential geometry built by members of our team; upstream commit fd2f07fb; Apache-2.0;
-- authors, licence and all changes in Submission/Seed/dglib/NOTICE.md). Changed here: module path
-- `DifferentialGeometry.*` -> `Submission.Seed.dglib.*` (file location and imports); declarations unchanged.
-- dglib-lot changes (unchanged here): `set_option maxSynthPendingDepth 3` added (the package lakefile's option).
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.MonoCoprod

set_option maxSynthPendingDepth 3


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
noncomputable section
universe u
namespace DifferentialGeometry.SSet
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)


instance chainComplexFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R) where
  preservesColimitsOfShape {J _} := by
    apply HomologicalComplex.preservesColimitsOfShape_of_eval
    intro n
    change PreservesColimitsOfShape J
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌) ⋙ sigmaConst.obj R)
    infer_instance


instance chainComplexFunctor_preservesMonomorphisms :
    ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).PreservesMonomorphisms where
  preserves f _ := by
    dsimp [_root_.SSet.chainComplexFunctor]
    apply +allowSynthFailures Functor.map_mono

end DifferentialGeometry.SSet
