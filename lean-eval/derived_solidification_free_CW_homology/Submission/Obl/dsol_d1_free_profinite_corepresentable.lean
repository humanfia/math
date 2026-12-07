import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_d1_free_profinite_corepresentable.Assembly
import Submission.Obl.dsol_d1_free_profinite_corepresentable.DerivedTensor
set_option linter.unusedVariables false

/-!
# `Submission.dsol_d1_free_profinite_corepresentable`

The seed difference square makes the restricted derived Hom functor of each
free profinite object a retract of that of the projective sequence object `P`.
The latter is corepresented by its solidification in degree zero; the retract
splits in the abelian solid heart. Exact tensor-Hom adjunctions on derived
categories justify inversion of the difference maps for all unbounded targets.
-/

theorem Submission.dsol_d1_free_profinite_corepresentable : ∀ (S : LightProfinite.{0}), (CategoryTheory.Functor.leftAdjointObjIsDefined LightCondensed.Solid.derivedInclusion) ((DerivedCategory.singleFunctor LightCondAb 0).obj ((LightCondensed.free ℤ).obj S.toCondensed)) := by
  apply Submission.Obl.dsol_d1_free_profinite_corepresentable.freeProfiniteCorepresentable_of_difference
  intro S E
  exact Submission.Obl.dsol_d1_free_profinite_corepresentable.difference_derived_hom_bijective _ E
