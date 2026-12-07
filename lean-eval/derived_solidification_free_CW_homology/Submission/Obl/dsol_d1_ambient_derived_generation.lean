import Mathlib
import ChallengeDeps
import Submission.Lib.DerivedCoproducts
import Submission.Obl.dsol_d1_ambient_derived_generation.Assembly
set_option linter.unusedVariables false

/-!
# Generation of the ambient unbounded derived category

The shared AB4 coproduct library shows that the degree-zero single functor preserves
small coproducts. The assembly lemma combines free resolutions of heart objects,
bounded-above generation from terms, and generation from bounded-above complexes.
-/

namespace Submission.Obl.dsol_d1_ambient_derived_generation

open CategoryTheory Limits

/-- The degree-zero single functor preserves small coproducts in the ambient category. -/
lemma singleFunctor_preservesCoproducts (J : Type) :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.singleFunctor LightCondAb 0) := by
  have : HasColimitsOfSize.{0, 0} LightCondAb := IsGrothendieckAbelian.hasColimits LightCondAb
  have : HasCoproducts.{0} LightCondAb :=
    fun I ↦ HasColimitsOfSize.has_colimits_of_shape (Discrete I)
  have : HasColimitsOfShape (Discrete J) LightCondAb :=
    HasColimitsOfSize.has_colimits_of_shape (Discrete J)
  have : AB4OfSize.{0} LightCondAb := IsGrothendieckAbelian.ab4OfSize LightCondAb
  have : PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := LightCondAb)) :=
    Submission.Lib.DerivedCoproducts.Q_preservesCoproducts (C := LightCondAb) (J := J)
  change PreservesColimitsOfShape (Discrete J)
    (CochainComplex.singleFunctor LightCondAb 0 ⋙ DerivedCategory.Q)
  infer_instance

end Submission.Obl.dsol_d1_ambient_derived_generation

theorem Submission.dsol_d1_ambient_derived_generation : ∀ (Q : CategoryTheory.ObjectProperty LightCondensed.Solid.DLightCondAb), CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms Q → CategoryTheory.ObjectProperty.IsTriangulated Q → (∀ (J : Type), CategoryTheory.ObjectProperty.IsClosedUnderColimitsOfShape Q (CategoryTheory.Discrete J)) → (∀ (S : LightProfinite.{0}), Q ((DerivedCategory.singleFunctor LightCondAb 0).obj ((LightCondensed.free ℤ).obj S.toCondensed))) → Q = ⊤ := by
  exact Submission.Obl.dsol_d1_ambient_derived_generation.assembly
    Submission.Obl.dsol_d1_ambient_derived_generation.singleFunctor_preservesCoproducts
