import ChallengeDeps
import Submission.E8OrbitSemantics
import Submission.TensorIsotypic

open LeanEval.RepresentationTheory
open scoped TensorProduct

namespace Submission

theorem e8_irrep_tensor_square_decomp :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (LieAlgebra.e₈ ℂ) V) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) V),
      Module.finrank ℂ V = 779247 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)).ncard = 40 := by
  letI : AddCommGroup E8TargetWeights.M :=
    E8TargetWeights.targetComplementAddCommGroup
  letI : Module ℂ E8TargetWeights.M :=
    E8TargetWeights.targetComplementModule
  exact
    ⟨E8TargetWeights.M, inferInstance, inferInstance, inferInstance, inferInstance,
      E8OrbitSemantics.target_finrank,
      UnitaryTarget.targetComplement_isIrreducible,
      TensorIsotypic.isotypic_ncard⟩

end Submission
