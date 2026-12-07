import Submission.GeckAdjoint
import Submission.SurjectivePullback
import Submission.TensorSquareData

namespace Submission.GeckTargetEndpoint

open LeanEval.RepresentationTheory
open Submission.GeckAdjoint
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1000000 in
theorem exists_of_geck_lie_summands
    {V : Type} [AddCommGroup V] [Module ℂ V]
    [LieRingModule GeckLie V] [LieModule ℂ GeckLie V]
    (finrank : Module.finrank ℂ V = 779247)
    (irreducible : LieModule.IsIrreducible ℂ GeckLie V)
    (S : TensorSquareData.CopyIndex →
      LieSubmodule ℂ GeckLie (V ⊗[ℂ] V))
    (summand_irreducible : ∀ j, LieModule.IsIrreducible ℂ GeckLie (S j))
    (span : sSup (Set.range S) = ⊤)
    (classify : ∀ j k, Nonempty (S j ≃ₗ⁅ℂ,GeckLie⁆ S k) ↔
      TensorSquareData.copyLabel j = TensorSquareData.copyLabel k) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (_ : LieRingModule (LieAlgebra.e₈ ℂ) W) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) W),
      Module.finrank ℂ W = 779247 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) W ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (W ⊗[ℂ] W)).ncard = 40 := by
  let f := certificate.toLieHom
  letI : LieRingModule (LieAlgebra.e₈ ℂ) V := LieRingModule.compLieHom V f
  letI : LieModule ℂ (LieAlgebra.e₈ ℂ) V := LieModule.compLieHom V f
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance,
    finrank, ?_, ?_⟩
  · exact (SurjectivePullback.isIrreducible_iff f toLieHom_surjective).mpr irreducible
  · exact SurjectivePullback.ncard_eq_fin_of_surjective f toLieHom_surjective 40 S
      summand_irreducible span TensorSquareData.copyLabel
      TensorSquareData.copyRepresentative TensorSquareData.copyLabel_representative classify

end

end Submission.GeckTargetEndpoint
