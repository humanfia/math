import Submission.ProjectedCompositionOrbitCharacterSupport
import Submission.ProjectedCompositionOrbitNormalizerSupport

namespace Submission

noncomputable section

theorem exists_shared_traceSupport_normalizer_character_of_primitiveFactorOrbitTraces_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ ξ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hφ : modularCentralCharacter φ
      (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
        Q hQ B x q hS o) ≠ 0)
    (hξ : modularCentralCharacter ξ
      (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
        Q hQ B x q hS o) ≠ 0) :
    ∃ ψ η : BrauerIrrep
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
      brauerCompositionMultiplicity
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0 ∧
        brauerCompositionMultiplicity
          (fixedCosetTraceSupportImageRepresentation Q q hS B ξ) η ≠ 0 ∧
        ∃ y z : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
            Quotient.mk'' y = o},
          Quotient.mk' (Sum.inr ψ : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
              brauerImagePrimitiveFactorBlock y.1.1 ∧
            Quotient.mk' (Sum.inr η : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
              brauerImagePrimitiveFactorBlock z.1.1 ∧
            ∃ h : MulAction.stabilizer
                (Subgroup.centralizer (Q : Set G)) q,
              h • y.1 = z.1 ∧
                ∃ θ : BrauerIrrep
                    (Subgroup.normalizer
                      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
                  modularCentralCharacter θ
                      (factorOrbitNormalizerCenter
                        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
                        hS B y.1.1) = 1 ∧
                    modularCentralCharacter θ
                      (factorOrbitNormalizerCenter
                        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
                        hS B z.1.1) = 1 := by
  exact exists_shared_traceSupport_normalizer_character_of_projected_orbit_actions_ne_zero
    Q hQ B x q hS o φ ξ
      (projectedOrbitSum_action_ne_zero_of_primitiveFactorOrbitTrace_ne_zero
        Q hQ B x q hS o φ hφ)
      (projectedOrbitSum_action_ne_zero_of_primitiveFactorOrbitTrace_ne_zero
        Q hQ B x q hS o ξ hξ)

end

end Submission
