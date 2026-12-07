import Submission.CentralIdempotentCompositionSupport
import Submission.LargerTraceTermCentralImageProjection
import Submission.LargerTraceTermPrimitiveFactorOrbitLocalCharacter

namespace Submission

noncomputable section

theorem exists_projectedCompositionFactor_of_orbitSum_action_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (haction : modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) ≠ 0) :
    ∃ ψ : BrauerIrrep
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
      brauerCompositionMultiplicity
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0 ∧
        modularCentralCharacter ψ
          (largerTraceTermPrimitiveFactorOrbitSupportCenter
            Q hQ B x q hS o) = 1 := by
  exact exists_brauerIrrep_of_nonzero_central_idempotent_action
    (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
    (largerTraceTermPrimitiveFactorOrbitSupportCenter
      Q hQ B x q hS o)
    (largerTraceTermPrimitiveFactorOrbitSum_isIdempotent
      Q hQ B x q hS o) haction

end

end Submission
