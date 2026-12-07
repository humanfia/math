import Submission.LargerTraceTermPrimitiveFactorOrbitCharacter
import Submission.SubgroupConjugationTraceRestrictedAction

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem modularCentralCharacter_primitiveFactorOrbitTrace_mul_finrank_eq_restrictedTrace
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    modularCentralCharacter φ
        (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
          Q hQ B x q hS o) *
          (Module.finrank BrauerField φ.rep : BrauerField) =
      (Fintype.card
          (Subgroup.centralizer (Q : Set G) ⧸
            MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :
          BrauerField) *
        LinearMap.trace BrauerField φ.rep
          (modularSubgroupGroupAlgebraAction
            (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) φ
            (largerTraceTermPrimitiveFactorOrbitStabilizerCenter
              Q hQ B x q hS o).1) := by
  simpa only [modularGroupAlgebraAction_subgroupGroupAlgebraEmbedding] using
    modularCentralCharacter_primitiveFactorOrbitCentralizerTrace_mul_finrank
      Q hQ B x q hS o φ

end

end Submission
