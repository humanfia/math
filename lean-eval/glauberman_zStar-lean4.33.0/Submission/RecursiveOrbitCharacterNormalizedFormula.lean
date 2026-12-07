import Submission.ProjectedCompositionOrbitFilterNormalization

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite
local instance recursiveOrbitCharacterNormalizedFormulaDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem modularCentralCharacter_primitiveFactorOrbitTrace_mul_finrank_eq_normalizedFilter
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
      (Nat.card
          (Subgroup.centralizer (Q : Set G) ⧸
            MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :
          BrauerField) *
        ((Nat.card
            {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
              Quotient.mk'' y = o} : BrauerField) *
          projectedCompositionBlockFilter Q hQ B x q hS φ o.out) := by
  rw [modularCentralCharacter_primitiveFactorOrbitTrace_mul_finrank_eq_factorTraceSum]
  rw [← trace_fixedCosetTraceSupportAction_orbitSum]
  rw [trace_fixedCosetTraceSupportAction_orbitSum_eq_card_mul_outFilter]
  simp_rw [← Nat.card_eq_fintype_card]

theorem modularCentralCharacter_factorOrbitTrace_mul_finrank_eq_normalizedFilters
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    modularCentralCharacter φ
        (factorOrbitCentralizerOrbitTraceCenter Q hQ B x q) *
          (Module.finrank BrauerField φ.rep : BrauerField) =
      (Nat.card
          (Subgroup.centralizer (Q : Set G) ⧸
            MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :
          BrauerField) *
        ∑ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
          (Nat.card
              {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
                Quotient.mk'' y = o} : BrauerField) *
            projectedCompositionBlockFilter Q hQ B x q hS φ o.out := by
  rw [modularCentralCharacter_factorOrbitCentralizerOrbitTrace_eq_sum,
    Finset.sum_mul, Finset.mul_sum]
  apply Fintype.sum_congr
  intro o
  exact
    modularCentralCharacter_primitiveFactorOrbitTrace_mul_finrank_eq_normalizedFilter
      Q hQ B x q hS o φ

end

end Submission
