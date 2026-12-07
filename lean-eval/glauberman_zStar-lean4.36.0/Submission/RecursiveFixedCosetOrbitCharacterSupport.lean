import Submission.RecursiveOrbitCharacterUniversalSupport

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite
local instance recursiveFixedCosetOrbitCharacterSupportDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem exists_primitiveFactorOrbitTrace_ne_zero_of_factorOrbitTrace_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hcharacter : modularCentralCharacter φ
      (factorOrbitCentralizerOrbitTraceCenter Q hQ B x q) ≠ 0) :
    ∃ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
      modularCentralCharacter φ
        (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
          Q hQ B x q hS o) ≠ 0 := by
  have hsum : (∑ o : LargerTraceTermPrimitiveFactorOrbitQuotient
      Q hQ B x q hS,
      modularCentralCharacter φ
        (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
          Q hQ B x q hS o)) ≠ 0 := by
    rwa [← modularCentralCharacter_factorOrbitCentralizerOrbitTrace_eq_sum]
  by_contra hnone
  push Not at hnone
  exact hsum (Fintype.sum_eq_zero _ hnone)

theorem exists_universal_strictSupport_normalizer_character_of_factorOrbitTrace_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hq : q ∈ nonidentityFixedNormalizerCosets Q)
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (hsuper : ∀ S : Subgroup G, Q < S → BrauerFactorOrbitPretransitiveAt S)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hcharacter : modularCentralCharacter φ
      (factorOrbitCentralizerOrbitTraceCenter Q hQ B x q) ≠ 0) :
    ∃ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
      modularCentralCharacter φ
          (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
            Q hQ B x q hS o) ≠ 0 ∧
        ∃ ψ : BrauerIrrep
            (Subgroup.centralizer
              (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
          brauerCompositionMultiplicity
              (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0 ∧
            Quotient.mk' (Sum.inr ψ : BlockVertex
                (Subgroup.centralizer
                  (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
              brauerImagePrimitiveFactorBlock o.out.1 ∧
            ∃ η : BrauerIrrep
                (Subgroup.normalizer
                  (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
              ∀ y : BrauerImagePrimitiveFactor
                  (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B,
                modularCentralCharacter η
                  (factorOrbitNormalizerCenter
                    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
                    hS B y) = 1 := by
  obtain ⟨o, ho⟩ :=
    exists_primitiveFactorOrbitTrace_ne_zero_of_factorOrbitTrace_ne_zero
      Q hQ B x q hS φ hcharacter
  obtain ⟨ψ, hψMultiplicity, hψLabel, η, hη⟩ :=
    exists_universal_strictSupport_normalizer_character_of_primitiveFactorOrbitTrace_ne_zero
      Q hQ B x q hq hS hsuper o φ ho
  exact ⟨o, ho, ψ, hψMultiplicity, hψLabel, η, hη⟩

end

end Submission
