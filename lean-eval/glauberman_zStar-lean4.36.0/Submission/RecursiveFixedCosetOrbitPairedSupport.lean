import Submission.RecursiveFixedCosetOrbitCharacterSupport

namespace Submission

noncomputable section

theorem exists_shared_strictSupport_normalizer_character_of_factorOrbitTraces_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hq : q ∈ nonidentityFixedNormalizerCosets Q)
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (hsuper : ∀ S : Subgroup G, Q < S → BrauerFactorOrbitPretransitiveAt S)
    (φ ξ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hφ : modularCentralCharacter φ
      (factorOrbitCentralizerOrbitTraceCenter Q hQ B x q) ≠ 0)
    (hξ : modularCentralCharacter ξ
      (factorOrbitCentralizerOrbitTraceCenter Q hQ B x q) ≠ 0) :
    ∃ oφ oξ : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
      modularCentralCharacter φ
          (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
            Q hQ B x q hS oφ) ≠ 0 ∧
        modularCentralCharacter ξ
          (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
            Q hQ B x q hS oξ) ≠ 0 ∧
        ∃ ψ η : BrauerIrrep
            (Subgroup.centralizer
              (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
          brauerCompositionMultiplicity
              (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0 ∧
            brauerCompositionMultiplicity
              (fixedCosetTraceSupportImageRepresentation Q q hS B ξ) η ≠ 0 ∧
            Quotient.mk' (Sum.inr ψ : BlockVertex
                (Subgroup.centralizer
                  (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
              brauerImagePrimitiveFactorBlock oφ.out.1 ∧
            Quotient.mk' (Sum.inr η : BlockVertex
                (Subgroup.centralizer
                  (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
              brauerImagePrimitiveFactorBlock oξ.out.1 ∧
            ∃ θ : BrauerIrrep
                (Subgroup.normalizer
                  (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
              modularCentralCharacter θ
                  (factorOrbitNormalizerCenter
                    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
                    hS B oφ.out.1) = 1 ∧
                modularCentralCharacter θ
                  (factorOrbitNormalizerCenter
                    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
                    hS B oξ.out.1) = 1 := by
  obtain ⟨oφ, hoφ, ψ, hψMultiplicity, hψLabel, θ, hθ⟩ :=
    exists_universal_strictSupport_normalizer_character_of_factorOrbitTrace_ne_zero
      Q hQ B x q hq hS hsuper φ hφ
  obtain ⟨oξ, hoξ, η, hηMultiplicity, hηLabel, _, _⟩ :=
    exists_universal_strictSupport_normalizer_character_of_factorOrbitTrace_ne_zero
      Q hQ B x q hq hS hsuper ξ hξ
  exact ⟨oφ, oξ, hoφ, hoξ, ψ, η,
    hψMultiplicity, hηMultiplicity, hψLabel, hηLabel,
    θ, hθ oφ.out.1, hθ oξ.out.1⟩

end

end Submission
