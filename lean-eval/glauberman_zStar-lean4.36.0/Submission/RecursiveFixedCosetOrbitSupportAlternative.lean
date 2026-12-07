import Submission.RecursiveFixedCosetOrbitCharacterSupport

namespace Submission

noncomputable section

theorem exists_universal_strictSupport_character_and_second_support_or_zero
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
      (factorOrbitCentralizerOrbitTraceCenter Q hQ B x q) ≠ 0) :
    ∃ θ : BrauerIrrep
        (Subgroup.normalizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
      (∀ y : BrauerImagePrimitiveFactor
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B,
        modularCentralCharacter θ
          (factorOrbitNormalizerCenter
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
            hS B y) = 1) ∧
        (modularCentralCharacter ξ
              (factorOrbitCentralizerOrbitTraceCenter Q hQ B x q) = 0 ∨
          ∃ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
            modularCentralCharacter ξ
                (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
                  Q hQ B x q hS o) ≠ 0 ∧
              ∃ ψ : BrauerIrrep
                  (Subgroup.centralizer
                    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
                brauerCompositionMultiplicity
                    (fixedCosetTraceSupportImageRepresentation Q q hS B ξ) ψ ≠ 0 ∧
                  Quotient.mk' (Sum.inr ψ : BlockVertex
                      (Subgroup.centralizer
                        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
                    brauerImagePrimitiveFactorBlock o.out.1) := by
  obtain ⟨_, _, _, _, _, θ, hθ⟩ :=
    exists_universal_strictSupport_normalizer_character_of_factorOrbitTrace_ne_zero
      Q hQ B x q hq hS hsuper φ hφ
  refine ⟨θ, hθ, ?_⟩
  by_cases hξ : modularCentralCharacter ξ
      (factorOrbitCentralizerOrbitTraceCenter Q hQ B x q) = 0
  · exact Or.inl hξ
  · obtain ⟨o, ho, ψ, hψMultiplicity, hψLabel, _, _⟩ :=
      exists_universal_strictSupport_normalizer_character_of_factorOrbitTrace_ne_zero
        Q hQ B x q hq hS hsuper ξ hξ
    exact Or.inr ⟨o, ho, ψ, hψMultiplicity, hψLabel⟩

end

end Submission
