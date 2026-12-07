import Submission.CentralScalarSimpleSupport
import Submission.LargerTraceTermCentralImageProjection
import Submission.RecursiveNormalizerCharacterSupport

namespace Submission

noncomputable section

theorem exists_projectedCompositionFactor_supported_by_universal_normalizer_character
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    [Nontrivial (fixedCosetTraceSupportImageRepresentation Q q hS B φ)]
    (η : BrauerIrrep
      (Subgroup.normalizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))
    (hη : ∀ y : BrauerImagePrimitiveFactor
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B,
      modularCentralCharacter η
        (factorOrbitNormalizerCenter
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B y) = 1) :
    ∃ ψ : BrauerIrrep
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
      brauerCompositionMultiplicity
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0 ∧
        ∃ y : BrauerImagePrimitiveFactor
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B,
          brauerImagePrimitiveFactorBlock y =
              Quotient.mk' (Sum.inr ψ : BlockVertex
                (Subgroup.centralizer
                  (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) ∧
            modularCentralCharacter η
              (factorOrbitNormalizerCenter
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
                hS B y) = 1 := by
  let V := fixedCosetTraceSupportImageRepresentation Q q hS B φ
  let image := fixedCosetTraceSupportBrauerImageCenter Q q hS B
  obtain ⟨ψ, hψMultiplicity, _⟩ :=
    exists_brauerIrrep_of_scalar_central_action V image 1 (by
      simpa only [V, image, fixedCosetTraceSupportBrauerImageCenter,
        one_smul] using
        fixedCosetTraceSupportImageRepresentation_brauerImageAction
          Q q hS B φ)
  obtain ⟨y, hyLabel⟩ :=
    exists_brauerImagePrimitiveFactor_of_compositionMultiplicity_ne_zero
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B V
      (by
        simpa only [V] using
          fixedCosetTraceSupportImageRepresentation_brauerImageAction
            Q q hS B φ)
      ψ hψMultiplicity
  exact ⟨ψ, hψMultiplicity, y, hyLabel, hη y⟩

end

end Submission
