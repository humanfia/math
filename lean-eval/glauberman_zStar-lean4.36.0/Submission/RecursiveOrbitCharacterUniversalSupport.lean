import Submission.ProjectedCompositionOrbitCharacterSupport
import Submission.RecursiveNormalizerCharacterSupport

namespace Submission

noncomputable section

theorem exists_universal_strictSupport_normalizer_character_of_primitiveFactorOrbitTrace_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hq : q ∈ nonidentityFixedNormalizerCosets Q)
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (hsuper : ∀ S : Subgroup G, Q < S → BrauerFactorOrbitPretransitiveAt S)
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hcharacter : modularCentralCharacter φ
      (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
        Q hQ B x q hS o) ≠ 0) :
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
  let z : {z : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
      Quotient.mk'' z = o} := ⟨o.out, Quotient.out_eq o⟩
  obtain ⟨ψ, hψMultiplicity, hψLabel⟩ :=
    primitiveFactorOrbitTrace_ne_zero_has_support_in_every_fiber_block
      Q hQ B x q hS o φ hcharacter z
  obtain ⟨η, hηBlock⟩ := exists_brauerIrrep_mem_block
    (factorOrbitNormalizerBlock
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B o.out.1)
  have hη : modularCentralCharacter η
      (factorOrbitNormalizerCenter
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
        hS B o.out.1) = 1 := by
    rw [modularCentralCharacter_factorOrbitNormalizerCenter,
      if_pos hηBlock]
  refine ⟨ψ, hψMultiplicity, ?_, η, ?_⟩
  · simpa only [z] using hψLabel
  · intro y
    exact
      modularCentralCharacter_strictSupportNormalizerCenter_eq_one_of_recursive_pretransitive
        Q hQ B q hq hS hsuper o.out.1 η hη y

end

end Submission
