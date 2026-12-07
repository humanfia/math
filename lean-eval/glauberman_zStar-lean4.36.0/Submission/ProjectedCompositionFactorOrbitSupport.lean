import Submission.LargerTraceTermProjectedCompositionTrace
import Submission.PretransitiveBrauerImageFactorSum

namespace Submission

noncomputable section

theorem projectedCompositionFactor_block_mem_normalizerOrbit
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (hpretransitive : BrauerFactorOrbitPretransitiveAt
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (z : BrauerImagePrimitiveFactor
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (ψ : BrauerIrrep
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))
    (hmultiplicity : brauerCompositionMultiplicity
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0) :
    ∃ n : Subgroup.normalizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G),
      brauerImagePrimitiveFactorBlock (n • z) =
        Quotient.mk' (Sum.inr ψ : BlockVertex
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) := by
  obtain ⟨y, hy⟩ :=
    exists_strictSupportPrimitiveFactor_of_imageRangeMultiplicity_ne_zero
      Q q hS B φ ψ hmultiplicity
  obtain ⟨n, hn⟩ :=
    (hpretransitive hS B).exists_smul_eq z y
  refine ⟨n, ?_⟩
  rw [hn, hy]

end

end Submission
