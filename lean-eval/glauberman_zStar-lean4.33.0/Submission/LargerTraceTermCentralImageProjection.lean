import Submission.LargerTraceTermPrimitiveFactorBlockIndicatorTrace
import Submission.BrauerImageCompositionSupport
import Submission.ModularCentralImageSubrepresentation

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def fixedCosetTraceSupportBrauerImageCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G) :
    ModularGroupAlgebraCenter
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :=
  ⟨brauerHomomorphism (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS
      (blockIdempotentFixed
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) B), by
    rw [Subalgebra.mem_center_iff]
    intro z
    exact (brauerHomomorphism_blockIdempotent_central
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B z).symm⟩

theorem fixedCosetTraceSupportBrauerImageCenter_isIdempotent
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G) :
    IsIdempotentElem (fixedCosetTraceSupportBrauerImageCenter Q q hS B).1 :=
  brauerHomomorphism_blockIdempotent_isIdempotent
    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B

noncomputable def fixedCosetTraceSupportImageRepresentation
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    FDRep BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :=
  brauerSubrepresentation (fixedCosetTraceSupportRepresentation Q q φ)
    (modularCentralActionRange (fixedCosetTraceSupportRepresentation Q q φ)
      (fixedCosetTraceSupportBrauerImageCenter Q q hS B))

theorem fixedCosetTraceSupportImageRepresentation_brauerImageAction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    modularRepresentationAction
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
        (brauerHomomorphism
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS
          (blockIdempotentFixed
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) B)) = 1 :=
  modularRepresentationAction_centralRange_eq_one
    (fixedCosetTraceSupportRepresentation Q q φ)
    (fixedCosetTraceSupportBrauerImageCenter Q q hS B)
    (fixedCosetTraceSupportBrauerImageCenter_isIdempotent Q q hS B)

theorem trace_fixedCosetTraceSupportAction_largerTraceTerm_eq_imageRange
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    LinearMap.trace BrauerField φ.rep
        (fixedCosetTraceSupportGroupAlgebraAction Q q φ
          (factorOrbitLargerCentralizerTraceTerm Q hQ B x q)) =
      LinearMap.trace BrauerField
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
        (modularRepresentationAction
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
          (factorOrbitLargerCentralizerTraceTerm Q hQ B x q)) := by
  change LinearMap.trace BrauerField
      (fixedCosetTraceSupportRepresentation Q q φ)
      (modularRepresentationAction
        (fixedCosetTraceSupportRepresentation Q q φ)
        (factorOrbitLargerCentralizerTraceTerm Q hQ B x q)) = _
  exact trace_modularRepresentationAction_eq_centralRange
    (fixedCosetTraceSupportRepresentation Q q φ)
    (fixedCosetTraceSupportBrauerImageCenter Q q hS B)
    (factorOrbitLargerCentralizerTraceTerm Q hQ B x q)
    (brauerImage_mul_factorOrbitLargerCentralizerTraceTerm
      Q hQ B x q hS)

theorem exists_strictSupportPrimitiveFactor_of_imageRangeMultiplicity_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (ψ : BrauerIrrep
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))
    (hmultiplicity : brauerCompositionMultiplicity
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0) :
    ∃ y : BrauerImagePrimitiveFactor
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B,
      brauerImagePrimitiveFactorBlock y =
        Quotient.mk' (Sum.inr ψ : BlockVertex
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) := by
  exact exists_brauerImagePrimitiveFactor_of_compositionMultiplicity_ne_zero
    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B
    (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
    (fixedCosetTraceSupportImageRepresentation_brauerImageAction Q q hS B φ)
    ψ hmultiplicity

end

end Submission
