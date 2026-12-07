import Submission.LargerTraceTermPrimitiveFactorCompositionTrace

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite
local instance largerTraceTermPrimitiveFactorBlockIndicatorDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem trace_fixedCosetTraceSupportAction_primitiveFactor_eq_blockIndicatorSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    LinearMap.trace BrauerField φ.rep
        (fixedCosetTraceSupportGroupAlgebraAction Q q φ y.1.1) =
      ∑ ψ : BrauerIrrep
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
        if Quotient.mk' (Sum.inr ψ : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
            brauerImagePrimitiveFactorBlock y.1 then
          (brauerCompositionMultiplicity
              (fixedCosetTraceSupportRepresentation Q q φ) ψ : BrauerField) *
            (Module.finrank BrauerField ψ.rep : BrauerField)
        else 0 := by
  rw [trace_fixedCosetTraceSupportAction_primitiveFactor,
    modularCentralCompositionTrace]
  apply Fintype.sum_congr
  intro ψ
  rw [modularCentralCharacter_primitiveFactor]
  split_ifs <;> simp

theorem trace_fixedCosetTraceSupportAction_primitiveFactor_eq_blockFilterSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    LinearMap.trace BrauerField φ.rep
        (fixedCosetTraceSupportGroupAlgebraAction Q q φ y.1.1) =
      ∑ ψ ∈ Finset.univ.filter fun ψ : BrauerIrrep
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) ↦
          Quotient.mk' (Sum.inr ψ : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
            brauerImagePrimitiveFactorBlock y.1,
        (brauerCompositionMultiplicity
            (fixedCosetTraceSupportRepresentation Q q φ) ψ : BrauerField) *
          (Module.finrank BrauerField ψ.rep : BrauerField) := by
  rw [trace_fixedCosetTraceSupportAction_primitiveFactor_eq_blockIndicatorSum]
  rw [Finset.sum_filter]

theorem trace_fixedCosetTraceSupportAction_orbitSum_eq_blockFilterDoubleSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    LinearMap.trace BrauerField φ.rep
        (fixedCosetTraceSupportGroupAlgebraAction Q q φ
          (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o)) =
      ∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
          Quotient.mk'' y = o},
        ∑ ψ ∈ Finset.univ.filter fun ψ : BrauerIrrep
            (Subgroup.centralizer
              (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) ↦
            Quotient.mk' (Sum.inr ψ : BlockVertex
                (Subgroup.centralizer
                  (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
              brauerImagePrimitiveFactorBlock y.1.1,
          (brauerCompositionMultiplicity
              (fixedCosetTraceSupportRepresentation Q q φ) ψ : BrauerField) *
            (Module.finrank BrauerField ψ.rep : BrauerField) := by
  rw [trace_fixedCosetTraceSupportAction_orbitSum]
  apply Finset.sum_congr
  · ext y
    simp
  · intro y _
    exact trace_fixedCosetTraceSupportAction_primitiveFactor_eq_blockFilterSum
      Q hQ B x q hS y.1 φ

end

end Submission
