import Submission.LargerTraceTermCentralImageProjection

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite
local instance largerTraceTermProjectedCompositionTraceDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem brauerImage_mul_largerTraceTermPrimitiveFactorOrbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    brauerHomomorphism (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS
          (blockIdempotentFixed
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) B) *
        largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o =
      largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o := by
  rw [largerTraceTermPrimitiveFactorOrbitSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simpa only using (brauerImage_mul_primitiveFactor
    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B y.1.1)

theorem trace_projectedSupportAction_primitiveFactor_eq_blockFilterSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    LinearMap.trace BrauerField
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
        (modularRepresentationAction
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ) y.1.1) =
      ∑ ψ ∈ Finset.univ.filter fun ψ : BrauerIrrep
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) ↦
          Quotient.mk' (Sum.inr ψ : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
            brauerImagePrimitiveFactorBlock y.1,
        (brauerCompositionMultiplicity
            (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ :
              BrauerField) *
          (Module.finrank BrauerField ψ.rep : BrauerField) := by
  let V := fixedCosetTraceSupportImageRepresentation Q q hS B φ
  calc
    LinearMap.trace BrauerField V
        (modularRepresentationAction V y.1.1) =
      modularCentralCompositionTrace V
        (brauerImagePrimitiveFactorCenter y.1) :=
          trace_modularRepresentationAction_center_eq_compositionTrace
            V (brauerImagePrimitiveFactorCenter y.1)
    _ = ∑ ψ ∈ Finset.univ.filter fun ψ : BrauerIrrep
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) ↦
          Quotient.mk' (Sum.inr ψ : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
            brauerImagePrimitiveFactorBlock y.1,
        (brauerCompositionMultiplicity V ψ : BrauerField) *
          (Module.finrank BrauerField ψ.rep : BrauerField) := by
      rw [modularCentralCompositionTrace, Finset.sum_filter]
      apply Fintype.sum_congr
      intro ψ
      rw [modularCentralCharacter_primitiveFactor]
      split_ifs <;> simp

theorem trace_fixedCosetTraceSupportAction_orbitSum_eq_projectedBlockFilterDoubleSum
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
              (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ :
                BrauerField) *
            (Module.finrank BrauerField ψ.rep : BrauerField) := by
  change LinearMap.trace BrauerField
      (fixedCosetTraceSupportRepresentation Q q φ)
      (modularRepresentationAction
        (fixedCosetTraceSupportRepresentation Q q φ)
        (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o)) = _
  rw [trace_modularRepresentationAction_eq_centralRange
    (fixedCosetTraceSupportRepresentation Q q φ)
    (fixedCosetTraceSupportBrauerImageCenter Q q hS B)
    (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o)
    (brauerImage_mul_largerTraceTermPrimitiveFactorOrbitSum
      Q hQ B x q hS o)]
  rw [largerTraceTermPrimitiveFactorOrbitSum, map_sum, map_sum]
  apply Finset.sum_congr
  · ext y
    simp
  · intro y _
    exact trace_projectedSupportAction_primitiveFactor_eq_blockFilterSum
      Q hQ B x q hS y.1 φ

end

end Submission
