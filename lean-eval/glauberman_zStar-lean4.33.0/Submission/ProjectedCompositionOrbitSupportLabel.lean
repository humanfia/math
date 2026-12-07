import Submission.ProjectedCompositionOrbitSupport

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite
local instance projectedCompositionOrbitSupportLabelDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem modularCentralCharacter_primitiveFactorOrbitSupportCenter_eq_one_iff
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (ψ : BrauerIrrep
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) :
    modularCentralCharacter ψ
        (largerTraceTermPrimitiveFactorOrbitSupportCenter
          Q hQ B x q hS o) = 1 ↔
      ∃ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
          Quotient.mk'' y = o},
          Quotient.mk' (Sum.inr ψ : BlockVertex
            (Subgroup.centralizer
              (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
          brauerImagePrimitiveFactorBlock y.1.1 := by
  constructor
  · intro hone
    rw [largerTraceTermPrimitiveFactorOrbitSupportCenter_eq_sum_factorCenters,
      map_sum] at hone
    have hsum := ne_of_eq_of_ne hone one_ne_zero
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    refine ⟨y, ?_⟩
    rw [modularCentralCharacter_primitiveFactor] at hy
    by_contra hlabel
    rw [if_neg hlabel] at hy
    exact hy rfl
  · rintro ⟨y, hy⟩
    have hcharacters : modularCentralCharacter ψ =
        modularCentralCharacter (brauerImagePrimitiveFactorIrrep y.1.1) := by
      apply modularCenterAlgHom_eq_of_block_value_one _ _
        (brauerImagePrimitiveFactorBlock y.1.1)
      · exact (modularCentralCharacter_blockIdempotent_eq_one_iff ψ
          (brauerImagePrimitiveFactorBlock y.1.1)).mpr hy
      · exact (modularCentralCharacter_blockIdempotent_eq_one_iff
          (brauerImagePrimitiveFactorIrrep y.1.1)
          (brauerImagePrimitiveFactorBlock y.1.1)).mpr
            (brauerImagePrimitiveFactorIrrep_block y.1.1)
    rw [hcharacters,
      modularCentralCharacter_largerTraceTermPrimitiveFactorOrbitSupportCenter,
      if_pos y.2]

theorem exists_projectedCompositionFactor_mem_orbit_of_action_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (haction : modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) ≠ 0) :
    ∃ ψ : BrauerIrrep
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
      brauerCompositionMultiplicity
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0 ∧
        ∃ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
            Quotient.mk'' y = o},
          Quotient.mk' (Sum.inr ψ : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
            brauerImagePrimitiveFactorBlock y.1.1 := by
  obtain ⟨ψ, hψMultiplicity, hψCharacter⟩ :=
    exists_projectedCompositionFactor_of_orbitSum_action_ne_zero
      Q hQ B x q hS o φ haction
  exact ⟨ψ, hψMultiplicity,
    (modularCentralCharacter_primitiveFactorOrbitSupportCenter_eq_one_iff
      Q hQ B x q hS o ψ).mp hψCharacter⟩

end

end Submission
