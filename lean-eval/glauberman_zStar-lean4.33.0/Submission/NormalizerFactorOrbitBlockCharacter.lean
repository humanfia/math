import Submission.NormalizerBlockUniquenessRecursion

namespace Submission

noncomputable section

local instance normalizerFactorOrbitBlockCharacterDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem modularCentralCharacter_factorOrbitNormalizerCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (η : BrauerIrrep (Subgroup.normalizer (Q : Set G))) :
    modularCentralCharacter η (factorOrbitNormalizerCenter Q hQ B x) =
      if Quotient.mk' (Sum.inr η :
          BlockVertex (Subgroup.normalizer (Q : Set G))) =
        factorOrbitNormalizerBlock Q hQ B x then 1 else 0 := by
  have hcenter : factorOrbitNormalizerCenter Q hQ B x =
      blockIdempotentCenter (factorOrbitNormalizerBlock Q hQ B x) := by
    apply Subtype.ext
    exact factorOrbitNormalizerCenter_eq_blockIdempotent Q hQ B x
  rw [hcenter, modularCentralCharacter_blockIdempotentCenter]
  by_cases h : Quotient.mk' (Sum.inr η :
      BlockVertex (Subgroup.normalizer (Q : Set G))) =
      factorOrbitNormalizerBlock Q hQ B x <;> simp [h]

theorem factorOrbitNormalizerBlock_eq_iff_exists_character_one
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B) :
    factorOrbitNormalizerBlock Q hQ B x =
        factorOrbitNormalizerBlock Q hQ B y ↔
      ∃ η : BrauerIrrep (Subgroup.normalizer (Q : Set G)),
        modularCentralCharacter η (factorOrbitNormalizerCenter Q hQ B x) = 1 ∧
        modularCentralCharacter η (factorOrbitNormalizerCenter Q hQ B y) = 1 := by
  constructor
  · intro hblock
    obtain ⟨η, hη⟩ :=
      exists_brauerIrrep_mem_block (factorOrbitNormalizerBlock Q hQ B x)
    refine ⟨η, ?_, ?_⟩
    · rw [modularCentralCharacter_factorOrbitNormalizerCenter,
        if_pos hη]
    · rw [modularCentralCharacter_factorOrbitNormalizerCenter,
        if_pos (hη.trans hblock)]
  · rintro ⟨η, hx, hy⟩
    have hxBlock : Quotient.mk' (Sum.inr η :
          BlockVertex (Subgroup.normalizer (Q : Set G))) =
        factorOrbitNormalizerBlock Q hQ B x := by
      apply (modularCentralCharacter_blockIdempotent_eq_one_iff η
        (factorOrbitNormalizerBlock Q hQ B x)).mp
      have hcenter : blockIdempotentCenter
          (factorOrbitNormalizerBlock Q hQ B x) =
          factorOrbitNormalizerCenter Q hQ B x := by
        apply Subtype.ext
        exact (factorOrbitNormalizerCenter_eq_blockIdempotent Q hQ B x).symm
      rwa [hcenter]
    have hyBlock : Quotient.mk' (Sum.inr η :
          BlockVertex (Subgroup.normalizer (Q : Set G))) =
        factorOrbitNormalizerBlock Q hQ B y := by
      apply (modularCentralCharacter_blockIdempotent_eq_one_iff η
        (factorOrbitNormalizerBlock Q hQ B y)).mp
      have hcenter : blockIdempotentCenter
          (factorOrbitNormalizerBlock Q hQ B y) =
          factorOrbitNormalizerCenter Q hQ B y := by
        apply Subtype.ext
        exact (factorOrbitNormalizerCenter_eq_blockIdempotent Q hQ B y).symm
      rwa [hcenter]
    exact hxBlock.symm.trans hyBlock

end

end Submission
