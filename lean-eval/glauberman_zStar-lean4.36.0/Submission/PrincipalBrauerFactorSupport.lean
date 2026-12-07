import Submission.ModularCentralCharacterUniqueness
import Submission.PrincipalSylowBrauerPair

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def modularCenterAugmentation
    (G : Type) [Group G] [Finite G] :
    ModularGroupAlgebraCenter G →ₐ[BrauerField] BrauerField :=
  modularGroupAlgebraAugmentation.comp
    (Subalgebra.val (Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField G)))

theorem modularCentralCharacter_eq_modularCenterAugmentation_of_principalBlock
    {G : Type} [Group G] [Finite G]
    (φ : BrauerIrrep G)
    (hφ : Quotient.mk' (Sum.inr φ : BlockVertex G) = principalBlock G) :
    modularCentralCharacter φ = modularCenterAugmentation G := by
  apply modularCenterAlgHom_eq_of_block_value_one _ _ (principalBlock G)
  · exact (modularCentralCharacter_blockIdempotent_eq_one_iff
      φ (principalBlock G)).2 hφ
  · exact principalBlock_augmentation_eq_one G

theorem modularCenterAugmentation_comp_brauerHomomorphismCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) :
    (modularCenterAugmentation (Subgroup.centralizer (Q : Set G))).comp
        (brauerHomomorphismCenter Q hQ) =
      modularCenterAugmentation G := by
  ext z
  change modularGroupAlgebraAugmentation
      (brauerHomomorphism Q hQ (modularCenterToBrauerFixed Q z)) =
    modularGroupAlgebraAugmentation z.1
  rw [modularGroupAlgebraAugmentation_eq_coeff_sum,
    brauerHomomorphism_coeff_sum,
    ← modularGroupAlgebraAugmentation_eq_coeff_sum]
  rfl

theorem inducedModularCentralCharacter_eq_modularCenterAugmentation_of_principalFactor
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (hx : brauerImagePrimitiveFactorBlock x =
      principalBlock (Subgroup.centralizer (Q : Set G))) :
    inducedModularCentralCharacter Q hQ (brauerImagePrimitiveFactorIrrep x) =
      modularCenterAugmentation G := by
  rw [inducedModularCentralCharacter,
    modularCentralCharacter_eq_modularCenterAugmentation_of_principalBlock
      (brauerImagePrimitiveFactorIrrep x)
      ((brauerImagePrimitiveFactorIrrep_block x).trans hx)]
  exact modularCenterAugmentation_comp_brauerHomomorphismCenter Q hQ

theorem ambientBlock_eq_principal_of_principal_brauerImagePrimitiveFactor
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (hx : brauerImagePrimitiveFactorBlock x =
      principalBlock (Subgroup.centralizer (Q : Set G))) :
    B = principalBlock G := by
  have hinduced :=
    inducedModularCentralCharacter_eq_modularCenterAugmentation_of_principalFactor
      Q hQ B x hx
  have hvalue : inducedModularCentralCharacter Q hQ
      (brauerImagePrimitiveFactorIrrep x) (blockIdempotentCenter B) = 1 :=
    inducedModularCentralCharacter_block_eq_one_of_primitiveFactor
      Q hQ B x (brauerImagePrimitiveFactorIrrep x)
        (brauerImagePrimitiveFactorIrrep_block x)
  have haugmentationB :
      modularGroupAlgebraAugmentation (blockIdempotent B) = 1 := by
    change modularCenterAugmentation G (blockIdempotentCenter B) = 1
    rw [← hinduced]
    exact hvalue
  have hproduct :
      blockIdempotent B * blockIdempotent (principalBlock G) ≠ 0 := by
    intro hzero
    have hmapped := congrArg modularGroupAlgebraAugmentation hzero
    rw [map_mul, haugmentationB, principalBlock_augmentation_eq_one,
      one_mul, map_zero] at hmapped
    exact one_ne_zero hmapped
  apply blockIdempotent_injective
  exact primitiveCentralIdempotent_eq_of_mul_ne_zero
    (blockIdempotent_primitive B)
    (blockIdempotent_primitive (principalBlock G)) hproduct

theorem ambientBlock_eq_principal_of_local_principal_brauerPair
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (hpair : IsBrauerPair Q
      (principalBlock (Subgroup.centralizer (Q : Set G))) B) :
    B = principalBlock G := by
  let x := brauerPairPrimitiveFactor Q hQ B
    (principalBlock (Subgroup.centralizer (Q : Set G))) hpair
  apply ambientBlock_eq_principal_of_principal_brauerImagePrimitiveFactor
    Q hQ B x
  apply blockIdempotent_injective
  rw [← brauerImagePrimitiveFactor_eq_blockIdempotent x]
  rfl

end

end Submission
