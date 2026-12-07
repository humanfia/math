import Submission.InvolutionDadeKernelSupport
import Submission.PrincipalBrauerFactorSupport

namespace Submission

noncomputable section

theorem ordinaryIrrep_mem_principalBlock_of_generalizedDecompositionNumber_ne_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G) (hu2 : u * u = 1)
    (hu : IsPGroup 2 (Subgroup.zpowers u))
    (φ : BrauerIrrep (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hφ : Quotient.mk' (Sum.inr φ :
        BlockVertex (Subgroup.centralizer (Subgroup.zpowers u : Set G))) =
      principalBlock (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hd : generalizedDecompositionNumber χ u φ ≠ 0) :
    Quotient.mk' (Sum.inl χ : BlockVertex G) = principalBlock G := by
  let B := Quotient.mk' (Sum.inl χ : BlockVertex G)
  let b := Quotient.mk' (Sum.inr φ :
    BlockVertex (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
  have hproduct :
      brauerHomomorphism (Subgroup.zpowers u) hu
          (blockIdempotentFixed (Subgroup.zpowers u) B) *
        blockIdempotent b ≠ 0 :=
    decompositionNumber_ne_zero_brauerProduct_of_dadeSectionFilter
      χ u hu (dadeSectionFilteredExpansion_of_involution χ u hu2 hu) φ hd
  have hpair : IsBrauerPair (Subgroup.zpowers u) b B := ⟨hu, hproduct⟩
  have hpairPrincipal : IsBrauerPair (Subgroup.zpowers u)
      (principalBlock
        (Subgroup.centralizer (Subgroup.zpowers u : Set G))) B := by
    rwa [← hφ]
  exact ambientBlock_eq_principal_of_local_principal_brauerPair
    (Subgroup.zpowers u) hu B hpairPrincipal

theorem generalizedDecompositionNumber_eq_zero_of_not_principalBlock_principalLocal
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G)
    (hχ : Quotient.mk' (Sum.inl χ : BlockVertex G) ≠ principalBlock G)
    (u : G) (hu2 : u * u = 1)
    (hu : IsPGroup 2 (Subgroup.zpowers u))
    (φ : BrauerIrrep (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hφ : Quotient.mk' (Sum.inr φ :
        BlockVertex (Subgroup.centralizer (Subgroup.zpowers u : Set G))) =
      principalBlock (Subgroup.centralizer (Subgroup.zpowers u : Set G))) :
    generalizedDecompositionNumber χ u φ = 0 := by
  by_contra hd
  exact hχ
    (ordinaryIrrep_mem_principalBlock_of_generalizedDecompositionNumber_ne_zero
      χ u hu2 hu φ hφ hd)

end

end Submission
