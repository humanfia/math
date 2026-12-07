import Submission.InvolutionPrincipalBrauerPair
import Submission.IsolatedPrincipalThirdMainTransfer

namespace Submission

noncomputable section

theorem secondMain_principalBlock_decompositionNumber_eq_zero_of_isolated_involution
    {G : Type} [Group G] [Finite G]
    (χ : PrincipalOrdinaryIrrep G)
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (hisolated : ∀ g : G,
      (g * u * g⁻¹) * u = u * (g * u * g⁻¹) → g * u * g⁻¹ = u)
    (hu : IsPGroup 2 (Subgroup.zpowers u))
    (φ : BrauerIrrep (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hφ : Quotient.mk' (Sum.inr φ :
        BlockVertex (Subgroup.centralizer (Subgroup.zpowers u : Set G))) ≠
      principalBlock (Subgroup.centralizer (Subgroup.zpowers u : Set G))) :
    generalizedDecompositionNumber χ.1 u φ = 0 := by
  by_contra hd
  have hpair := secondMain_principalBlock_correspondence χ u hu2 hu φ hd
  exact hφ
    (thirdMain_principalBlock_centralizer_of_isolated_involution_via_transfer
      u hu1 hu2 hisolated hu _ hpair)

end

end Submission
