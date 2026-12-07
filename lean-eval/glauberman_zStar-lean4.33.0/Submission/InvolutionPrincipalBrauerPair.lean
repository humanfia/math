import Submission.InvolutionDadeKernelSupport
import Submission.PrincipalBlocks

namespace Submission

noncomputable section

theorem secondMain_principalBlock_correspondence
    {G : Type} [Group G] [Finite G]
    (χ : PrincipalOrdinaryIrrep G) (u : G) (hu2 : u * u = 1)
    (hu : IsPGroup 2 (Subgroup.zpowers u))
    (φ : BrauerIrrep
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hd : generalizedDecompositionNumber χ.1 u φ ≠ 0) :
    IsBrauerPair (Subgroup.zpowers u)
      (Quotient.mk' (Sum.inr φ :
        BlockVertex
          (Subgroup.centralizer (Subgroup.zpowers u : Set G))))
      (principalBlock G) := by
  refine ⟨hu, ?_⟩
  rw [← χ.2]
  exact decompositionNumber_ne_zero_brauerProduct_of_dadeSectionFilter
    χ.1 u hu
      (dadeSectionFilteredExpansion_of_involution χ.1 u hu2 hu) φ hd

end

end Submission
