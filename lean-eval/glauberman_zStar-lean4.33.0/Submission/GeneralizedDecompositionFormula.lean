import Submission.PrincipalBlockBrauerCharacter

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem generalizedDecomposition_formula
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (_hu : IsPGroup 2 (Subgroup.zpowers u))
    (v : TwoRegularElements
      (Subgroup.centralizer (Subgroup.zpowers u : Set G))) :
    χ.character (u * (v : G)) =
      ∑ φ : BrauerIrrep
          (Subgroup.centralizer (Subgroup.zpowers u : Set G)),
        generalizedDecompositionNumber χ u φ * φ.character v := by
  have hexpansion := congrArg
    (fun f : BrauerClassFunctions
        (Subgroup.centralizer (Subgroup.zpowers u : Set G)) => f.1 v)
    (generalizedDecomposition_expansion χ u)
  simpa [ordinarySectionClassFunction, Finset.sum_apply,
    smul_eq_mul] using hexpansion

end
end Submission
