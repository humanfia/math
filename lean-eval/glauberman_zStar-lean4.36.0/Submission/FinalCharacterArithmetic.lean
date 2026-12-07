import Submission.SecondInvolutionCharacterColumns

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem ordinaryIrrep_ker_normal
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) :
    (MonoidHom.ker (FDRep.ρ χ.rep)).Normal :=
  MonoidHom.normal_ker (FDRep.ρ χ.rep)

theorem character_involution_eq_degree_or_neg_degree
    {G : Type*} [Group G]
    (χ : OrdinaryIrrep G) (t : G)
    (hsq : χ.character t ^ 2 = χ.character 1 ^ 2) :
    χ.character t = χ.character 1 ∨
      χ.character t = -χ.character 1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp hsq

theorem trivial_character_final_summand_eq_two
    {G : Type*} [Group G] [Finite G]
    (t x : G) :
    ((trivialOrdinaryIrrep G).character 1 +
      (trivialOrdinaryIrrep G).character t) *
        (trivialOrdinaryIrrep G).character x = (2 : ℂ) := by
  rw [trivialOrdinaryIrrep_character,
    trivialOrdinaryIrrep_character, trivialOrdinaryIrrep_character]
  norm_num

theorem principalBlock_final_sum_eq_zero_of_isolated
    {G : Type} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      (χ.1.character 1 + χ.1.character t) * χ.1.character X.1 = 0 := by
  calc
    ∑ χ : PrincipalOrdinaryIrrep G,
        (χ.1.character 1 + χ.1.character t) * χ.1.character X.1 =
        (∑ χ : PrincipalOrdinaryIrrep G,
          χ.1.character X.1 * χ.1.character 1) +
        ∑ χ : PrincipalOrdinaryIrrep G,
          χ.1.character X.1 * χ.1.character t := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro χ _
            ring
    _ = 0 := by
      rw [principalBlock_sum_second_mul_degree_eq_zero t P X,
        principalBlock_sum_second_mul_involution_eq_zero
          t P X ht1 ht2 hisolated,
        zero_add]

end

end Submission
