import Submission.PrincipalDegreeColumnOrthogonality
import Submission.WeakZStar
import Submission.Fusion

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem zpowers_isPGroup_two_of_involution
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht1 : t ≠ 1) (ht2 : t * t = 1) :
    IsPGroup 2 (Subgroup.zpowers t) := by
  have htorder : orderOf t = 2 := orderOf_eq_two_of_involution t ht1 ht2
  apply IsPGroup.of_card (n := 1)
  simp [Nat.card_eq_fintype_card, Fintype.card_zpowers, htorder]

theorem principalBlock_sum_second_mul_conj_involution_eq_zero
    {G : Type} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      χ.1.character X.1 * star (χ.1.character t) = 0 := by
  have hXt : ¬ IsConj X.1 t := by
    intro hconj
    exact X.2.2.2.2 hconj.symm
  exact principalBlock_column_orthogonality_of_isolated_involution
    X.1 t X.2.2.2.1 ht1 ht2 hisolated hXt
      (zpowers_isPGroup_two_of_involution t ht1 ht2)

theorem principalBlock_sum_second_mul_conj_degree_eq_zero
    {G : Type} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      χ.1.character X.1 * star (χ.1.character 1) = 0 := by
  exact principalBlock_degree_column_orthogonality
    X.1 X.2.2.1 X.2.2.2.1

theorem principalBlock_sum_second_mul_involution_eq_zero
    {G : Type} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      χ.1.character X.1 * χ.1.character t = 0 := by
  have htinv : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht2).symm
  calc
    ∑ χ : PrincipalOrdinaryIrrep G,
        χ.1.character X.1 * χ.1.character t =
        ∑ χ : PrincipalOrdinaryIrrep G,
          χ.1.character X.1 * star (χ.1.character t) := by
            apply Finset.sum_congr rfl
            intro χ _
            rw [ordinaryCharacter_involution_real χ.1 t htinv]
    _ = 0 := principalBlock_sum_second_mul_conj_involution_eq_zero
      t P X ht1 ht2 hisolated

theorem principalBlock_sum_second_mul_degree_eq_zero
    {G : Type} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      χ.1.character X.1 * χ.1.character 1 = 0 := by
  calc
    ∑ χ : PrincipalOrdinaryIrrep G,
        χ.1.character X.1 * χ.1.character 1 =
        ∑ χ : PrincipalOrdinaryIrrep G,
          χ.1.character X.1 * star (χ.1.character 1) := by
            apply Finset.sum_congr rfl
            intro χ _
            rw [ordinaryCharacter_involution_real χ.1 1 (by simp)]
    _ = 0 := principalBlock_sum_second_mul_conj_degree_eq_zero t P X

end

end Submission
