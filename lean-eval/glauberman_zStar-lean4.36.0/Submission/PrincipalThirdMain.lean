import Submission.PrincipalFactorOrbitRecursion
import Submission.InvolutionPrincipalBrauerPair
import Submission.ThirdMainOrbitCollapse
import Submission.PrincipalHalfOrderBrauerCharacter

namespace Submission

noncomputable section

theorem thirdMain_principalBlock_centralizer
    {G : Type} [Group G] [Finite G]
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers u))
    (b : BrauerBlock
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hpair : IsBrauerPair (Subgroup.zpowers u) b (principalBlock G)) :
    b = principalBlock
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)) := by
  exact thirdMain_principalBlock_centralizer_of_factor_pretransitive
    u hu1 hu2 hQ
      (principalBrauerFactorOrbitPretransitive (Subgroup.zpowers u) hQ)
    b hpair

theorem secondMain_principalBlock_decompositionNumber_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : PrincipalOrdinaryIrrep G)
    (u : G) (hu1 : u ≠ 1) (hu2 : u * u = 1)
    (hu : IsPGroup 2 (Subgroup.zpowers u))
    (φ : BrauerIrrep (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hφ : Quotient.mk' (Sum.inr φ :
        BlockVertex (Subgroup.centralizer (Subgroup.zpowers u : Set G))) ≠
      principalBlock (Subgroup.centralizer (Subgroup.zpowers u : Set G))) :
    generalizedDecompositionNumber χ.1 u φ = 0 := by
  by_contra hd
  have hpair := secondMain_principalBlock_correspondence χ u hu2 hu φ hd
  exact hφ (thirdMain_principalBlock_centralizer u hu1 hu2 hu _ hpair)

theorem principalBlock_character_involutionProduct_eq_halfOrderPower
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R)
    (χ : PrincipalOrdinaryIrrep G) :
    χ.1.character (involutionProduct t P X g) =
      χ.1.character
        (halfOrderPower t P X hcounter.1 hcounter.2.1 g) := by
  apply principalBlock_character_involutionProduct_eq_halfOrderPower_of_support
    hsmaller t P hcounter hcore X g R hRweak χ
  intro φ hφ
  apply secondMain_principalBlock_decompositionNumber_eq_zero
    χ (halfOrderPower t P X hcounter.1 hcounter.2.1 g)
  · exact halfOrderPower_ne_one t P X hcounter.1 hcounter.2.1 g
  · exact halfOrderPower_sq t P X hcounter.1 hcounter.2.1 g
  · exact second_involution_zpowers_isPGroup _
      (halfOrderPower_ne_one t P X hcounter.1 hcounter.2.1 g)
      (halfOrderPower_sq t P X hcounter.1 hcounter.2.1 g)
  · exact hφ

end

end Submission
