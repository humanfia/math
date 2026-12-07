import Submission.PrincipalCharacterProduct
import Submission.WeakClosureIsolation

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem nontrivial_character_involution_eq_neg_degree
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P)
    (χ : PrincipalOrdinaryIrrep G)
    (hχ : χ.1 ≠ trivialOrdinaryIrrep G)
    (hxχ : χ.1.character X.1 ≠ 0) :
    χ.1.character t = -χ.1.character 1 := by
  apply nontrivial_character_involution_eq_neg_degree_of_dichotomy
    hsmaller t P hcounter hcore X χ hχ hxχ
  exact principalBlock_character_second_eq_zero_or_involution_sq
    hsmaller t P hcounter hcore X χ

theorem nontrivial_principalBlock_final_summand_eq_zero
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P)
    (χ : PrincipalOrdinaryIrrep G)
    (hχ : χ.1 ≠ trivialOrdinaryIrrep G) :
    (χ.1.character 1 + χ.1.character t) * χ.1.character X.1 = 0 := by
  apply nontrivial_principalBlock_final_summand_eq_zero_of_dichotomy
    hsmaller t P hcounter hcore X χ hχ
  exact principalBlock_character_second_eq_zero_or_involution_sq
    hsmaller t P hcounter hcore X χ

theorem principalBlock_final_sum_eq_two
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      (χ.1.character 1 + χ.1.character t) * χ.1.character X.1 =
        (2 : ℂ) := by
  apply principalBlock_final_sum_eq_two_of_dichotomy
    hsmaller t P hcounter hcore X
  intro χ
  exact principalBlock_character_second_eq_zero_or_involution_sq
    hsmaller t P hcounter hcore X χ

theorem false_of_weakZStar_counterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) : False := by
  have htwo := principalBlock_final_sum_eq_two
    hsmaller t P hcounter hcore X
  have hzero := principalBlock_final_sum_eq_zero_of_counterexample
    t P hcounter X
  rw [hzero] at htwo
  norm_num at htwo

theorem not_isWeakZStarCounterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) : ¬ IsWeakZStarCounterexample G t P := by
  intro hcounter
  have hcore := oddCore_eq_bot_of_weakZStar_counterexample
    hsmaller t P hcounter
  let X := Classical.choice
    (nonempty_secondInvolutionWitness hsmaller t P hcounter hcore)
  exact false_of_weakZStar_counterexample
    hsmaller t P hcounter hcore X

theorem weakZStar_induction_step
    {G : Type} [Group G] [Fintype G] :
    WeakZStarForSmaller (Nat.card G) → WeakZStarConclusion G := by
  intro hsmaller t P ht1 ht2 hweak g
  by_contra hcommutator
  exact not_isWeakZStarCounterexample hsmaller t P
    ⟨ht1, ht2, hweak, ⟨g, hcommutator⟩⟩

theorem weaklyClosedIn_involution_commutator_mem_oddCore_public
    (G : Type) [Group G] [Fintype G]
    (t : G) (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (P : Sylow 2 G) (hweak : WeaklyClosedIn t P) :
    ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ oddCore G := by
  exact weakZStar_card_induction (@weakZStar_induction_step) G
    t P ht1 ht2 hweak

end

end Submission
