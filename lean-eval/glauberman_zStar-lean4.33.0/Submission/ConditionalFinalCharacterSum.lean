import Submission.NontrivialCharacterInvolution

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem character_second_eq_zero_or_involution_sq_of_product_relations
    {G : Type*} [Group G]
    (χ : OrdinaryIrrep G) (t x : G)
    (hfirst : χ.character t * χ.character x =
      χ.character 1 * χ.character (t * x))
    (hsecond : χ.character (t * x) * χ.character t =
      χ.character 1 * χ.character x) :
    χ.character x = 0 ∨
      χ.character t ^ 2 = χ.character 1 ^ 2 := by
  by_cases hx : χ.character x = 0
  · exact Or.inl hx
  · right
    apply mul_left_cancel₀ hx
    calc
      χ.character x * χ.character t ^ 2 =
          (χ.character t * χ.character x) * χ.character t := by ring
      _ = (χ.character 1 * χ.character (t * x)) *
          χ.character t := by rw [hfirst]
      _ = χ.character 1 *
          (χ.character (t * x) * χ.character t) := by ring
      _ = χ.character 1 *
          (χ.character 1 * χ.character x) := by rw [hsecond]
      _ = χ.character x * χ.character 1 ^ 2 := by ring

theorem nontrivial_character_involution_eq_neg_degree_of_dichotomy
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P)
    (χ : PrincipalOrdinaryIrrep G)
    (hχ : χ.1 ≠ trivialOrdinaryIrrep G)
    (hxχ : χ.1.character X.1 ≠ 0)
    (hdichotomy : χ.1.character X.1 = 0 ∨
      χ.1.character t ^ 2 = χ.1.character 1 ^ 2) :
    χ.1.character t = -χ.1.character 1 := by
  have hsq := hdichotomy.resolve_left hxχ
  rcases character_involution_eq_degree_or_neg_degree χ.1 t hsq with
    hpositive | hnegative
  · exact (nontrivial_character_involution_ne_degree
      hsmaller t P hcounter hcore χ hχ hpositive).elim
  · exact hnegative

theorem nontrivial_principalBlock_final_summand_eq_zero_of_dichotomy
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P)
    (χ : PrincipalOrdinaryIrrep G)
    (hχ : χ.1 ≠ trivialOrdinaryIrrep G)
    (hdichotomy : χ.1.character X.1 = 0 ∨
      χ.1.character t ^ 2 = χ.1.character 1 ^ 2) :
    (χ.1.character 1 + χ.1.character t) * χ.1.character X.1 = 0 := by
  by_cases hxχ : χ.1.character X.1 = 0
  · rw [hxχ, mul_zero]
  · rw [nontrivial_character_involution_eq_neg_degree_of_dichotomy
      hsmaller t P hcounter hcore X χ hχ hxχ hdichotomy]
    ring

theorem principalBlock_final_sum_eq_two_of_dichotomy
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P)
    (hdichotomy : ∀ χ : PrincipalOrdinaryIrrep G,
      χ.1.character X.1 = 0 ∨
        χ.1.character t ^ 2 = χ.1.character 1 ^ 2) :
    ∑ χ : PrincipalOrdinaryIrrep G,
      (χ.1.character 1 + χ.1.character t) * χ.1.character X.1 =
        (2 : ℂ) := by
  rw [Finset.sum_eq_single (principalTrivialOrdinaryIrrep G)]
  · simpa only [principalTrivialOrdinaryIrrep] using
      trivial_character_final_summand_eq_two t X.1
  · intro χ _ hχ
    have hχUnderlying : χ.1 ≠ trivialOrdinaryIrrep G := by
      intro hχeq
      apply hχ
      apply Subtype.ext
      exact hχeq
    exact nontrivial_principalBlock_final_summand_eq_zero_of_dichotomy
      hsmaller t P hcounter hcore X χ hχUnderlying (hdichotomy χ)
  · simp

end

end Submission
