import Submission.ConditionalFactorOrbitRemainderOrbitCharacters

namespace Submission

noncomputable section

def BrauerFactorOrbitPretransitiveAt
    {G : Type} [Group G] [Finite G] (Q : Subgroup G) : Prop :=
  ∀ (hQ : IsPGroup 2 Q) (B : BrauerBlock G),
    MulAction.IsPretransitive
      (Subgroup.normalizer (Q : Set G))
      (BrauerImagePrimitiveFactor Q hQ B)

def BrauerFactorOrbitCharacterComparisonAt
    {G : Type} [Group G] [Finite G] (Q : Subgroup G) : Prop :=
  ∀ (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B),
    ∀ o ∈ nonidentityFixedNormalizerCosetOrbits Q,
      modularCentralCharacter (brauerImagePrimitiveFactorIrrep x)
          (factorOrbitCentralizerOrbitTraceCenter
            Q hQ B x (Quotient.out o)) =
        modularCentralCharacter (brauerImagePrimitiveFactorIrrep y)
          (factorOrbitCentralizerOrbitTraceCenter
            Q hQ B x (Quotient.out o))

theorem brauerFactorOrbitPretransitiveAt_of_characterComparison
    {G : Type} [Group G] [Finite G] (Q : Subgroup G)
    (hcomparison : BrauerFactorOrbitCharacterComparisonAt Q) :
    BrauerFactorOrbitPretransitiveAt Q := by
  intro hQ B
  exact brauerImagePrimitiveFactor_isPretransitive_of_orbit_character_eq
    Q hQ B (hcomparison hQ B)

theorem brauerFactorOrbitPretransitive_of_recursive_characterComparison
    {G : Type} [Group G] [Finite G]
    (recursiveStep : ∀ Q : Subgroup G,
      (∀ S : Subgroup G, Q < S → BrauerFactorOrbitPretransitiveAt S) →
        BrauerFactorOrbitCharacterComparisonAt Q) :
    ∀ Q : Subgroup G, BrauerFactorOrbitPretransitiveAt Q := by
  intro Q
  apply subgroup_strictSupergroup_induction BrauerFactorOrbitPretransitiveAt
  intro R hsuper
  exact brauerFactorOrbitPretransitiveAt_of_characterComparison
    R (recursiveStep R hsuper)

end

end Submission
