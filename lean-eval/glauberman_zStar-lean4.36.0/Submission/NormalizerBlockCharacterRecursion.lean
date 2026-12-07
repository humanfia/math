import Submission.NormalizerFactorOrbitBlockCharacter

namespace Submission

noncomputable section

def BrauerFactorOrbitNormalizerSharedCharacterAt
    {G : Type} [Group G] [Finite G] (Q : Subgroup G) : Prop :=
  ∀ (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B),
    ∃ η : BrauerIrrep (Subgroup.normalizer (Q : Set G)),
      modularCentralCharacter η (factorOrbitNormalizerCenter Q hQ B x) = 1 ∧
      modularCentralCharacter η (factorOrbitNormalizerCenter Q hQ B y) = 1

theorem brauerFactorOrbitNormalizerSharedCharacterAt_of_pretransitive
    {G : Type} [Group G] [Finite G] (Q : Subgroup G)
    (hpretransitive : BrauerFactorOrbitPretransitiveAt Q) :
    BrauerFactorOrbitNormalizerSharedCharacterAt Q := by
  intro hQ B x y
  apply (factorOrbitNormalizerBlock_eq_iff_exists_character_one
    Q hQ B x y).mp
  exact brauerFactorOrbitNormalizerBlockUniqueAt_of_pretransitive
    Q hpretransitive hQ B x y

theorem brauerFactorOrbitPretransitiveAt_of_normalizerSharedCharacter
    {G : Type} [Group G] [Finite G] (Q : Subgroup G)
    (hshared : BrauerFactorOrbitNormalizerSharedCharacterAt Q) :
    BrauerFactorOrbitPretransitiveAt Q := by
  apply brauerFactorOrbitPretransitiveAt_of_normalizerBlockUnique Q
  intro hQ B x y
  exact (factorOrbitNormalizerBlock_eq_iff_exists_character_one
    Q hQ B x y).mpr (hshared hQ B x y)

theorem brauerFactorOrbitPretransitiveAt_iff_normalizerSharedCharacter
    {G : Type} [Group G] [Finite G] (Q : Subgroup G) :
    BrauerFactorOrbitPretransitiveAt Q ↔
      BrauerFactorOrbitNormalizerSharedCharacterAt Q := by
  exact ⟨brauerFactorOrbitNormalizerSharedCharacterAt_of_pretransitive Q,
    brauerFactorOrbitPretransitiveAt_of_normalizerSharedCharacter Q⟩

theorem brauerFactorOrbitPretransitive_of_recursive_normalizerSharedCharacter
    {G : Type} [Group G] [Finite G]
    (recursiveStep : ∀ Q : Subgroup G,
      (∀ S : Subgroup G, Q < S → BrauerFactorOrbitPretransitiveAt S) →
        BrauerFactorOrbitNormalizerSharedCharacterAt Q) :
    ∀ Q : Subgroup G, BrauerFactorOrbitPretransitiveAt Q := by
  intro Q
  apply subgroup_strictSupergroup_induction BrauerFactorOrbitPretransitiveAt
  intro R hsuper
  exact brauerFactorOrbitPretransitiveAt_of_normalizerSharedCharacter
    R (recursiveStep R hsuper)

end

end Submission
