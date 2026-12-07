import Submission.NormalizerFactorOrbitBlockLabel
import Submission.BrauerFactorOrbitRecursion

namespace Submission

noncomputable section

def BrauerFactorOrbitNormalizerBlockUniqueAt
    {G : Type} [Group G] [Finite G] (Q : Subgroup G) : Prop :=
  ∀ (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B),
    factorOrbitNormalizerBlock Q hQ B x =
      factorOrbitNormalizerBlock Q hQ B y

theorem brauerFactorOrbitPretransitiveAt_of_normalizerBlockUnique
    {G : Type} [Group G] [Finite G] (Q : Subgroup G)
    (hunique : BrauerFactorOrbitNormalizerBlockUniqueAt Q) :
    BrauerFactorOrbitPretransitiveAt Q := by
  intro hQ B
  refine ⟨?_⟩
  intro x y
  have horbit :=
    (factorOrbitNormalizerBlock_eq_iff_mem Q hQ B x y).mp
      (hunique hQ B x y)
  exact (mem_brauerImageFactorOrbitFinset Q hQ B x y).mp horbit

theorem brauerFactorOrbitNormalizerBlockUniqueAt_of_pretransitive
    {G : Type} [Group G] [Finite G] (Q : Subgroup G)
    (hpretransitive : BrauerFactorOrbitPretransitiveAt Q) :
    BrauerFactorOrbitNormalizerBlockUniqueAt Q := by
  intro hQ B x y
  obtain ⟨n, hn⟩ := (hpretransitive hQ B).exists_smul_eq x y
  apply factorOrbitNormalizerBlock_eq_of_mem Q hQ B x y
  exact (mem_brauerImageFactorOrbitFinset Q hQ B x y).mpr ⟨n, hn⟩

theorem brauerFactorOrbitPretransitiveAt_iff_normalizerBlockUnique
    {G : Type} [Group G] [Finite G] (Q : Subgroup G) :
    BrauerFactorOrbitPretransitiveAt Q ↔
      BrauerFactorOrbitNormalizerBlockUniqueAt Q := by
  exact ⟨brauerFactorOrbitNormalizerBlockUniqueAt_of_pretransitive Q,
    brauerFactorOrbitPretransitiveAt_of_normalizerBlockUnique Q⟩

end

end Submission
