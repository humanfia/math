import Submission.ConditionalFactorOrbitRemainderSupportGrowth
import Submission.NormalizerBlockCharacterRecursion

namespace Submission

noncomputable section

theorem modularCentralCharacter_factorOrbitNormalizerCenter_eq_one_of_pretransitive
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (hpretransitive : BrauerFactorOrbitPretransitiveAt Q)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (η : BrauerIrrep (Subgroup.normalizer (Q : Set G)))
    (hη : modularCentralCharacter η
      (factorOrbitNormalizerCenter Q hQ B x) = 1)
    (y : BrauerImagePrimitiveFactor Q hQ B) :
    modularCentralCharacter η
      (factorOrbitNormalizerCenter Q hQ B y) = 1 := by
  have hblock : factorOrbitNormalizerBlock Q hQ B x =
      factorOrbitNormalizerBlock Q hQ B y :=
    brauerFactorOrbitNormalizerBlockUniqueAt_of_pretransitive
      Q hpretransitive hQ B x y
  have hcenter : factorOrbitNormalizerCenter Q hQ B x =
      factorOrbitNormalizerCenter Q hQ B y := by
    apply Subtype.ext
    rw [factorOrbitNormalizerCenter_eq_blockIdempotent,
      factorOrbitNormalizerCenter_eq_blockIdempotent, hblock]
  rw [← hcenter]
  exact hη

theorem modularCentralCharacter_strictSupportNormalizerCenter_eq_one_of_recursive_pretransitive
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hq : q ∈ nonidentityFixedNormalizerCosets Q)
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (hsuper : ∀ S : Subgroup G, Q < S → BrauerFactorOrbitPretransitiveAt S)
    (x : BrauerImagePrimitiveFactor
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B)
    (η : BrauerIrrep
      (Subgroup.normalizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))
    (hη : modularCentralCharacter η
      (factorOrbitNormalizerCenter
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B x) = 1)
    (y : BrauerImagePrimitiveFactor
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B) :
    modularCentralCharacter η
      (factorOrbitNormalizerCenter
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B y) = 1 := by
  apply modularCentralCharacter_factorOrbitNormalizerCenter_eq_one_of_pretransitive
    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B
      (hsuper (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
        (nonidentityFixedNormalizerCoset_strict_traceSupportTwoSubgroup
          Q hQ q hq).1)
    x η hη y

end

end Submission
