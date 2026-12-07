import Submission.SubgroupReverseInduction

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem factorOrbitNormalizerTraceFusionRemainder_character_eq_of_orbit
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B)
    (horbit : ∀ o ∈ nonidentityFixedNormalizerCosetOrbits Q,
      modularCentralCharacter (brauerImagePrimitiveFactorIrrep x)
          (factorOrbitCentralizerOrbitTraceCenter
            Q hQ B x (Quotient.out o)) =
        modularCentralCharacter (brauerImagePrimitiveFactorIrrep y)
          (factorOrbitCentralizerOrbitTraceCenter
            Q hQ B x (Quotient.out o))) :
    modularCentralCharacter (brauerImagePrimitiveFactorIrrep x)
        (factorOrbitNormalizerTraceFusionRemainder Q hQ B x) =
      modularCentralCharacter (brauerImagePrimitiveFactorIrrep y)
        (factorOrbitNormalizerTraceFusionRemainder Q hQ B x) := by
  have hremainder : factorOrbitNormalizerTraceFusionRemainder Q hQ B x =
      ∑ o ∈ nonidentityFixedNormalizerCosetOrbits Q,
        factorOrbitCentralizerOrbitTraceCenter
          Q hQ B x (Quotient.out o) := by
    apply Subtype.ext
    rw [factorOrbitNormalizerTraceFusionRemainder_val_eq_orbit_sum]
    symm
    exact map_sum
      (Subalgebra.val (Subalgebra.center BrauerField
        (MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)))))
      (fun o ↦ factorOrbitCentralizerOrbitTraceCenter
        Q hQ B x (Quotient.out o))
      (nonidentityFixedNormalizerCosetOrbits Q)
  rw [hremainder, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro o ho
  exact horbit o ho

theorem brauerImagePrimitiveFactor_isPretransitive_of_orbit_character_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (horbit : ∀ x y : BrauerImagePrimitiveFactor Q hQ B,
      ∀ o ∈ nonidentityFixedNormalizerCosetOrbits Q,
        modularCentralCharacter (brauerImagePrimitiveFactorIrrep x)
            (factorOrbitCentralizerOrbitTraceCenter
              Q hQ B x (Quotient.out o)) =
          modularCentralCharacter (brauerImagePrimitiveFactorIrrep y)
            (factorOrbitCentralizerOrbitTraceCenter
              Q hQ B x (Quotient.out o))) :
    MulAction.IsPretransitive
      (Subgroup.normalizer (Q : Set G))
      (BrauerImagePrimitiveFactor Q hQ B) := by
  apply brauerImagePrimitiveFactor_isPretransitive_of_remainder_character_eq
  intro x y
  exact factorOrbitNormalizerTraceFusionRemainder_character_eq_of_orbit
    Q hQ B x y (horbit x y)

end

end Submission
