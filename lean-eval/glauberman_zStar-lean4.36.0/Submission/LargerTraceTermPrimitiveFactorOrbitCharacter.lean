import Submission.LargerTraceTermPrimitiveFactorOrbitCenter
import Submission.SubgroupConjugationTraceCharacter
import Submission.ConditionalFactorOrbitRemainderOrbitTrace

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

theorem factorOrbitStabilizerTraceCenter_eq_sum_primitiveFactorOrbitCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    factorOrbitStabilizerTraceCenter Q hQ B x q =
      ∑ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
        largerTraceTermPrimitiveFactorOrbitStabilizerCenter
          Q hQ B x q hS o := by
  apply Subtype.ext
  change factorOrbitStabilizerTraceTerm Q hQ B x q =
    (Subalgebra.val (Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q))))
      (∑ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
        largerTraceTermPrimitiveFactorOrbitStabilizerCenter
          Q hQ B x q hS o)
  rw [map_sum]
  change factorOrbitStabilizerTraceTerm Q hQ B x q =
    ∑ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
      traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
        (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o)
  rw [← map_sum, largerTraceTerm_eq_sum_primitiveFactorOrbitSum,
    traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra_largerTraceTerm]

noncomputable def largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G)) :=
  subgroupConjugationTraceCenter
    (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (largerTraceTermPrimitiveFactorOrbitStabilizerCenter
      Q hQ B x q hS o)

theorem factorOrbitCentralizerOrbitTraceCenter_eq_sum_primitiveFactorOrbitTrace
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    factorOrbitCentralizerOrbitTraceCenter Q hQ B x q =
      ∑ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
        largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
          Q hQ B x q hS o := by
  change factorOrbitCentralizerOrbitTraceCenter Q hQ B x q =
    ∑ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
      subgroupConjugationTraceCenter
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
        (largerTraceTermPrimitiveFactorOrbitStabilizerCenter
          Q hQ B x q hS o)
  rw [← subgroupConjugationTraceCenter_sum]
  rw [← factorOrbitStabilizerTraceCenter_eq_sum_primitiveFactorOrbitCenter]
  exact (subgroupConjugationTraceCenter_factorOrbitStabilizerTraceCenter
    Q hQ B x q).symm

theorem modularCentralCharacter_factorOrbitCentralizerOrbitTrace_eq_sum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    modularCentralCharacter φ
        (factorOrbitCentralizerOrbitTraceCenter Q hQ B x q) =
      ∑ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
        modularCentralCharacter φ
          (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
            Q hQ B x q hS o) := by
  rw [factorOrbitCentralizerOrbitTraceCenter_eq_sum_primitiveFactorOrbitTrace,
    map_sum]

theorem modularCentralCharacter_primitiveFactorOrbitCentralizerTrace_mul_finrank
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    modularCentralCharacter φ
        (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
          Q hQ B x q hS o) *
          (Module.finrank BrauerField φ.rep : BrauerField) =
      (Fintype.card
          (Subgroup.centralizer (Q : Set G) ⧸
            MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :
          BrauerField) *
        LinearMap.trace BrauerField φ.rep
          (modularGroupAlgebraAction φ
            (subgroupGroupAlgebraEmbedding
              (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
              (largerTraceTermPrimitiveFactorOrbitStabilizerCenter
                Q hQ B x q hS o).1)) :=
  modularCentralCharacter_subgroupConjugationTraceCenter_mul_finrank
    (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) φ
    (largerTraceTermPrimitiveFactorOrbitStabilizerCenter
      Q hQ B x q hS o)

end

end Submission
