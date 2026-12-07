import Submission.LargerTraceTermPrimitiveFactorOrbitRestrictedAction
import Submission.LargerTraceTermPrimitiveFactorOrbitLocalCharacter

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

noncomputable def fixedCosetTraceSupportGroupAlgebraAction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    MonoidAlgebra BrauerField
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) →ₐ[BrauerField]
      Module.End BrauerField φ.rep :=
  representationGroupAlgebraActionOf
    ((FDRep.ρ φ.rep).comp
      (traceSupportCentralizerToCentralizerMonoidHom Q q))

theorem modularSubgroupGroupAlgebraAction_traceSupportEmbedding
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (a : MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) :
    modularSubgroupGroupAlgebraAction
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) φ
        (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q a) =
      fixedCosetTraceSupportGroupAlgebraAction Q q φ a := by
  induction a using MonoidAlgebra.induction_on with
  | of h =>
      simp [modularSubgroupGroupAlgebraAction,
        fixedCosetTraceSupportGroupAlgebraAction,
        traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra,
        representationGroupAlgebraActionOf,
        traceSupportCentralizerToFixedCosetStabilizerMonoidHom]
  | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb]
  | smul r a ha =>
      rw [map_smul, map_smul, map_smul, ha]

theorem trace_fixedCosetTraceSupportAction_orbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    LinearMap.trace BrauerField φ.rep
        (fixedCosetTraceSupportGroupAlgebraAction Q q φ
          (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o)) =
      ∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
          Quotient.mk'' y = o},
        LinearMap.trace BrauerField φ.rep
          (fixedCosetTraceSupportGroupAlgebraAction Q q φ y.1.1.1) := by
  rw [largerTraceTermPrimitiveFactorOrbitSum, map_sum, map_sum]
  apply Finset.sum_congr
  · ext y
    simp
  · intro y _
    rfl

theorem modularCentralCharacter_primitiveFactorOrbitTrace_mul_finrank_eq_factorTraceSum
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
        ∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
            Quotient.mk'' y = o},
          LinearMap.trace BrauerField φ.rep
            (fixedCosetTraceSupportGroupAlgebraAction Q q φ y.1.1.1) := by
  rw [modularCentralCharacter_primitiveFactorOrbitTrace_mul_finrank_eq_restrictedTrace]
  change _ * LinearMap.trace BrauerField φ.rep
      (modularSubgroupGroupAlgebraAction
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) φ
        (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
          (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o))) = _
  rw [modularSubgroupGroupAlgebraAction_traceSupportEmbedding,
    trace_fixedCosetTraceSupportAction_orbitSum]

end

end Submission
