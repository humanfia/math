import Submission.ProjectedCompositionOrbitFiberSupport
import Submission.SubgroupConjugationTraceAction

namespace Submission

noncomputable section

theorem modularRepresentationAction_eq_zero_of_centralRange_action_eq_zero
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (e : ModularGroupAlgebraCenter G)
    (z : MonoidAlgebra BrauerField G)
    (hez : e.1 * z = z) (hz : IsIdempotentElem z)
    (hrange : modularRepresentationAction
      (brauerSubrepresentation V (modularCentralActionRange V e)) z = 0) :
    modularRepresentationAction V z = 0 := by
  apply LinearMap.ext
  intro v
  let w := modularRepresentationAction V z v
  have hwRange : w ∈ modularCentralActionRange V e := by
    refine ⟨w, ?_⟩
    change modularRepresentationAction V e.1 w = w
    dsimp only [w]
    calc
      modularRepresentationAction V e.1
          (modularRepresentationAction V z v) =
        modularRepresentationAction V (e.1 * z) v := by
          rw [map_mul]
          rfl
      _ = modularRepresentationAction V z v := by rw [hez]
  let wRange : modularCentralActionRange V e := ⟨w, hwRange⟩
  have hrestricted := LinearMap.congr_fun hrange wRange
  have hwZero : modularRepresentationAction V z w = 0 := by
    have hval := congrArg Subtype.val hrestricted
    simp only [modularRepresentationAction_subrepresentation_val,
      LinearMap.zero_apply] at hval
    dsimp only [wRange] at hval
    exact hval
  have hwFixed : modularRepresentationAction V z w = w := by
    dsimp only [w]
    calc
      modularRepresentationAction V z
          (modularRepresentationAction V z v) =
        modularRepresentationAction V (z * z) v := by
          rw [map_mul]
          rfl
      _ = modularRepresentationAction V z v := by rw [hz.eq]
  change w = 0
  exact hwFixed.symm.trans hwZero

theorem modularSubgroupAction_primitiveFactorOrbitCenter_eq_zero_of_projectedAction_eq_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hzero : modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) = 0) :
    modularSubgroupGroupAlgebraAction
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) φ
      (largerTraceTermPrimitiveFactorOrbitStabilizerCenter
        Q hQ B x q hS o).1 = 0 := by
  change modularSubgroupGroupAlgebraAction
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) φ
      (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
        (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o)) = 0
  rw [modularSubgroupGroupAlgebraAction_traceSupportEmbedding]
  change modularRepresentationAction
      (fixedCosetTraceSupportRepresentation Q q φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) = 0
  exact modularRepresentationAction_eq_zero_of_centralRange_action_eq_zero
    (fixedCosetTraceSupportRepresentation Q q φ)
    (fixedCosetTraceSupportBrauerImageCenter Q q hS B)
    (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o)
    (brauerImage_mul_largerTraceTermPrimitiveFactorOrbitSum
      Q hQ B x q hS o)
    (largerTraceTermPrimitiveFactorOrbitSum_isIdempotent Q hQ B x q hS o)
    hzero

theorem modularCentralCharacter_primitiveFactorOrbitTrace_eq_zero_of_projectedAction_eq_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hzero : modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) = 0) :
    modularCentralCharacter φ
      (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
        Q hQ B x q hS o) = 0 := by
  exact modularCentralCharacter_primitiveFactorOrbitTrace_eq_zero_of_restrictedAction_eq_zero
    Q hQ B x q hS o φ
      (modularSubgroupAction_primitiveFactorOrbitCenter_eq_zero_of_projectedAction_eq_zero
        Q hQ B x q hS o φ hzero)

theorem projectedOrbitSum_action_ne_zero_of_primitiveFactorOrbitTrace_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hcharacter : modularCentralCharacter φ
      (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
        Q hQ B x q hS o) ≠ 0) :
    modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) ≠ 0 := by
  intro hzero
  exact hcharacter
    (modularCentralCharacter_primitiveFactorOrbitTrace_eq_zero_of_projectedAction_eq_zero
      Q hQ B x q hS o φ hzero)

theorem primitiveFactorOrbitTrace_ne_zero_has_support_in_every_fiber_block
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hcharacter : modularCentralCharacter φ
      (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
        Q hQ B x q hS o) ≠ 0) :
    ∀ z : {z : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' z = o},
      ∃ ψ : BrauerIrrep
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
        brauerCompositionMultiplicity
            (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0 ∧
          Quotient.mk' (Sum.inr ψ : BlockVertex
            (Subgroup.centralizer
              (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
            brauerImagePrimitiveFactorBlock z.1.1 := by
  exact projectedOrbitSum_action_ne_zero_has_support_in_every_fiber_block
    Q hQ B x q hS o φ
      (projectedOrbitSum_action_ne_zero_of_primitiveFactorOrbitTrace_ne_zero
        Q hQ B x q hS o φ hcharacter)

end

end Submission
