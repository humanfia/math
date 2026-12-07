import Submission.ProjectedCompositionOrbitNormalizerSupport
import Submission.ProjectedCompositionMultiplicityStabilizerInvariance

namespace Submission

noncomputable section

theorem representationAction_groupAlgebraConjugation_ne_zero_iff
    {G V : Type*} [Group G]
    [AddCommGroup V] [Module BrauerField V]
    (action : MonoidAlgebra BrauerField G →ₐ[BrauerField]
      Module.End BrauerField V)
    (g : G) (a : MonoidAlgebra BrauerField G) :
    action (groupAlgebraConjugation g a) ≠ 0 ↔ action a ≠ 0 := by
  constructor
  · intro hconjugate ha
    apply hconjugate
    rw [groupAlgebraConjugation_apply, map_mul, map_mul, ha, mul_zero,
      zero_mul]
  · intro ha hconjugate
    apply ha
    have hinverse : groupAlgebraConjugation g⁻¹
        (groupAlgebraConjugation g a) = a := by
      simp only [groupAlgebraConjugation_apply, inv_inv, mul_assoc,
        MonoidAlgebra.single_mul_single, one_mul]
      rw [← mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel,
        one_mul]
      rw [← MonoidAlgebra.one_def, one_mul, mul_one]
    have hrecover : action (groupAlgebraConjugation g⁻¹
        (groupAlgebraConjugation g a)) = 0 := by
      rw [groupAlgebraConjugation_apply, map_mul, map_mul, hconjugate,
        mul_zero, zero_mul]
    rwa [hinverse] at hrecover

theorem fixedCosetStabilizerImage_action_ne_zero_iff
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (a : MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) :
    modularRepresentationAction
        (fixedCosetStabilizerImageRepresentation Q q hS B φ)
        (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q a) ≠ 0 ↔
      modularRepresentationAction
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ) a ≠ 0 := by
  constructor
  · intro hstabilizer hlocal
    apply hstabilizer
    apply (fixedCosetStabilizerImageRangeEquiv Q q hS B φ).conj.injective
    rw [map_zero,
      fixedCosetStabilizerImageRangeEquiv_conj_groupAlgebraAction,
      hlocal]
  · intro hlocal hstabilizer
    apply hlocal
    rw [← fixedCosetStabilizerImageRangeEquiv_conj_groupAlgebraAction,
      hstabilizer, map_zero]

theorem projectedPrimitiveFactorAction_smul_ne_zero_iff
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS) :
    modularRepresentationAction
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ) (h • y).1.1 ≠ 0 ↔
      modularRepresentationAction
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ) y.1.1 ≠ 0 := by
  rw [← fixedCosetStabilizerImage_action_ne_zero_iff Q q hS B φ,
    ← fixedCosetStabilizerImage_action_ne_zero_iff Q q hS B φ]
  have hconjugation :=
    traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra_conjugation
      Q q h y.1.1
  change traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
      (h • y).1.1 =
    groupAlgebraConjugation h
      (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q y.1.1)
      at hconjugation
  rw [hconjugation]
  exact representationAction_groupAlgebraConjugation_ne_zero_iff
    (modularRepresentationAction
      (fixedCosetStabilizerImageRepresentation Q q hS B φ)) h
      (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q y.1.1)

theorem exists_projectedCompositionFactor_of_smul_action_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS)
    (haction : modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ) y.1.1 ≠ 0) :
    ∃ ψ : BrauerIrrep
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
      brauerCompositionMultiplicity
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0 ∧
        Quotient.mk' (Sum.inr ψ : BlockVertex
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
          brauerImagePrimitiveFactorBlock (h • y).1 := by
  have htransported :=
    (projectedPrimitiveFactorAction_smul_ne_zero_iff
      Q hQ B x q hS φ h y).2 haction
  obtain ⟨ψ, hψMultiplicity, hψCharacter⟩ :=
    exists_brauerIrrep_of_nonzero_central_idempotent_action
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (brauerImagePrimitiveFactorCenter (h • y).1)
      (h • y).1.2.1.1 htransported
  refine ⟨ψ, hψMultiplicity, ?_⟩
  rw [modularCentralCharacter_primitiveFactor] at hψCharacter
  split at hψCharacter
  · assumption
  · exact (zero_ne_one hψCharacter).elim

end

end Submission
