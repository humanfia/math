import Submission.FixedCosetStabilizerImageRepresentation

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite
local instance projectedCompositionMultiplicityStabilizerInvarianceDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem fixedCosetStabilizerImageRangeEquiv_groupAlgebraAction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (a : MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))
    (v : fixedCosetStabilizerImageRepresentation Q q hS B φ) :
    fixedCosetStabilizerImageRangeEquiv Q q hS B φ
        (modularRepresentationAction
          (fixedCosetStabilizerImageRepresentation Q q hS B φ)
          (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q a) v) =
      modularRepresentationAction
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ) a
        (fixedCosetStabilizerImageRangeEquiv Q q hS B φ v) := by
  induction a using MonoidAlgebra.induction_on with
  | of c =>
      simpa only [modularRepresentationAction, MonoidAlgebra.of_apply,
        Representation.asAlgebraHom_single, one_smul,
        traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra,
        MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
        using fixedCosetStabilizerImageRangeEquiv_rho Q q hS B φ c v
  | add a b ha hb =>
      rw [map_add, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, map_add, ha, hb]
  | smul r a ha =>
      rw [map_smul, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, map_smul, ha]

theorem fixedCosetStabilizerImageRangeEquiv_conj_groupAlgebraAction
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
    (fixedCosetStabilizerImageRangeEquiv Q q hS B φ).conj
        (modularRepresentationAction
          (fixedCosetStabilizerImageRepresentation Q q hS B φ)
          (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q a)) =
      modularRepresentationAction
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ) a := by
  ext v
  simpa only [LinearEquiv.conj_apply_apply,
    LinearEquiv.apply_symm_apply] using
      fixedCosetStabilizerImageRangeEquiv_groupAlgebraAction
        Q q hS B φ a
        ((fixedCosetStabilizerImageRangeEquiv Q q hS B φ).symm v)

theorem trace_fixedCosetStabilizerImage_embeddedAction_eq_traceSupportImage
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
    LinearMap.trace BrauerField
        (fixedCosetStabilizerImageRepresentation Q q hS B φ)
        (modularRepresentationAction
          (fixedCosetStabilizerImageRepresentation Q q hS B φ)
          (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q a)) =
      LinearMap.trace BrauerField
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
        (modularRepresentationAction
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ) a) := by
  rw [← fixedCosetStabilizerImageRangeEquiv_conj_groupAlgebraAction]
  exact (LinearMap.trace_conj'
    (modularRepresentationAction
      (fixedCosetStabilizerImageRepresentation Q q hS B φ)
      (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q a))
    (fixedCosetStabilizerImageRangeEquiv Q q hS B φ)).symm

theorem trace_fixedCosetStabilizerImage_smulPrimitiveFactor_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS) :
    LinearMap.trace BrauerField
        (fixedCosetStabilizerImageRepresentation Q q hS B φ)
        (modularRepresentationAction
          (fixedCosetStabilizerImageRepresentation Q q hS B φ)
          (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
            (h • y).1.1)) =
      LinearMap.trace BrauerField
        (fixedCosetStabilizerImageRepresentation Q q hS B φ)
        (modularRepresentationAction
          (fixedCosetStabilizerImageRepresentation Q q hS B φ)
          (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
            y.1.1)) := by
  change LinearMap.trace BrauerField
      (fixedCosetStabilizerImageRepresentation Q q hS B φ)
      (modularRepresentationAction
        (fixedCosetStabilizerImageRepresentation Q q hS B φ)
        (traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
          (normalizerCentralizerGroupAlgebraConjugation
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
            (fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h)
            y.1.1))) = _
  rw [traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra_conjugation,
    groupAlgebraConjugation_apply]
  let V := fixedCosetStabilizerImageRepresentation Q q hS B φ
  let action := modularRepresentationAction V
  let embedded := traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra
    Q q y.1.1
  change LinearMap.trace BrauerField V
      (action (MonoidAlgebra.single h 1 * embedded *
        MonoidAlgebra.single h⁻¹ 1)) =
    LinearMap.trace BrauerField V (action embedded)
  calc
    LinearMap.trace BrauerField V
        (action (MonoidAlgebra.single h 1 * embedded *
          MonoidAlgebra.single h⁻¹ 1)) =
      LinearMap.trace BrauerField V
        (action (MonoidAlgebra.single h 1) * action embedded *
          action (MonoidAlgebra.single h⁻¹ 1)) := by
      apply congrArg (LinearMap.trace BrauerField V)
      rw [map_mul action, map_mul action]
    _ = LinearMap.trace BrauerField V
        (action (MonoidAlgebra.single h⁻¹ 1) *
          action (MonoidAlgebra.single h 1) * action embedded) :=
      LinearMap.trace_mul_cycle BrauerField _ _ _
    _ = LinearMap.trace BrauerField V
        (action (MonoidAlgebra.single h⁻¹ 1 *
          MonoidAlgebra.single h 1 * embedded)) := by
      apply congrArg (LinearMap.trace BrauerField V)
      rw [map_mul action, map_mul action]
    _ = LinearMap.trace BrauerField V (action embedded) := by
      rw [MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel,
        ← MonoidAlgebra.one_def, one_mul]

theorem trace_projectedSupportAction_smulPrimitiveFactor_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS) :
    LinearMap.trace BrauerField
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
        (modularRepresentationAction
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
          (h • y).1.1) =
      LinearMap.trace BrauerField
        (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
        (modularRepresentationAction
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
          y.1.1) := by
  rw [← trace_fixedCosetStabilizerImage_embeddedAction_eq_traceSupportImage,
    ← trace_fixedCosetStabilizerImage_embeddedAction_eq_traceSupportImage]
  exact trace_fixedCosetStabilizerImage_smulPrimitiveFactor_eq
    Q hQ B x q hS φ h y

theorem projectedCompositionBlockFilterSum_smul_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS) :
    (∑ ψ ∈ Finset.univ.filter fun ψ : BrauerIrrep
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) ↦
          Quotient.mk' (Sum.inr ψ : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
            brauerImagePrimitiveFactorBlock (h • y).1,
        (brauerCompositionMultiplicity
            (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ :
              BrauerField) *
          (Module.finrank BrauerField ψ.rep : BrauerField)) =
      ∑ ψ ∈ Finset.univ.filter fun ψ : BrauerIrrep
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) ↦
          Quotient.mk' (Sum.inr ψ : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
            brauerImagePrimitiveFactorBlock y.1,
        (brauerCompositionMultiplicity
            (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ :
              BrauerField) *
          (Module.finrank BrauerField ψ.rep : BrauerField) := by
  rw [← trace_projectedSupportAction_primitiveFactor_eq_blockFilterSum
      Q hQ B x q hS (h • y) φ,
    ← trace_projectedSupportAction_primitiveFactor_eq_blockFilterSum
      Q hQ B x q hS y φ]
  exact trace_projectedSupportAction_smulPrimitiveFactor_eq
    Q hQ B x q hS φ h y

end

end Submission
