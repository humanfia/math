import Submission.ProjectedCompositionOrbitSupportTransport
import Submission.NormalizerFactorOrbitBlockCharacter

namespace Submission

noncomputable section

theorem factorOrbitNormalizerBlock_eq_of_largerTraceTerm_stabilizer_smul
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (y z : LargerTraceTermPrimitiveFactor Q hQ B x q hS)
    (hyz : h • y = z) :
    factorOrbitNormalizerBlock
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B y.1 =
      factorOrbitNormalizerBlock
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B z.1 := by
  apply (factorOrbitNormalizerBlock_eq_iff_mem
    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B y.1 z.1).2
  rw [mem_brauerImageFactorOrbitFinset]
  refine ⟨fixedCosetStabilizerToTraceSupportNormalizerMonoidHom Q q h, ?_⟩
  exact congrArg Subtype.val hyz

theorem exists_shared_traceSupport_normalizer_character_of_projected_orbit_actions_ne_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ ξ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hφ : modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B φ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) ≠ 0)
    (hξ : modularRepresentationAction
      (fixedCosetTraceSupportImageRepresentation Q q hS B ξ)
      (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o) ≠ 0) :
    ∃ ψ η : BrauerIrrep
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
      brauerCompositionMultiplicity
          (fixedCosetTraceSupportImageRepresentation Q q hS B φ) ψ ≠ 0 ∧
        brauerCompositionMultiplicity
          (fixedCosetTraceSupportImageRepresentation Q q hS B ξ) η ≠ 0 ∧
        ∃ y z : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
            Quotient.mk'' y = o},
          Quotient.mk' (Sum.inr ψ : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
              brauerImagePrimitiveFactorBlock y.1.1 ∧
            Quotient.mk' (Sum.inr η : BlockVertex
              (Subgroup.centralizer
                (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) =
              brauerImagePrimitiveFactorBlock z.1.1 ∧
            ∃ h : MulAction.stabilizer
                (Subgroup.centralizer (Q : Set G)) q,
              h • y.1 = z.1 ∧
                ∃ θ : BrauerIrrep
                    (Subgroup.normalizer
                      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)),
                  modularCentralCharacter θ
                      (factorOrbitNormalizerCenter
                        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
                        hS B y.1.1) = 1 ∧
                    modularCentralCharacter θ
                      (factorOrbitNormalizerCenter
                        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
                        hS B z.1.1) = 1 := by
  obtain ⟨ψ, hψMultiplicity, y, hψLabel⟩ :=
    exists_projectedCompositionFactor_mem_orbit_of_action_ne_zero
      Q hQ B x q hS o φ hφ
  obtain ⟨η, hηMultiplicity, z, hηLabel⟩ :=
    exists_projectedCompositionFactor_mem_orbit_of_action_ne_zero
      Q hQ B x q hS o ξ hξ
  obtain ⟨h, hhyz⟩ :=
    exists_stabilizer_smul_eq_of_primitiveFactorOrbit_eq
      Q hQ B x q hS o y.1 z.1 y.2 z.2
  have hblocks : factorOrbitNormalizerBlock
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B y.1.1 =
      factorOrbitNormalizerBlock
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B z.1.1 :=
    factorOrbitNormalizerBlock_eq_of_largerTraceTerm_stabilizer_smul
      Q hQ B x q hS h y.1 z.1 hhyz
  obtain ⟨θ, hθy, hθz⟩ :=
    (factorOrbitNormalizerBlock_eq_iff_exists_character_one
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)
      hS B y.1.1 z.1.1).1 hblocks
  exact ⟨ψ, η, hψMultiplicity, hηMultiplicity,
    y, z, hψLabel, hηLabel, h, hhyz, θ, hθy, hθz⟩

end

end Submission
