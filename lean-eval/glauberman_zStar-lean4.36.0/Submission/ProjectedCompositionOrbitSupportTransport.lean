import Submission.ProjectedCompositionOrbitSupportLabel

namespace Submission

noncomputable section

theorem exists_stabilizer_smul_eq_of_primitiveFactorOrbit_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (y z : LargerTraceTermPrimitiveFactor Q hQ B x q hS)
    (hy : Quotient.mk'' y = o) (hz : Quotient.mk'' z = o) :
    ∃ h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q,
      h • y = z := by
  have hquotient :
      (Quotient.mk'' z :
          LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) =
        Quotient.mk'' y := hz.trans hy.symm
  have horbit : z ∈ MulAction.orbit
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) y :=
    MulAction.orbitRel_apply.mp (Quotient.exact' hquotient)
  exact MulAction.mem_orbit_iff.mp horbit

theorem exists_orbit_supports_and_stabilizer_of_characters_one
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (ψ η : BrauerIrrep
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))
    (hψ : modularCentralCharacter ψ
      (largerTraceTermPrimitiveFactorOrbitSupportCenter
        Q hQ B x q hS o) = 1)
    (hη : modularCentralCharacter η
      (largerTraceTermPrimitiveFactorOrbitSupportCenter
        Q hQ B x q hS o) = 1) :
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
          h • y.1 = z.1 := by
  obtain ⟨y, hy⟩ :=
    (modularCentralCharacter_primitiveFactorOrbitSupportCenter_eq_one_iff
      Q hQ B x q hS o ψ).mp hψ
  obtain ⟨z, hz⟩ :=
    (modularCentralCharacter_primitiveFactorOrbitSupportCenter_eq_one_iff
      Q hQ B x q hS o η).mp hη
  exact ⟨y, z, hy, hz,
    exists_stabilizer_smul_eq_of_primitiveFactorOrbit_eq
      Q hQ B x q hS o y.1 z.1 y.2 z.2⟩

end

end Submission
