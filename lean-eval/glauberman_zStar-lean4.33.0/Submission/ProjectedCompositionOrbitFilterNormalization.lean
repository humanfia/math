import Submission.ProjectedCompositionMultiplicityStabilizerInvariance

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite
local instance projectedCompositionOrbitFilterNormalizationDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def projectedCompositionBlockFilter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS) : BrauerField :=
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
      (Module.finrank BrauerField ψ.rep : BrauerField)

theorem projectedCompositionBlockFilter_smul_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (h : MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS) :
    projectedCompositionBlockFilter Q hQ B x q hS φ (h • y) =
      projectedCompositionBlockFilter Q hQ B x q hS φ y := by
  exact projectedCompositionBlockFilterSum_smul_eq
    Q hQ B x q hS φ h y

theorem projectedCompositionBlockFilter_fiber_eq_out
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
      Quotient.mk'' y = o}) :
    projectedCompositionBlockFilter Q hQ B x q hS φ y.1 =
      projectedCompositionBlockFilter Q hQ B x q hS φ o.out := by
  have hquotient :
      (Quotient.mk'' y.1 :
          LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) =
        Quotient.mk'' o.out :=
    y.2.trans (Quotient.out_eq o).symm
  have horbit : y.1 ∈ MulAction.orbit
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) o.out :=
    MulAction.orbitRel_apply.mp (Quotient.exact' hquotient)
  obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp horbit
  rw [← hh]
  exact projectedCompositionBlockFilter_smul_eq
    Q hQ B x q hS φ h o.out

theorem projectedCompositionBlockFilter_fiber_sum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    (∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' y = o},
      projectedCompositionBlockFilter Q hQ B x q hS φ y.1) =
      (Fintype.card {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' y = o} : BrauerField) *
        projectedCompositionBlockFilter Q hQ B x q hS φ o.out := by
  simp_rw [projectedCompositionBlockFilter_fiber_eq_out
    Q hQ B x q hS φ o]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem trace_fixedCosetTraceSupportAction_orbitSum_eq_card_mul_outFilter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    LinearMap.trace BrauerField φ.rep
        (fixedCosetTraceSupportGroupAlgebraAction Q q φ
          (largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o)) =
      (Fintype.card {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' y = o} : BrauerField) *
        projectedCompositionBlockFilter Q hQ B x q hS φ o.out := by
  rw [trace_fixedCosetTraceSupportAction_orbitSum_eq_projectedBlockFilterDoubleSum]
  exact projectedCompositionBlockFilter_fiber_sum Q hQ B x q hS φ o

end

end Submission
