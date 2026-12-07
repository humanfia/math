import Submission.LargerTraceTermPrimitiveFactorFinset

namespace Submission

noncomputable section

open scoped BigOperators

local instance largerTraceTermPrimitiveFactorOrbitsDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

abbrev LargerTraceTermPrimitiveFactorOrbitQuotient
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :=
  MulAction.orbitRel.Quotient
    (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (LargerTraceTermPrimitiveFactor Q hQ B x q hS)

noncomputable instance largerTraceTermPrimitiveFactorOrbitQuotientFintype
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    Fintype (LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :=
  Fintype.ofSurjective
    (fun y : LargerTraceTermPrimitiveFactor Q hQ B x q hS ↦
      (Quotient.mk'' y :
        LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS))
    (by
      intro o
      exact ⟨o.out, Quotient.out_eq o⟩)

noncomputable def largerTraceTermPrimitiveFactorOrbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :=
  ∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
      Quotient.mk'' y = o}, y.1.1.1

theorem largerTraceTerm_eq_sum_primitiveFactorOrbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    ∑ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
        largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o =
      factorOrbitLargerCentralizerTraceTerm Q hQ B x q := by
  calc
    ∑ o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS,
        largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o =
      ∑ y : LargerTraceTermPrimitiveFactor Q hQ B x q hS, y.1.1 := by
        exact Fintype.sum_fiberwise
          (fun y : LargerTraceTermPrimitiveFactor Q hQ B x q hS ↦
            (Quotient.mk'' y :
              LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS))
          (fun y ↦ y.1.1)
    _ = factorOrbitLargerCentralizerTraceTerm Q hQ B x q := by
      change (∑ y ∈ largerTraceTermPrimitiveFactorFinset Q hQ B x q hS,
        y.1.1) = factorOrbitLargerCentralizerTraceTerm Q hQ B x q
      exact largerTraceTermPrimitiveFactorFinset_sum Q hQ B x q hS

end

end Submission
