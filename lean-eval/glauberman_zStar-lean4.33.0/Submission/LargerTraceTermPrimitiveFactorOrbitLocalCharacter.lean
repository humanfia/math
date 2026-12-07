import Submission.LargerTraceTermPrimitiveFactorOrbitCenter

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite
local instance largerTraceTermPrimitiveFactorOrbitLocalCharacterDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

noncomputable def largerTraceTermPrimitiveFactorOrbitSupportCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    ModularGroupAlgebraCenter
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :=
  ⟨largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o, by
    rw [Subalgebra.mem_center_iff]
    intro z
    exact (largerTraceTermPrimitiveFactorOrbitSum_central
      Q hQ B x q hS o z).symm⟩

theorem largerTraceTermPrimitiveFactorOrbitSupportCenter_eq_sum_factorCenters
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS) :
    largerTraceTermPrimitiveFactorOrbitSupportCenter Q hQ B x q hS o =
      ∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
          Quotient.mk'' y = o},
        brauerImagePrimitiveFactorCenter y.1.1 := by
  apply Subtype.ext
  change largerTraceTermPrimitiveFactorOrbitSum Q hQ B x q hS o =
    (Subalgebra.val (Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))))
      (∑ y : {y : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
          Quotient.mk'' y = o},
        brauerImagePrimitiveFactorCenter y.1.1)
  rw [map_sum]
  rfl

theorem modularCentralCharacter_largerTraceTermPrimitiveFactorOrbitSupportCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (y : LargerTraceTermPrimitiveFactor Q hQ B x q hS) :
    modularCentralCharacter (brauerImagePrimitiveFactorIrrep y.1)
        (largerTraceTermPrimitiveFactorOrbitSupportCenter
          Q hQ B x q hS o) =
      if Quotient.mk'' y = o then 1 else 0 := by
  rw [largerTraceTermPrimitiveFactorOrbitSupportCenter_eq_sum_factorCenters,
    map_sum]
  by_cases hy : Quotient.mk'' y = o
  · rw [if_pos hy]
    let yFiber : {z : LargerTraceTermPrimitiveFactor Q hQ B x q hS //
        Quotient.mk'' z = o} := ⟨y, hy⟩
    rw [Fintype.sum_eq_single yFiber]
    · change modularCentralCharacter (brauerImagePrimitiveFactorIrrep y.1)
        (brauerImagePrimitiveFactorCenter y.1) = 1
      rw [modularCentralCharacter_primitiveFactor, if_pos]
      exact brauerImagePrimitiveFactorIrrep_block y.1
    · intro z hzy
      rw [modularCentralCharacter_primitiveFactor, if_neg]
      intro hlabel
      have hblocks : brauerImagePrimitiveFactorBlock y.1 =
          brauerImagePrimitiveFactorBlock z.1.1 :=
        (brauerImagePrimitiveFactorIrrep_block y.1).symm.trans hlabel
      have hfactors : y.1 = z.1.1 :=
        brauerImagePrimitiveFactorBlock_injective hblocks
      apply hzy
      apply Subtype.ext
      apply Subtype.ext
      exact hfactors.symm
  · rw [if_neg hy]
    apply Fintype.sum_eq_zero
    intro z
    rw [modularCentralCharacter_primitiveFactor, if_neg]
    intro hlabel
    have hblocks : brauerImagePrimitiveFactorBlock y.1 =
        brauerImagePrimitiveFactorBlock z.1.1 :=
      (brauerImagePrimitiveFactorIrrep_block y.1).symm.trans hlabel
    have hfactors : y.1 = z.1.1 :=
      brauerImagePrimitiveFactorBlock_injective hblocks
    apply hy
    calc
      Quotient.mk'' y = Quotient.mk'' z.1 := by
        congr 1
        apply Subtype.ext
        exact hfactors
      _ = o := z.2

end

end Submission
