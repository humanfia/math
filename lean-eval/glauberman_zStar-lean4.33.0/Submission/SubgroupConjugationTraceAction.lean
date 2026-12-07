import Submission.CentralScalarSimpleSupport
import Submission.LargerTraceTermPrimitiveFactorOrbitCharacter
import Submission.SubgroupConjugationTraceRestrictedAction

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

private theorem brauerIrrep_rep_nontrivial_for_conjugationTrace
    {G : Type} [Group G] (φ : BrauerIrrep G) : Nontrivial φ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton φ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
  apply le_antisymm bot_le
  intro v _
  exact Subsingleton.elim v 0

theorem modularGroupAlgebraAction_subgroupConjugationTraceTerm_eq_zero
    {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (φ : BrauerIrrep G)
    (z : ModularGroupAlgebraCenter H)
    (hzero : modularSubgroupGroupAlgebraAction H φ z.1 = 0)
    (q : G ⧸ H) :
    modularGroupAlgebraAction φ
        (subgroupConjugationTraceTerm H z q) = 0 := by
  refine QuotientGroup.induction_on q ?_
  intro g
  rw [subgroupConjugationTraceTerm_mk, map_mul, map_mul,
    modularGroupAlgebraAction_subgroupGroupAlgebraEmbedding, hzero,
    mul_zero, zero_mul]

theorem modularGroupAlgebraAction_subgroupConjugationTrace_eq_zero
    {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (φ : BrauerIrrep G)
    (z : ModularGroupAlgebraCenter H)
    (hzero : modularSubgroupGroupAlgebraAction H φ z.1 = 0) :
    modularGroupAlgebraAction φ (subgroupConjugationTrace H z) = 0 := by
  rw [subgroupConjugationTrace, map_sum]
  apply Finset.sum_eq_zero
  intro q _
  exact modularGroupAlgebraAction_subgroupConjugationTraceTerm_eq_zero
    H φ z hzero q

theorem modularCentralCharacter_subgroupConjugationTraceCenter_eq_zero
    {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (φ : BrauerIrrep G)
    (z : ModularGroupAlgebraCenter H)
    (hzero : modularSubgroupGroupAlgebraAction H φ z.1 = 0) :
    modularCentralCharacter φ (subgroupConjugationTraceCenter H z) = 0 := by
  letI : Nontrivial φ.rep :=
    brauerIrrep_rep_nontrivial_for_conjugationTrace φ
  have haction := modularGroupAlgebraAction_subgroupConjugationTrace_eq_zero
    H φ z hzero
  have hscalar := modularGroupAlgebraAction_center_eq_smul_one φ
    (subgroupConjugationTraceCenter H z)
  have hsmul : modularCentralCharacter φ
        (subgroupConjugationTraceCenter H z) •
          (1 : Module.End BrauerField φ.rep) =
      (0 : BrauerField) • (1 : Module.End BrauerField φ.rep) := by
    rw [zero_smul]
    exact hscalar.symm.trans haction
  exact (smul_left_injective BrauerField
    (M := Module.End BrauerField φ.rep)
      (one_ne_zero : (1 : Module.End BrauerField φ.rep) ≠ 0)) hsmul

theorem modularCentralCharacter_primitiveFactorOrbitTrace_eq_zero_of_restrictedAction_eq_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (o : LargerTraceTermPrimitiveFactorOrbitQuotient Q hQ B x q hS)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hzero : modularSubgroupGroupAlgebraAction
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) φ
      (largerTraceTermPrimitiveFactorOrbitStabilizerCenter
        Q hQ B x q hS o).1 = 0) :
    modularCentralCharacter φ
        (largerTraceTermPrimitiveFactorOrbitCentralizerTraceCenter
          Q hQ B x q hS o) = 0 := by
  exact modularCentralCharacter_subgroupConjugationTraceCenter_eq_zero
    (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) φ
    (largerTraceTermPrimitiveFactorOrbitStabilizerCenter
      Q hQ B x q hS o) hzero

end

end Submission
