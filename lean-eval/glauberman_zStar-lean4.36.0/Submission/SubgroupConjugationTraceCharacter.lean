import Submission.SubgroupConjugationTrace
import Submission.ModularCentralCharacter

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

theorem subgroupConjugationTraceCenter_sum
    {G : Type} [Group G] [Finite G] (H : Subgroup G)
    {ι : Type} [Fintype ι]
    (z : ι → ModularGroupAlgebraCenter H) :
    subgroupConjugationTraceCenter H (∑ i, z i) =
      ∑ i, subgroupConjugationTraceCenter H (z i) := by
  apply Subtype.ext
  change subgroupConjugationTrace H (∑ i, z i) =
    (Subalgebra.val (Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField G)))
      (∑ i, subgroupConjugationTraceCenter H (z i))
  rw [map_sum]
  change (∑ q : G ⧸ H,
      subgroupConjugationTraceTerm H (∑ i, z i) q) =
    ∑ i, ∑ q : G ⧸ H, subgroupConjugationTraceTerm H (z i) q
  have hterm (q : G ⧸ H) :
      subgroupConjugationTraceTerm H (∑ i, z i) q =
        ∑ i, subgroupConjugationTraceTerm H (z i) q := by
    refine QuotientGroup.induction_on q ?_
    intro g
    rw [subgroupConjugationTraceTerm_mk]
    change MonoidAlgebra.single g 1 *
          subgroupGroupAlgebraEmbedding H
            ((Subalgebra.val (Subalgebra.center BrauerField
              (MonoidAlgebra BrauerField H))) (∑ i, z i)) *
          MonoidAlgebra.single g⁻¹ 1 =
        ∑ i, MonoidAlgebra.single g 1 *
          subgroupGroupAlgebraEmbedding H (z i).1 *
          MonoidAlgebra.single g⁻¹ 1
    rw [map_sum, map_sum, Finset.mul_sum]
    simp only [Finset.sum_mul]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]

theorem trace_modularGroupAlgebraAction_subgroupConjugationTraceTerm
    {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (φ : BrauerIrrep G)
    (z : ModularGroupAlgebraCenter H) (q : G ⧸ H) :
    LinearMap.trace BrauerField φ.rep
        (modularGroupAlgebraAction φ
          (subgroupConjugationTraceTerm H z q)) =
      LinearMap.trace BrauerField φ.rep
        (modularGroupAlgebraAction φ
          (subgroupGroupAlgebraEmbedding H z.1)) := by
  refine QuotientGroup.induction_on q ?_
  intro g
  rw [subgroupConjugationTraceTerm_mk]
  rw [show modularGroupAlgebraAction φ
        (MonoidAlgebra.single g 1 * subgroupGroupAlgebraEmbedding H z.1 *
          MonoidAlgebra.single g⁻¹ 1) =
      modularGroupAlgebraAction φ (MonoidAlgebra.single g 1) *
        modularGroupAlgebraAction φ (subgroupGroupAlgebraEmbedding H z.1) *
        modularGroupAlgebraAction φ (MonoidAlgebra.single g⁻¹ 1) by
      rw [map_mul, map_mul]]
  rw [LinearMap.trace_mul_cycle]
  rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel,
    ← MonoidAlgebra.one_def, map_one, one_mul]

theorem modularCentralCharacter_subgroupConjugationTraceCenter_mul_finrank
    {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (φ : BrauerIrrep G)
    (z : ModularGroupAlgebraCenter H) :
    modularCentralCharacter φ (subgroupConjugationTraceCenter H z) *
        (Module.finrank BrauerField φ.rep : BrauerField) =
      (Fintype.card (G ⧸ H) : BrauerField) *
        LinearMap.trace BrauerField φ.rep
          (modularGroupAlgebraAction φ
            (subgroupGroupAlgebraEmbedding H z.1)) := by
  have hcentral := modularGroupAlgebraAction_center_eq_smul_one φ
    (subgroupConjugationTraceCenter H z)
  have hcentralTrace := congrArg (LinearMap.trace BrauerField φ.rep) hcentral
  have hsum :
      LinearMap.trace BrauerField φ.rep
          (modularGroupAlgebraAction φ
            (subgroupConjugationTrace H z)) =
        (Fintype.card (G ⧸ H) : BrauerField) *
          LinearMap.trace BrauerField φ.rep
            (modularGroupAlgebraAction φ
              (subgroupGroupAlgebraEmbedding H z.1)) := by
    rw [subgroupConjugationTrace, map_sum, map_sum]
    simp_rw [trace_modularGroupAlgebraAction_subgroupConjugationTraceTerm]
    simp
  change LinearMap.trace BrauerField φ.rep
      (modularGroupAlgebraAction φ
        (subgroupConjugationTrace H z)) = _ at hcentralTrace
  rw [map_smul, LinearMap.trace_one, smul_eq_mul] at hcentralTrace
  exact hcentralTrace.symm.trans hsum

end

end Submission
