import Submission.SubgroupConjugationTrace

namespace Submission

open scoped BigOperators

noncomputable section

local instance twoSubgroupConjugationTraceDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

local instance twoSubgroupConjugationTraceDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

local instance twoSubgroupConjugationTraceQuotientFintype
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Fintype (G ⧸ H) := by
  letI : Fintype G := Fintype.ofFinite G
  exact QuotientGroup.fintype H

noncomputable def subgroupGroupAlgebraRestriction
    {G : Type*} [Group G] (H : Subgroup G) :
    MonoidAlgebra BrauerField G →ₗ[BrauerField]
      MonoidAlgebra BrauerField H where
  toFun x := MonoidAlgebra.comapDomain H.subtype H.subtype_injective x
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

@[simp]
theorem subgroupGroupAlgebraRestriction_coeff
    {G : Type*} [Group G] (H : Subgroup G)
    (x : MonoidAlgebra BrauerField G) (h : H) :
    (subgroupGroupAlgebraRestriction H x).coeff h = x.coeff (h : G) := by
  simp [subgroupGroupAlgebraRestriction]

theorem centralizerRestriction_subgroupConjugationTraceTerm_smul
    {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.normalizer (Q : Set G))))
    (q : Q) (x : G ⧸ Subgroup.normalizer (Q : Set G)) :
    subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
        (subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G)) z
          ((q : G) • x)) =
      subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
        (subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G)) z x) := by
  ext c
  simp only [subgroupGroupAlgebraRestriction_coeff]
  rw [subgroupConjugationTraceTerm_smul]
  rw [MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply]
  simp only [one_mul, mul_one, inv_inv]
  congr 1
  have hc : (c : G) * (q : G) = (q : G) * (c : G) :=
    (Subgroup.mem_centralizer_iff.mp c.property q q.property).symm
  calc
    (q : G)⁻¹ * ((c : G) * (q : G)) =
        (q : G)⁻¹ * ((q : G) * (c : G)) := by rw [hc]
    _ = (c : G) := by group

theorem centralizerRestriction_subgroupConjugationTrace_eq_fixed_sum
    {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.normalizer (Q : Set G)))) :
    subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
        (subgroupConjugationTrace (Subgroup.normalizer (Q : Set G)) z) =
      ∑ x : MulAction.fixedPoints Q
          (G ⧸ Subgroup.normalizer (Q : Set G)),
        subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
          (subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G)) z
            x.1) := by
  rw [subgroupConjugationTrace, map_sum]
  have horbit := sum_eq_sum_fixedPoints_of_isPGroup_two hQ
    (fun x : G ⧸ Subgroup.normalizer (Q : Set G) ↦
      subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
        (subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G)) z x))
    (fun q x ↦
      centralizerRestriction_subgroupConjugationTraceTerm_smul Q z q x)
  convert horbit using 1
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_univ]
  · intro x _
    rfl

end

end Submission
