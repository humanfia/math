import Submission.ConditionalFactorOrbitRemainderFixedPoints
import Submission.TwoSubgroupFixedCosetGrowth

namespace Submission

noncomputable section

noncomputable def fixedNormalizerCosetRepresentative
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) : G :=
  Quotient.out q.1

theorem fixedNormalizerCosetRepresentative_mk
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    ((fixedNormalizerCosetRepresentative Q q : G) :
        G ⧸ Subgroup.normalizer (Q : Set G)) = q.1 := by
  exact Quotient.out_eq q.1

theorem subgroupConjugationTraceTerm_fixedNormalizerCosetRepresentative
    {G : Type} [Group G]
    (Q : Subgroup G)
    (z : ModularGroupAlgebraCenter (Subgroup.normalizer (Q : Set G)))
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G)) z q.1 =
      MonoidAlgebra.single (fixedNormalizerCosetRepresentative Q q) 1 *
        subgroupGroupAlgebraEmbedding (Subgroup.normalizer (Q : Set G)) z.1 *
        MonoidAlgebra.single (fixedNormalizerCosetRepresentative Q q)⁻¹ 1 := by
  rw [← fixedNormalizerCosetRepresentative_mk Q q]
  exact subgroupConjugationTraceTerm_mk
    (Subgroup.normalizer (Q : Set G))
    (fixedNormalizerCosetRepresentative Q q) z

noncomputable def fixedNormalizerCosetGeneratedTwoSubgroup
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) : Subgroup G :=
  Q ⊔ Q.map
    (MulAut.conj (fixedNormalizerCosetRepresentative Q q)⁻¹).toMonoidHom

theorem nonidentityFixedNormalizerCoset_strict_generatedTwoSubgroup
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hq : q ∈ nonidentityFixedNormalizerCosets Q) :
    Q < fixedNormalizerCosetGeneratedTwoSubgroup Q q ∧
      IsPGroup 2 (fixedNormalizerCosetGeneratedTwoSubgroup Q q) := by
  let g := fixedNormalizerCosetRepresentative Q q
  have hfixed :
      (g : G ⧸ Subgroup.normalizer (Q : Set G)) ∈
        MulAction.fixedPoints Q
          (G ⧸ Subgroup.normalizer (Q : Set G)) := by
    rw [fixedNormalizerCosetRepresentative_mk Q q]
    exact q.2
  have hnonidentity :
      (g : G ⧸ Subgroup.normalizer (Q : Set G)) ≠
        ((1 : G) : G ⧸ Subgroup.normalizer (Q : Set G)) := by
    intro hg
    have hqNonidentity :=
      (mem_nonidentityFixedNormalizerCosets Q q).mp hq
    apply hqNonidentity
    apply Subtype.ext
    exact (fixedNormalizerCosetRepresentative_mk Q q).symm.trans hg
  change Q < Q ⊔ Q.map (MulAut.conj g⁻¹).toMonoidHom ∧
    IsPGroup 2 ((Q ⊔ Q.map (MulAut.conj g⁻¹).toMonoidHom) : Subgroup G)
  exact nonidentity_fixed_normalizerCoset_strict_twoSubgroup
    Q hQ g hfixed hnonidentity

end

end Submission
