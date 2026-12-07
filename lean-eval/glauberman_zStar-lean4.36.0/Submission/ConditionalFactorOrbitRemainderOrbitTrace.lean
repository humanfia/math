import Submission.ConditionalFactorOrbitRemainderOrbitStabilizer

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem subgroupConjugationTraceTerm_factorOrbitStabilizerTraceCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (u : Subgroup.centralizer (Q : Set G) ⧸
      MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :
    subgroupConjugationTraceTerm
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
        (factorOrbitStabilizerTraceCenter Q hQ B x q) u =
      factorOrbitRestrictedTraceTerm Q hQ B x
        ((MulAction.orbitEquivQuotientStabilizer
          (Subgroup.centralizer (Q : Set G)) q).symm u).1 := by
  refine QuotientGroup.induction_on u ?_
  intro c
  rw [subgroupConjugationTraceTerm_mk]
  change MonoidAlgebra.single c 1 *
        subgroupGroupAlgebraEmbedding
          (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
          (factorOrbitStabilizerTraceTerm Q hQ B x q) *
        MonoidAlgebra.single c⁻¹ 1 = _
  rw [subgroupGroupAlgebraEmbedding_factorOrbitStabilizerTraceTerm,
    MulAction.orbitEquivQuotientStabilizer_symm_apply]
  simpa only [groupAlgebraConjugation_apply] using
    (factorOrbitRestrictedTraceTerm_centralizer_smul
      Q hQ B x c q).symm

theorem subgroupConjugationTrace_factorOrbitStabilizerTraceCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    subgroupConjugationTrace
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
        (factorOrbitStabilizerTraceCenter Q hQ B x q) =
      factorOrbitCentralizerOrbitTrace Q hQ B x q := by
  let e := MulAction.orbitEquivQuotientStabilizer
    (Subgroup.centralizer (Q : Set G)) q
  let quotientTerm := fun u : Subgroup.centralizer (Q : Set G) ⧸
      MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q ↦
    subgroupConjugationTraceTerm
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
      (factorOrbitStabilizerTraceCenter Q hQ B x q) u
  let orbitTerm := fun r : MulAction.orbit
      (Subgroup.centralizer (Q : Set G)) q ↦
    factorOrbitRestrictedTraceTerm Q hQ B x r.1
  change (∑ u, quotientTerm u) = ∑ r, orbitTerm r
  have hterms : (∑ u, quotientTerm u) =
      ∑ u, orbitTerm (e.symm u) := by
    apply Fintype.sum_congr
    intro u
    exact subgroupConjugationTraceTerm_factorOrbitStabilizerTraceCenter
      Q hQ B x q u
  have hreindex : (∑ u, orbitTerm (e.symm u)) = ∑ r, orbitTerm r := by
    symm
    simpa only [Equiv.symm_apply_apply] using
      Equiv.sum_comp e (fun u ↦ orbitTerm (e.symm u))
  exact hterms.trans hreindex

theorem subgroupConjugationTraceCenter_factorOrbitStabilizerTraceCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    subgroupConjugationTraceCenter
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
        (factorOrbitStabilizerTraceCenter Q hQ B x q) =
      factorOrbitCentralizerOrbitTraceCenter Q hQ B x q := by
  apply Subtype.ext
  exact subgroupConjugationTrace_factorOrbitStabilizerTraceCenter
    Q hQ B x q

end

end Submission
