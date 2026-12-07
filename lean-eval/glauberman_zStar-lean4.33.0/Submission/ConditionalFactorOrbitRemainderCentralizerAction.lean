import Submission.ConditionalFactorOrbitRemainderCenter

namespace Submission

noncomputable section

noncomputable instance centralizerMulActionFixedNormalizerCosets
    {G : Type} [Group G] (Q : Subgroup G) :
    MulAction (Subgroup.centralizer (Q : Set G))
      (MulAction.fixedPoints Q
        (G ⧸ Subgroup.normalizer (Q : Set G))) where
  smul c q := ⟨(c : G) • q.1, by
    rw [MulAction.mem_fixedPoints]
    intro a
    have haFixed := MulAction.mem_fixedPoints.mp q.2 a
    change (a : G) • q.1 = q.1 at haFixed
    have hac : (a : G) * (c : G) = (c : G) * (a : G) :=
      Subgroup.mem_centralizer_iff.mp c.property a a.property
    change (a : G) • ((c : G) • q.1) = (c : G) • q.1
    calc
      (a : G) • ((c : G) • q.1) =
          ((a : G) * (c : G)) • q.1 := (mul_smul _ _ _).symm
      _ = ((c : G) * (a : G)) • q.1 := by rw [hac]
      _ = (c : G) • ((a : G) • q.1) := mul_smul _ _ _
      _ = (c : G) • q.1 := by rw [haFixed]⟩
  one_smul q := by
    apply Subtype.ext
    exact one_smul G q.1
  mul_smul c d q := by
    apply Subtype.ext
    exact mul_smul (c : G) (d : G) q.1

@[simp]
theorem centralizer_smul_normalizerIdentityFixedCoset
    {G : Type} [Group G] (Q : Subgroup G)
    (c : Subgroup.centralizer (Q : Set G)) :
    c • normalizerIdentityFixedCoset Q = normalizerIdentityFixedCoset Q := by
  apply Subtype.ext
  change (((c : G) * 1 : G) : G ⧸ Subgroup.normalizer (Q : Set G)) =
    ((1 : G) : G ⧸ Subgroup.normalizer (Q : Set G))
  rw [mul_one]
  apply QuotientGroup.eq.mpr
  simpa using (Subgroup.normalizer (Q : Set G)).inv_mem
    (Subgroup.centralizer_le_normalizer (Q : Set G) c.property)

theorem centralizer_smul_mem_nonidentityFixedNormalizerCosets_iff
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (c : Subgroup.centralizer (Q : Set G))
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    c • q ∈ nonidentityFixedNormalizerCosets Q ↔
      q ∈ nonidentityFixedNormalizerCosets Q := by
  rw [mem_nonidentityFixedNormalizerCosets,
    mem_nonidentityFixedNormalizerCosets]
  constructor
  · intro hsmul hq
    apply hsmul
    rw [hq, centralizer_smul_normalizerIdentityFixedCoset]
  · intro hq hsmul
    apply hq
    apply MulAction.injective c
    exact hsmul.trans
      (centralizer_smul_normalizerIdentityFixedCoset Q c).symm

theorem factorOrbitRestrictedTraceTerm_centralizer_smul
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (c : Subgroup.centralizer (Q : Set G))
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    factorOrbitRestrictedTraceTerm Q hQ B x (c • q) =
      groupAlgebraConjugation c
        (factorOrbitRestrictedTraceTerm Q hQ B x q) := by
  ext h
  change
    (subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
      (subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G))
        (factorOrbitNormalizerCenter Q hQ B x) ((c : G) • q.1))).coeff h =
      (groupAlgebraConjugation c
        (factorOrbitRestrictedTraceTerm Q hQ B x q)).coeff h
  rw [subgroupGroupAlgebraRestriction_coeff,
    subgroupConjugationTraceTerm_smul,
    groupAlgebraConjugation_apply,
    MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply,
    MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply]
  simp only [one_mul, mul_one, inv_inv]
  rw [factorOrbitRestrictedTraceTerm,
    subgroupGroupAlgebraRestriction_coeff]
  rfl

end

end Submission
