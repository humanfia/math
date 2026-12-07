import Submission.ConditionalFactorOrbitRemainderFactorization

namespace Submission

noncomputable section

def traceSupportCentralizerConjugateToNormalizerMonoidHom
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G) →*
      Subgroup.normalizer (Q : Set G) where
  toFun c := ⟨(fixedNormalizerCosetRepresentative Q q)⁻¹ * (c : G) *
      fixedNormalizerCosetRepresentative Q q, by
    apply Subgroup.centralizer_le_normalizer (Q : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro a haQ
    have hconjugateMem :
        fixedNormalizerCosetRepresentative Q q * a *
            (fixedNormalizerCosetRepresentative Q q)⁻¹ ∈
          fixedNormalizerCosetTraceSupportTwoSubgroup Q q := by
      change fixedNormalizerCosetRepresentative Q q * a *
          (fixedNormalizerCosetRepresentative Q q)⁻¹ ∈
        Q ⊔ Q.map (MulAut.conj
          (fixedNormalizerCosetRepresentative Q q)).toMonoidHom
      exact (show Q.map (MulAut.conj
          (fixedNormalizerCosetRepresentative Q q)).toMonoidHom ≤
          Q ⊔ Q.map (MulAut.conj
            (fixedNormalizerCosetRepresentative Q q)).toMonoidHom from
        le_sup_right) ⟨a, haQ, rfl⟩
    have hcomm := Subgroup.mem_centralizer_iff.mp c.property
      (fixedNormalizerCosetRepresentative Q q * a *
        (fixedNormalizerCosetRepresentative Q q)⁻¹) hconjugateMem
    calc
      a * ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (c : G) *
          fixedNormalizerCosetRepresentative Q q) =
        (fixedNormalizerCosetRepresentative Q q)⁻¹ *
          ((fixedNormalizerCosetRepresentative Q q * a *
            (fixedNormalizerCosetRepresentative Q q)⁻¹) * (c : G)) *
          fixedNormalizerCosetRepresentative Q q := by group
      _ = (fixedNormalizerCosetRepresentative Q q)⁻¹ *
          ((c : G) * (fixedNormalizerCosetRepresentative Q q * a *
            (fixedNormalizerCosetRepresentative Q q)⁻¹)) *
          fixedNormalizerCosetRepresentative Q q := by rw [hcomm]
      _ = ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (c : G) *
          fixedNormalizerCosetRepresentative Q q) * a := by group⟩
  map_one' := by ext; simp
  map_mul' a b := by
    apply Subtype.ext
    change (fixedNormalizerCosetRepresentative Q q)⁻¹ *
        ((a : G) * (b : G)) * fixedNormalizerCosetRepresentative Q q =
      ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (a : G) *
          fixedNormalizerCosetRepresentative Q q) *
        ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (b : G) *
          fixedNormalizerCosetRepresentative Q q)
    group

@[simp]
theorem factorOrbitLargerCentralizerTraceTerm_coeff
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (c : Subgroup.centralizer
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :
    (factorOrbitLargerCentralizerTraceTerm Q hQ B x q).coeff c =
      (factorOrbitNormalizerCenter Q hQ B x).1.coeff
        (traceSupportCentralizerConjugateToNormalizerMonoidHom Q q c) := by
  rw [factorOrbitLargerCentralizerTraceTerm,
    MonoidAlgebra.coeff_comapDomain, Finsupp.comapDomain_apply,
    factorOrbitRestrictedTraceTerm,
    subgroupGroupAlgebraRestriction_coeff,
    subgroupConjugationTraceTerm_fixedNormalizerCosetRepresentative,
    MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply]
  simp only [one_mul, mul_one, inv_inv]
  rw [← subgroupGroupAlgebraEmbedding_coeff_subtype
    (Subgroup.normalizer (Q : Set G))
    (factorOrbitNormalizerCenter Q hQ B x).1
    (traceSupportCentralizerConjugateToNormalizerMonoidHom Q q c)]
  congr 1
  change (fixedNormalizerCosetRepresentative Q q)⁻¹ *
      ((c : G) * fixedNormalizerCosetRepresentative Q q) =
    ((fixedNormalizerCosetRepresentative Q q)⁻¹ * (c : G)) *
      fixedNormalizerCosetRepresentative Q q
  exact (mul_assoc _ _ _).symm

theorem factorOrbitLargerCentralizerTraceTerm_mem_center
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    factorOrbitLargerCentralizerTraceTerm Q hQ B x q ∈
      Subalgebra.center BrauerField
        (MonoidAlgebra BrauerField
          (Subgroup.centralizer
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G))) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of h =>
      ext c
      change (MonoidAlgebra.single h 1 *
          factorOrbitLargerCentralizerTraceTerm Q hQ B x q).coeff c =
        (factorOrbitLargerCentralizerTraceTerm Q hQ B x q *
          MonoidAlgebra.single h 1).coeff c
      rw [MonoidAlgebra.coeff_single_mul_apply,
        MonoidAlgebra.coeff_mul_single_apply]
      simp only [one_mul, mul_one,
        factorOrbitLargerCentralizerTraceTerm_coeff]
      let k := traceSupportCentralizerConjugateToNormalizerMonoidHom Q q
      have hcomm := Subalgebra.mem_center_iff.mp
        (factorOrbitNormalizerCenter Q hQ B x).2
        (MonoidAlgebra.single (k h) 1)
      have hcoeff := congrArg
        (fun z : MonoidAlgebra BrauerField
            (Subgroup.normalizer (Q : Set G)) ↦ z.coeff (k c)) hcomm
      rw [MonoidAlgebra.coeff_single_mul_apply,
        MonoidAlgebra.coeff_mul_single_apply] at hcoeff
      simp only [one_mul, mul_one] at hcoeff
      simpa only [map_mul, map_inv] using hcoeff
  | add a b ha hb =>
      simpa [add_mul, mul_add] using congrArg₂ (· + ·) ha hb
  | smul r a ha =>
      simpa [Algebra.smul_mul_assoc, Algebra.mul_smul_comm] using
        congrArg (r • ·) ha

noncomputable def factorOrbitLargerCentralizerTraceCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    ModularGroupAlgebraCenter
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :=
  ⟨factorOrbitLargerCentralizerTraceTerm Q hQ B x q,
    factorOrbitLargerCentralizerTraceTerm_mem_center Q hQ B x q⟩

end

end Submission
