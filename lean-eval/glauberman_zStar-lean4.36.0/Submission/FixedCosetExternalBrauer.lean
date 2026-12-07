import Submission.ExternalBrauerHomomorphism
import Submission.ConditionalFactorOrbitRemainderSupportGrowth

namespace Submission

noncomputable section

theorem normalizer_le_normalizer_centralizer
    {G : Type*} [Group G] (K : Subgroup G) :
    Subgroup.normalizer (K : Set G) ≤
      Subgroup.normalizer (Subgroup.centralizer (K : Set G) : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  intro n hn c hc
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro k hk
  have hnInv : n⁻¹ ∈ Subgroup.normalizer (K : Set G) :=
    (Subgroup.normalizer (K : Set G)).inv_mem hn
  have hkConjugate : n⁻¹ * k * n ∈ K := by
    have hiff := Subgroup.mem_normalizer_iff.mp hnInv k
    have := hiff.mp hk
    simpa using this
  have hcomm := hc (n⁻¹ * k * n) hkConjugate
  calc
    k * (n * c * n⁻¹) = n * ((n⁻¹ * k * n) * c) * n⁻¹ := by group
    _ = n * (c * (n⁻¹ * k * n)) * n⁻¹ := by rw [hcomm]
    _ = (n * c * n⁻¹) * k := by group

noncomputable def fixedNormalizerCosetConjugateSubgroup
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) : Subgroup G :=
  Q.map (MulAut.conj
    (fixedNormalizerCosetRepresentative Q q)).toMonoidHom

theorem fixedNormalizerCoset_le_normalizer_conjugateCentralizer
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Q ≤ Subgroup.normalizer
      (Subgroup.centralizer
        (fixedNormalizerCosetConjugateSubgroup Q q : Set G) : Set G) := by
  exact (fixedNormalizerCoset_le_normalizer_traceSupportConjugate Q q).trans
    (normalizer_le_normalizer_centralizer
      (fixedNormalizerCosetConjugateSubgroup Q q))

def fixedNormalizerCosetConjugateCentralizerActionHom
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Q →* MulAut
      (Subgroup.centralizer
        (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) :=
  (Subgroup.centralizer
      (fixedNormalizerCosetConjugateSubgroup Q q : Set G)).normalizerMonoidHom.comp
    (Q.subtype.codRestrict
      (Subgroup.normalizer
        (Subgroup.centralizer
          (fixedNormalizerCosetConjugateSubgroup Q q : Set G) : Set G))
      (fun p ↦
        fixedNormalizerCoset_le_normalizer_conjugateCentralizer Q q p.property))

@[reducible] noncomputable def fixedNormalizerCosetConjugateCentralizerAction
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MulDistribMulAction Q
      (Subgroup.centralizer
        (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) where
  smul p c := fixedNormalizerCosetConjugateCentralizerActionHom Q q p c
  one_smul c := by
    change fixedNormalizerCosetConjugateCentralizerActionHom Q q 1 c = c
    rw [map_one]
    rfl
  mul_smul p r c := by
    change fixedNormalizerCosetConjugateCentralizerActionHom Q q (p * r) c =
      fixedNormalizerCosetConjugateCentralizerActionHom Q q p
        (fixedNormalizerCosetConjugateCentralizerActionHom Q q r c)
    rw [map_mul]
    rfl
  smul_one p := by
    exact (fixedNormalizerCosetConjugateCentralizerActionHom Q q p).map_one
  smul_mul p a b := by
    exact (fixedNormalizerCosetConjugateCentralizerActionHom Q q p).map_mul a b

noncomputable abbrev fixedNormalizerCosetActionFixedSubgroup
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Subgroup
      (Subgroup.centralizer
        (fixedNormalizerCosetConjugateSubgroup Q q : Set G)) :=
  @actionFixedSubgroup Q
    (Subgroup.centralizer
      (fixedNormalizerCosetConjugateSubgroup Q q : Set G))
    inferInstance inferInstance
    (fixedNormalizerCosetConjugateCentralizerAction Q q)

noncomputable def fixedNormalizerCosetActionFixedEquivTraceSupportCentralizer
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    fixedNormalizerCosetActionFixedSubgroup Q q ≃*
      Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G) where
  toFun c := ⟨c.1.1, by
    rw [Subgroup.mem_centralizer_iff]
    intro s hs
    have hle : fixedNormalizerCosetTraceSupportTwoSubgroup Q q ≤
        Subgroup.centralizer ({c.1.1} : Set G) := by
      change Q ⊔ fixedNormalizerCosetConjugateSubgroup Q q ≤
        Subgroup.centralizer ({c.1.1} : Set G)
      rw [sup_le_iff]
      constructor
      · intro a ha
        rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
        have hfixed := c.2 ⟨a, ha⟩
        change fixedNormalizerCosetConjugateCentralizerActionHom Q q
            ⟨a, ha⟩ c.1 = c.1 at hfixed
        have hfixedVal := congrArg Subtype.val hfixed
        change a * c.1.1 * a⁻¹ = c.1.1 at hfixedVal
        exact mul_inv_eq_iff_eq_mul.mp hfixedVal
      · intro a ha
        rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
        exact Subgroup.mem_centralizer_iff.mp c.1.2 a ha
    exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp (hle hs)⟩
  invFun c := ⟨⟨c.1, by
      rw [Subgroup.mem_centralizer_iff]
      intro a ha
      exact Subgroup.mem_centralizer_iff.mp c.2 a
        (show a ∈ fixedNormalizerCosetTraceSupportTwoSubgroup Q q from
          (show fixedNormalizerCosetConjugateSubgroup Q q ≤
              fixedNormalizerCosetTraceSupportTwoSubgroup Q q from
            le_sup_right) ha)⟩, by
    intro p
    change fixedNormalizerCosetConjugateCentralizerActionHom Q q p
        ⟨c.1, by
          rw [Subgroup.mem_centralizer_iff]
          intro a ha
          exact Subgroup.mem_centralizer_iff.mp c.2 a
            ((show fixedNormalizerCosetConjugateSubgroup Q q ≤
                fixedNormalizerCosetTraceSupportTwoSubgroup Q q from
              le_sup_right) ha)⟩ = _
    apply Subtype.ext
    change (p : G) * c.1 * (p : G)⁻¹ = c.1
    have hcomm := Subgroup.mem_centralizer_iff.mp c.2 (p : G)
      ((show Q ≤ fixedNormalizerCosetTraceSupportTwoSubgroup Q q from
        le_sup_left) p.property)
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]⟩
  left_inv c := by ext; rfl
  right_inv c := by ext; rfl
  map_mul' a b := by ext; rfl

noncomputable def fixedNormalizerCosetActionFixedGroupAlgebraEquiv
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField
        (fixedNormalizerCosetActionFixedSubgroup Q q) ≃ₐ[BrauerField]
      MonoidAlgebra BrauerField
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :=
  MonoidAlgebra.domCongr BrauerField BrauerField
    (fixedNormalizerCosetActionFixedEquivTraceSupportCentralizer Q q)

end

end Submission
