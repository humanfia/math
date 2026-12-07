import Submission.ConditionalFactorOrbitRemainderSupport

namespace Submission

noncomputable section

def traceSupportCentralizerToCentralizerMonoidHom
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G) →*
      Subgroup.centralizer (Q : Set G) where
  toFun c := ⟨c, by
    rw [Subgroup.mem_centralizer_iff]
    intro a haQ
    apply Subgroup.mem_centralizer_iff.mp c.property a
    change a ∈ Q ⊔ Q.map (MulAut.conj
      (fixedNormalizerCosetRepresentative Q q)).toMonoidHom
    exact (show Q ≤ Q ⊔ Q.map (MulAut.conj
      (fixedNormalizerCosetRepresentative Q q)).toMonoidHom from
        le_sup_left) haQ⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem traceSupportCentralizerToCentralizerMonoidHom_injective
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Function.Injective (traceSupportCentralizerToCentralizerMonoidHom Q q) := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun c : Subgroup.centralizer (Q : Set G) ↦ (c : G)) hab

noncomputable def traceSupportCentralizerToCentralizerGroupAlgebra
    {G : Type} [Group G] (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) →ₐ[BrauerField]
      MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) :=
  MonoidAlgebra.mapDomainAlgHom BrauerField BrauerField
    (traceSupportCentralizerToCentralizerMonoidHom Q q)

noncomputable def factorOrbitLargerCentralizerTraceTerm
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :=
  MonoidAlgebra.comapDomain
    (traceSupportCentralizerToCentralizerMonoidHom Q q)
    (traceSupportCentralizerToCentralizerMonoidHom_injective Q q)
    (factorOrbitRestrictedTraceTerm Q hQ B x q)

theorem traceSupportCentralizerToCentralizerGroupAlgebra_largerTraceTerm
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    traceSupportCentralizerToCentralizerGroupAlgebra Q q
        (factorOrbitLargerCentralizerTraceTerm Q hQ B x q) =
      factorOrbitRestrictedTraceTerm Q hQ B x q := by
  change MonoidAlgebra.mapDomain
      (traceSupportCentralizerToCentralizerMonoidHom Q q)
      (MonoidAlgebra.comapDomain
        (traceSupportCentralizerToCentralizerMonoidHom Q q)
        (traceSupportCentralizerToCentralizerMonoidHom_injective Q q)
        (factorOrbitRestrictedTraceTerm Q hQ B x q)) =
    factorOrbitRestrictedTraceTerm Q hQ B x q
  apply MonoidAlgebra.mapDomain_comapDomain
  intro c hc
  have hcCentral :=
    factorOrbitRestrictedTraceTerm_support_le_largerCentralizer
      Q hQ B x q c hc
  refine ⟨⟨c, hcCentral⟩, ?_⟩
  rfl

end

end Submission
