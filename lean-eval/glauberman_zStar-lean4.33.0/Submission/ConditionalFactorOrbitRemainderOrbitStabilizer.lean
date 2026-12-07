import Submission.ConditionalFactorOrbitRemainderOrbitPartition

namespace Submission

noncomputable section

theorem traceSupportCentralizerToCentralizer_mem_fixedCosetStabilizer
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (h : Subgroup.centralizer
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) :
    traceSupportCentralizerToCentralizerMonoidHom Q q h ∈
      MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q := by
  rw [MulAction.mem_stabilizer_iff]
  apply Subtype.ext
  change (h : G) • q.1 = q.1
  rw [← fixedNormalizerCosetRepresentative_mk Q q]
  change (((h : G) * fixedNormalizerCosetRepresentative Q q : G) :
      G ⧸ Subgroup.normalizer (Q : Set G)) =
    ((fixedNormalizerCosetRepresentative Q q : G) :
      G ⧸ Subgroup.normalizer (Q : Set G))
  apply QuotientGroup.eq.mpr
  let g := fixedNormalizerCosetRepresentative Q q
  have hconjugate : g⁻¹ * (h : G)⁻¹ * g ∈
      Subgroup.centralizer (Q : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    have hga : g * a * g⁻¹ ∈
        fixedNormalizerCosetTraceSupportTwoSubgroup Q q := by
      change g * a * g⁻¹ ∈ Q ⊔
        Q.map (MulAut.conj g).toMonoidHom
      exact (le_sup_right :
        Q.map (MulAut.conj g).toMonoidHom ≤
          Q ⊔ Q.map (MulAut.conj g).toMonoidHom)
        ⟨a, ha, by simp [MulAut.conj_apply]⟩
    have hcomm : Commute (g * a * g⁻¹) (h : G) :=
      Subgroup.mem_centralizer_iff.mp h.property _ hga
    have hinvComm := hcomm.inv_right.eq
    calc
      a * (g⁻¹ * (h : G)⁻¹ * g) =
          g⁻¹ * ((g * a * g⁻¹) * (h : G)⁻¹) * g := by group
      _ = g⁻¹ * ((h : G)⁻¹ * (g * a * g⁻¹)) * g := by rw [hinvComm]
      _ = (g⁻¹ * (h : G)⁻¹ * g) * a := by group
  simpa [g, mul_inv_rev] using
    Subgroup.centralizer_le_normalizer (Q : Set G) hconjugate

def traceSupportCentralizerToFixedCosetStabilizerMonoidHom
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G) →*
      MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q :=
  (traceSupportCentralizerToCentralizerMonoidHom Q q).codRestrict
    (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
    (traceSupportCentralizerToCentralizer_mem_fixedCosetStabilizer Q q)

noncomputable def traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField
        (Subgroup.centralizer
          (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)) →ₐ[BrauerField]
      MonoidAlgebra BrauerField
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :=
  MonoidAlgebra.mapDomainAlgHom BrauerField BrauerField
    (traceSupportCentralizerToFixedCosetStabilizerMonoidHom Q q)

noncomputable def factorOrbitStabilizerTraceTerm
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :=
  MonoidAlgebra.comapDomain
    (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q).subtype
    (MulAction.stabilizer
      (Subgroup.centralizer (Q : Set G)) q).subtype_injective
    (factorOrbitRestrictedTraceTerm Q hQ B x q)

theorem subgroupGroupAlgebraEmbedding_factorOrbitStabilizerTraceTerm
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    subgroupGroupAlgebraEmbedding
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
        (factorOrbitStabilizerTraceTerm Q hQ B x q) =
      factorOrbitRestrictedTraceTerm Q hQ B x q := by
  change MonoidAlgebra.mapDomain
      (MulAction.stabilizer
        (Subgroup.centralizer (Q : Set G)) q).subtype
      (MonoidAlgebra.comapDomain
        (MulAction.stabilizer
          (Subgroup.centralizer (Q : Set G)) q).subtype
        (MulAction.stabilizer
          (Subgroup.centralizer (Q : Set G)) q).subtype_injective
        (factorOrbitRestrictedTraceTerm Q hQ B x q)) =
    factorOrbitRestrictedTraceTerm Q hQ B x q
  apply MonoidAlgebra.mapDomain_comapDomain
  intro c hc
  have hcCentral :=
    factorOrbitRestrictedTraceTerm_support_le_largerCentralizer
      Q hQ B x q c hc
  let h : Subgroup.centralizer
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G) :=
    ⟨c, hcCentral⟩
  let s : MulAction.stabilizer
      (Subgroup.centralizer (Q : Set G)) q :=
    traceSupportCentralizerToFixedCosetStabilizerMonoidHom Q q h
  exact ⟨s, rfl⟩

theorem traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra_largerTraceTerm
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q
        (factorOrbitLargerCentralizerTraceTerm Q hQ B x q) =
      factorOrbitStabilizerTraceTerm Q hQ B x q := by
  apply (MonoidAlgebra.mapDomain_injective
    (MulAction.stabilizer
      (Subgroup.centralizer (Q : Set G)) q).subtype_injective)
  change (MonoidAlgebra.mapDomainAlgHom BrauerField BrauerField
      (MulAction.stabilizer
        (Subgroup.centralizer (Q : Set G)) q).subtype)
      ((traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra Q q)
        (factorOrbitLargerCentralizerTraceTerm Q hQ B x q)) =
    subgroupGroupAlgebraEmbedding
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
      (factorOrbitStabilizerTraceTerm Q hQ B x q)
  rw [traceSupportCentralizerToFixedCosetStabilizerGroupAlgebra,
    ← AlgHom.comp_apply,
    ← MonoidAlgebra.mapDomainAlgHom_comp]
  change traceSupportCentralizerToCentralizerGroupAlgebra Q q
        (factorOrbitLargerCentralizerTraceTerm Q hQ B x q) =
      subgroupGroupAlgebraEmbedding
        (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
        (factorOrbitStabilizerTraceTerm Q hQ B x q)
  rw [traceSupportCentralizerToCentralizerGroupAlgebra_largerTraceTerm,
    subgroupGroupAlgebraEmbedding_factorOrbitStabilizerTraceTerm]

theorem factorOrbitStabilizerTraceTerm_mem_center
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    factorOrbitStabilizerTraceTerm Q hQ B x q ∈
      Subalgebra.center BrauerField
        (MonoidAlgebra BrauerField
          (MulAction.stabilizer
            (Subgroup.centralizer (Q : Set G)) q)) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of s =>
      apply (MonoidAlgebra.mapDomain_injective
        (MulAction.stabilizer
          (Subgroup.centralizer (Q : Set G)) q).subtype_injective)
      change subgroupGroupAlgebraEmbedding
          (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
            (MonoidAlgebra.single s 1 *
              factorOrbitStabilizerTraceTerm Q hQ B x q) =
        subgroupGroupAlgebraEmbedding
          (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q)
            (factorOrbitStabilizerTraceTerm Q hQ B x q *
              MonoidAlgebra.single s 1)
      rw [map_mul, map_mul,
        subgroupGroupAlgebraEmbedding_single,
        subgroupGroupAlgebraEmbedding_factorOrbitStabilizerTraceTerm]
      have hfixed : s.1 • q = q := MulAction.mem_stabilizer_iff.mp s.2
      have hequivariant :=
        factorOrbitRestrictedTraceTerm_centralizer_smul
          Q hQ B x s.1 q
      rw [hfixed] at hequivariant
      have hmapped := congrArg
        (fun z : MonoidAlgebra BrauerField
            (Subgroup.centralizer (Q : Set G)) ↦
          z * MonoidAlgebra.single s.1 1) hequivariant
      simpa only [groupAlgebraConjugation_apply, mul_assoc,
        MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel,
        ← MonoidAlgebra.one_def, mul_one] using hmapped.symm
  | add a b ha hb =>
      simpa [add_mul, mul_add] using congrArg₂ (· + ·) ha hb
  | smul r a ha =>
      simpa [Algebra.smul_mul_assoc, Algebra.mul_smul_comm] using
        congrArg (r • ·) ha

noncomputable def factorOrbitStabilizerTraceCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    ModularGroupAlgebraCenter
      (MulAction.stabilizer (Subgroup.centralizer (Q : Set G)) q) :=
  ⟨factorOrbitStabilizerTraceTerm Q hQ B x q,
    factorOrbitStabilizerTraceTerm_mem_center Q hQ B x q⟩

end

end Submission
