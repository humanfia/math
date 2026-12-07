import Submission.ConditionalFactorOrbitRemainderSupportGrowth

namespace Submission

noncomputable section

local instance conditionalFactorOrbitRemainderSupportDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

@[simp]
theorem subgroupGroupAlgebraEmbedding_coeff_subtype
    {G : Type*} [Group G] (H : Subgroup G)
    (x : MonoidAlgebra BrauerField H) (h : H) :
    (subgroupGroupAlgebraEmbedding H x).coeff (h : G) = x.coeff h := by
  change (Finsupp.mapDomain H.subtype x.coeff) (H.subtype h) = x.coeff h
  exact Finsupp.mapDomain_apply_of_injective H.subtype_injective x.coeff h

theorem subgroupGroupAlgebraEmbedding_coeff_ne_zero_mem
    {G : Type*} [Group G] (H : Subgroup G)
    (x : MonoidAlgebra BrauerField H) (g : G)
    (hg : (subgroupGroupAlgebraEmbedding H x).coeff g ≠ 0) :
    g ∈ H := by
  change (Finsupp.mapDomain H.subtype x.coeff) g ≠ 0 at hg
  obtain ⟨h, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hg
  exact h.property

theorem factorOrbitNormalizerCenter_coeff_ne_zero_mem_centralizer
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (n : Subgroup.normalizer (Q : Set G))
    (hn : (factorOrbitNormalizerCenter Q hQ B x).1.coeff n ≠ 0) :
    (n : G) ∈ Subgroup.centralizer (Q : Set G) := by
  change (Finsupp.mapDomain (centralizerToNormalizerMonoidHom Q)
    (brauerImageFactorOrbitSumCenter Q hQ B x).1.coeff) n ≠ 0 at hn
  obtain ⟨c, hc⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hn
  have hcVal : (c : G) = (n : G) :=
    congrArg (fun y : Subgroup.normalizer (Q : Set G) ↦ (y : G)) hc
  rw [← hcVal]
  exact c.property

noncomputable def factorOrbitRestrictedTraceTerm
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) :=
  subgroupGroupAlgebraRestriction (Subgroup.centralizer (Q : Set G))
    (subgroupConjugationTraceTerm (Subgroup.normalizer (Q : Set G))
      (factorOrbitNormalizerCenter Q hQ B x) q.1)

theorem factorOrbitRestrictedTraceTerm_support_le_largerCentralizer
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (c : Subgroup.centralizer (Q : Set G))
    (hc : c ∈ (factorOrbitRestrictedTraceTerm Q hQ B x q).coeff.support) :
    (c : G) ∈ Subgroup.centralizer
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G) := by
  let g := fixedNormalizerCosetRepresentative Q q
  have hcCoeff :
      (factorOrbitRestrictedTraceTerm Q hQ B x q).coeff c ≠ 0 :=
    Finsupp.mem_support_iff.mp hc
  rw [factorOrbitRestrictedTraceTerm,
    subgroupGroupAlgebraRestriction_coeff,
    subgroupConjugationTraceTerm_fixedNormalizerCosetRepresentative,
    MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply] at hcCoeff
  simp only [one_mul, mul_one, inv_inv] at hcCoeff
  have hcCoeff' :
      (subgroupGroupAlgebraEmbedding (Subgroup.normalizer (Q : Set G))
        (factorOrbitNormalizerCenter Q hQ B x).1).coeff
          (g⁻¹ * (c : G) * g) ≠ 0 := by
    simpa [g, mul_assoc] using hcCoeff
  have hnMem : g⁻¹ * (c : G) * g ∈
      Subgroup.normalizer (Q : Set G) := by
    exact subgroupGroupAlgebraEmbedding_coeff_ne_zero_mem
      (Subgroup.normalizer (Q : Set G))
      (factorOrbitNormalizerCenter Q hQ B x).1
      (g⁻¹ * (c : G) * g) hcCoeff'
  let n : Subgroup.normalizer (Q : Set G) :=
    ⟨g⁻¹ * (c : G) * g, hnMem⟩
  have hnCoeff :
      (factorOrbitNormalizerCenter Q hQ B x).1.coeff n ≠ 0 := by
    rw [← subgroupGroupAlgebraEmbedding_coeff_subtype
      (Subgroup.normalizer (Q : Set G))
      (factorOrbitNormalizerCenter Q hQ B x).1 n]
    exact hcCoeff'
  have hnCentral :=
    factorOrbitNormalizerCenter_coeff_ne_zero_mem_centralizer
      Q hQ B x n hnCoeff
  have hconjugateCentral :
      g⁻¹ * (c : G) * g ∈ Subgroup.centralizer (Q : Set G) := by
    exact hnCentral
  have hQLe : Q ≤ Subgroup.centralizer ({(c : G)} : Set G) := by
    intro a ha
    rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
    exact Subgroup.mem_centralizer_iff.mp c.property a ha
  have hQgLe : Q.map (MulAut.conj g).toMonoidHom ≤
      Subgroup.centralizer ({(c : G)} : Set G) := by
    intro y hy
    obtain ⟨a, haQ, rfl⟩ := hy
    rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
    have hcomm := Subgroup.mem_centralizer_iff.mp
      hconjugateCentral a haQ
    change (g * a * g⁻¹) * (c : G) =
      (c : G) * (g * a * g⁻¹)
    calc
      (g * a * g⁻¹) * (c : G) =
          g * (a * (g⁻¹ * (c : G) * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * (c : G) * g) * a) * g⁻¹ := by rw [hcomm]
      _ = (c : G) * (g * a * g⁻¹) := by group
  have hsupLe :
      Q ⊔ Q.map (MulAut.conj g).toMonoidHom ≤
        Subgroup.centralizer ({(c : G)} : Set G) :=
    sup_le hQLe hQgLe
  change (c : G) ∈ Subgroup.centralizer
    ((Q ⊔ Q.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)
  rw [Subgroup.mem_centralizer_iff]
  intro r hr
  exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp (hsupLe hr)

end

end Submission
