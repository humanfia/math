import Submission.InvolutionSectionProjectedTrace

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance involutionDadeKernelDecidableProp
    (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 2000000 in
theorem ordinarySection_offFilter_character_sum_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (v : Subgroup.centralizer (Subgroup.zpowers t : Set G))
    (hv : Odd (orderOf v)) :
    ∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep
        (Subgroup.centralizer (Subgroup.zpowers t : Set G)) ↦
      ψ ∉ localOrdinaryIrrepsInBrauerFilter
        (Subgroup.zpowers t) hQ
        (Quotient.mk' (Sum.inl χ : BlockVertex G)),
      ordinarySectionInnerCoefficient χ t ψ * ψ.character v = 0 := by
  let e := MulEquiv.subgroupCongr
    (centralizer_zpowers_eq_centralizer_singleton t)
  let g := e v
  have hg : Odd (orderOf g) := by
    simpa only [g, MulEquiv.orderOf_eq] using hv
  have htrace :=
    ordinaryCentralizerComplex_offFilter_projected_trace_sum_eq_zero
      χ t ht2 hQ g hg
  calc
    ∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep
        (Subgroup.centralizer (Subgroup.zpowers t : Set G)) ↦
      ψ ∉ localOrdinaryIrrepsInBrauerFilter
        (Subgroup.zpowers t) hQ
        (Quotient.mk' (Sum.inl χ : BlockVertex G)),
      ordinarySectionInnerCoefficient χ t ψ * ψ.character v =
    ∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep
        (Subgroup.centralizer (Subgroup.zpowers t : Set G)) ↦
      ψ ∉ localOrdinaryIrrepsInBrauerFilter
        (Subgroup.zpowers t) hQ
        (Quotient.mk' (Sum.inl χ : BlockVertex G)),
      LinearMap.trace ℂ χ.rep
        ((FDRep.ρ χ.rep)
            ((ordinaryInvolutionCentralizerElement t * g :
              Subgroup.centralizer ({t} : Set G)) : G) *
          representationGroupAlgebraActionOf
            ((FDRep.ρ χ.rep).comp
              (Subgroup.centralizer ({t} : Set G)).subtype)
            (transportedOrdinaryPrimitiveIdempotentComplex t ψ)) := by
      apply Finset.sum_congr rfl
      intro ψ _
      simpa only [g, e] using
        (ordinaryCentralizerComplex_projected_trace_eq_sectionCoefficient
          χ t ψ v).symm
    _ = 0 := htrace

theorem dadeOrdinarySectionKernelSupport_of_involution
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    DadeOrdinarySectionKernelSupport χ t hQ := by
  rw [DadeOrdinarySectionKernelSupport]
  apply Subtype.ext
  funext v
  have hscalar := ordinarySection_offFilter_character_sum_eq_zero
    χ t ht2 hQ v v.property
  simpa [ordinaryTwoRegularClassFunction, Finset.sum_apply, smul_eq_mul]
    using hscalar

theorem dadeOrdinarySectionFilteredExpansion_of_involution
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    DadeOrdinarySectionFilteredExpansion χ t hQ :=
  dadeOrdinarySectionFilteredExpansion_of_kernelSupport χ t hQ
    (dadeOrdinarySectionKernelSupport_of_involution χ t ht2 hQ)

theorem dadeSectionFilteredExpansion_of_involution
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    DadeSectionFilteredExpansion χ t hQ :=
  dadeSectionFilteredExpansion_of_ordinarySectionFilter χ t hQ
    (dadeOrdinarySectionFilteredExpansion_of_involution χ t ht2 hQ)

end

end Submission
