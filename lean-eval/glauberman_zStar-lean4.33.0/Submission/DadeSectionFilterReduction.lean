import Submission.LocalBrauerProjectiveSupport

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite
local instance dadeSectionFilterReductionDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

def DadeSectionFilteredExpansion
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (hu : IsPGroup 2 (Subgroup.zpowers u)) : Prop :=
  ordinarySectionClassFunction χ u =
    ∑ φ : BrauerIrrep
        (Subgroup.centralizer (Subgroup.zpowers u : Set G)),
      (if modularGroupAlgebraAction φ
          (brauerHomomorphism (Subgroup.zpowers u) hu
            (blockIdempotentFixed (Subgroup.zpowers u)
              (Quotient.mk' (Sum.inl χ : BlockVertex G)))) = 0
        then 0 else generalizedDecompositionNumber χ u φ) •
      (⟨φ.character, brauerCharacter_conj φ.rep⟩ :
        BrauerClassFunctions
          (Subgroup.centralizer (Subgroup.zpowers u : Set G)))

def DadeOrdinarySectionFilteredExpansion
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (hu : IsPGroup 2 (Subgroup.zpowers u)) : Prop :=
  ∃ c : OrdinaryIrrep
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)) → ℂ,
    ordinarySectionClassFunction χ u =
      ∑ ψ ∈ localOrdinaryIrrepsInBrauerFilter
          (Subgroup.zpowers u) hu
          (Quotient.mk' (Sum.inl χ : BlockVertex G)),
        c ψ • ordinaryTwoRegularClassFunction ψ

noncomputable def ordinarySectionFullClassFunction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G) :
    Representation.ClassFunction
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)) :=
  Representation.classFunctionOfInvariant
    (fun v : Subgroup.centralizer (Subgroup.zpowers u : Set G) ↦
      χ.character (u * (v : G))) (by
        intro v a
        have hau : (a : G) * u = u * a :=
          ((Subgroup.mem_centralizer_iff.mp a.property) u
            (Subgroup.mem_zpowers u)).symm
        change χ.rep.character
            (u * ((a : G) * (v : G) * (a : G)⁻¹)) =
          χ.rep.character (u * (v : G))
        rw [show u * ((a : G) * (v : G) * (a : G)⁻¹) =
            (a : G) * (u * (v : G)) * (a : G)⁻¹ by
          calc
            u * ((a : G) * (v : G) * (a : G)⁻¹) =
                (u * (a : G)) * (v : G) * (a : G)⁻¹ := by group
            _ = ((a : G) * u) * (v : G) * (a : G)⁻¹ := by rw [← hau]
            _ = (a : G) * (u * (v : G)) * (a : G)⁻¹ := by group]
        exact FDRep.char_conj χ.rep (u * (v : G)) (a : G))

@[simp]
theorem ordinarySectionFullClassFunction_mk
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (v : Subgroup.centralizer (Subgroup.zpowers u : Set G)) :
    ordinarySectionFullClassFunction χ u (ConjClasses.mk v) =
      χ.character (u * (v : G)) :=
  rfl

noncomputable def ordinarySectionInnerCoefficient
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (ψ : OrdinaryIrrep
      (Subgroup.centralizer (Subgroup.zpowers u : Set G))) : ℂ :=
  Representation.classFunctionInner
    (ordinarySectionFullClassFunction χ u)
    (ordinaryIrrepFamily
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)) ψ)

def DadeOrdinarySectionKernelSupport
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (hu : IsPGroup 2 (Subgroup.zpowers u)) : Prop :=
  ∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)) ↦
        ψ ∉ localOrdinaryIrrepsInBrauerFilter
          (Subgroup.zpowers u) hu
          (Quotient.mk' (Sum.inl χ : BlockVertex G)),
      ordinarySectionInnerCoefficient χ u ψ •
        ordinaryTwoRegularClassFunction ψ = 0

theorem dadeOrdinarySectionFilteredExpansion_of_kernelSupport
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (hu : IsPGroup 2 (Subgroup.zpowers u))
    (hsupport : DadeOrdinarySectionKernelSupport χ u hu) :
    DadeOrdinarySectionFilteredExpansion χ u hu := by
  let H := Subgroup.centralizer (Subgroup.zpowers u : Set G)
  let support := localOrdinaryIrrepsInBrauerFilter
    (Subgroup.zpowers u) hu
    (Quotient.mk' (Sum.inl χ : BlockVertex G))
  refine ⟨ordinarySectionInnerCoefficient χ u, ?_⟩
  ext v
  have hexpansion := Representation.completeFamily_apply_eq_sum_inner
    (ordinaryIrrepFamily_complete H)
    (ordinarySectionFullClassFunction χ u)
    (ConjClasses.mk (v : H))
  rw [ordinarySectionFullClassFunction_mk] at hexpansion
  have hkernel := congrArg
    (fun f : BrauerClassFunctions H ↦ f.1 v) hsupport
  have hkernelScalar :
      ∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep H ↦ ψ ∉ support,
          ordinarySectionInnerCoefficient χ u ψ * ψ.character (v : H) = 0 := by
    simpa [H, support, DadeOrdinarySectionKernelSupport,
      ordinaryTwoRegularClassFunction, Finset.sum_apply, smul_eq_mul]
      using hkernel
  have hsum :
      ∑ ψ ∈ support,
          ordinarySectionInnerCoefficient χ u ψ * ψ.character (v : H) =
        ∑ ψ : OrdinaryIrrep H,
          ordinarySectionInnerCoefficient χ u ψ * ψ.character (v : H) := by
    have hpartition := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (OrdinaryIrrep H))
      (fun ψ ↦ ψ ∈ support)
      (fun ψ ↦ ordinarySectionInnerCoefficient χ u ψ * ψ.character (v : H))
    simpa [hkernelScalar] using hpartition
  have hfull : χ.character (u * (v : G)) =
      ∑ ψ : OrdinaryIrrep H,
        ordinarySectionInnerCoefficient χ u ψ * ψ.character (v : H) := by
    simpa [H, ordinarySectionFullClassFunction,
      ordinarySectionInnerCoefficient, OrdinaryIrrep.character_eq_family]
      using hexpansion
  have hselected := hfull.trans hsum.symm
  simpa [support, ordinarySectionClassFunction,
    ordinaryTwoRegularClassFunction, Finset.sum_apply, smul_eq_mul]
    using hselected

theorem generalizedDecompositionNumber_eq_zero_of_brauerAction_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (hu : IsPGroup 2 (Subgroup.zpowers u))
    (hfiltered : DadeSectionFilteredExpansion χ u hu)
    (φ : BrauerIrrep
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hzero : modularGroupAlgebraAction φ
      (brauerHomomorphism (Subgroup.zpowers u) hu
        (blockIdempotentFixed (Subgroup.zpowers u)
          (Quotient.mk' (Sum.inl χ : BlockVertex G)))) = 0) :
    generalizedDecompositionNumber χ u φ = 0 := by
  have hunique := congrFun
    (generalizedDecomposition_unique χ u
      (fun ψ ↦ if modularGroupAlgebraAction ψ
          (brauerHomomorphism (Subgroup.zpowers u) hu
            (blockIdempotentFixed (Subgroup.zpowers u)
              (Quotient.mk' (Sum.inl χ : BlockVertex G)))) = 0
        then 0 else generalizedDecompositionNumber χ u ψ)
      hfiltered)
    φ
  rw [if_pos hzero] at hunique
  exact hunique.symm

theorem dadeSectionFilteredExpansion_iff_coordinate_vanishing
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (hu : IsPGroup 2 (Subgroup.zpowers u)) :
    DadeSectionFilteredExpansion χ u hu ↔
      ∀ φ : BrauerIrrep
          (Subgroup.centralizer (Subgroup.zpowers u : Set G)),
        modularGroupAlgebraAction φ
            (brauerHomomorphism (Subgroup.zpowers u) hu
              (blockIdempotentFixed (Subgroup.zpowers u)
                (Quotient.mk' (Sum.inl χ : BlockVertex G)))) = 0 →
          generalizedDecompositionNumber χ u φ = 0 := by
  constructor
  · intro hfiltered φ hzero
    exact generalizedDecompositionNumber_eq_zero_of_brauerAction_eq_zero
      χ u hu hfiltered φ hzero
  · intro hvanishing
    rw [DadeSectionFilteredExpansion,
      generalizedDecomposition_expansion]
    apply Finset.sum_congr rfl
    intro φ _
    by_cases hzero : modularGroupAlgebraAction φ
        (brauerHomomorphism (Subgroup.zpowers u) hu
          (blockIdempotentFixed (Subgroup.zpowers u)
            (Quotient.mk' (Sum.inl χ : BlockVertex G)))) = 0
    · rw [if_pos hzero, hvanishing φ hzero, zero_smul]
    · rw [if_neg hzero]

theorem generalizedDecompositionNumber_eq_zero_of_ordinarySectionFilter
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (hu : IsPGroup 2 (Subgroup.zpowers u))
    (hsection : DadeOrdinarySectionFilteredExpansion χ u hu)
    (φ : BrauerIrrep
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hzero : modularGroupAlgebraAction φ
      (brauerHomomorphism (Subgroup.zpowers u) hu
        (blockIdempotentFixed (Subgroup.zpowers u)
          (Quotient.mk' (Sum.inl χ : BlockVertex G)))) = 0) :
    generalizedDecompositionNumber χ u φ = 0 := by
  obtain ⟨c, hc⟩ := hsection
  rw [generalizedDecompositionNumber, hc, map_sum]
  change (Finsupp.lapply φ :
      (BrauerIrrep
        (Subgroup.centralizer (Subgroup.zpowers u : Set G)) →₀ ℂ) →ₗ[ℂ] ℂ)
    (∑ ψ ∈ localOrdinaryIrrepsInBrauerFilter
      (Subgroup.zpowers u) hu
      (Quotient.mk' (Sum.inl χ : BlockVertex G)),
      (brauerCharacterBasis
        (Subgroup.centralizer (Subgroup.zpowers u : Set G))).repr
          (c ψ • ordinaryTwoRegularClassFunction ψ)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro ψ hψ
  have hselected := mem_localOrdinaryIrrepsInBrauerFilter.mp hψ
  have hdecomposition :=
    decompositionNumberAtOne_eq_zero_of_localFilter_and_brauerAction_zero
      (Subgroup.zpowers u) hu
      (Quotient.mk' (Sum.inl χ : BlockVertex G)) ψ φ hselected hzero
  rw [LinearEquiv.map_smul, map_smul]
  change c ψ * decompositionNumberAtOne ψ φ = 0
  rw [hdecomposition, mul_zero]

theorem dadeSectionFilteredExpansion_of_ordinarySectionFilter
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (hu : IsPGroup 2 (Subgroup.zpowers u))
    (hsection : DadeOrdinarySectionFilteredExpansion χ u hu) :
    DadeSectionFilteredExpansion χ u hu := by
  apply (dadeSectionFilteredExpansion_iff_coordinate_vanishing χ u hu).mpr
  intro φ hzero
  exact generalizedDecompositionNumber_eq_zero_of_ordinarySectionFilter
    χ u hu hsection φ hzero

theorem decompositionNumber_ne_zero_brauerProduct_of_dadeSectionFilter
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (u : G)
    (hu : IsPGroup 2 (Subgroup.zpowers u))
    (hfiltered : DadeSectionFilteredExpansion χ u hu)
    (φ : BrauerIrrep
      (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
    (hd : generalizedDecompositionNumber χ u φ ≠ 0) :
    brauerHomomorphism (Subgroup.zpowers u) hu
          (blockIdempotentFixed (Subgroup.zpowers u)
            (Quotient.mk' (Sum.inl χ : BlockVertex G))) *
        blockIdempotent
          (Quotient.mk' (Sum.inr φ :
            BlockVertex
              (Subgroup.centralizer (Subgroup.zpowers u : Set G)))) ≠ 0 := by
  apply brauerProduct_ne_zero_of_action_ne_zero
  intro hzero
  exact hd
    (generalizedDecompositionNumber_eq_zero_of_brauerAction_eq_zero
      χ u hu hfiltered φ hzero)

end

end Submission
