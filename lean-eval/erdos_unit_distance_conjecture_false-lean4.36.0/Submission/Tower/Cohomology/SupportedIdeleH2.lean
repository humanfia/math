import Submission.Tower.Cohomology.ComplexArchimedeanIdeleH2
import Submission.Tower.Cohomology.UnramifiedIdeleOutsideH2
import Submission.Tower.Cohomology.MultiplicativeH2ProductsAndEquiv

/-!
# Degree-two primitives in the supported relative idèle group

For `S = ∅`, combine the complex archimedean factors with the unramified
finite integral factors.  The resulting binary-product primitive is then
transported through the concrete equivariant decomposition of the supported
relative-idèle subgroup.
-/

namespace Submission.Tower.Cohomology

open scoped NumberField
open NumberField IsDedekindDomain

set_option linter.style.haveILetI false

noncomputable section

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- For a totally complex base and an everywhere-unramified extension, every
two-cocycle in the product of unrestricted and outside-integral local factors
has a primitive. -/
theorem relativeUnrestrictedProdOutside_empty_isMulCoboundary₂
    (hComplex : ∀ v : InfinitePlace K, ¬ v.IsReal)
    (hunram : Submission.Tower.IsEverywhereUnramified K L) :
    letI := relativeUnrestrictedProdOutsideAction
      (K := K) (L := L) ∅
    ∀ (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
        RelativeUnrestrictedSPlaceFactors (K := K) (L := L) ∅ ×
          RelativeOutsideSPlaceFactors (K := K) (L := L) ∅),
      groupCohomology.IsMulCocycle₂ c →
        groupCohomology.IsMulCoboundary₂ c := by
  letI := relativeUnrestrictedSPlaceFactorsAction
    (K := K) (L := L) ∅
  letI := relativeOutsideSPlaceFactorsAction
    (K := K) (L := L) ∅
  letI := relativeUnrestrictedProdOutsideAction
    (K := K) (L := L) ∅
  intro c hc
  exact isMulCoboundary₂_prod_of_factors c hc
    (relativeUnrestrictedEmptyPlaceFactors_isMulCoboundary₂_of_totallyComplex
      hComplex)
    (relativeOutsideSPlaceFactors_isMulCoboundary₂_of_everywhereUnramified
      ∅ hunram)

/-- For a totally complex base and an everywhere-unramified extension, every
two-cocycle in the actual supported relative-idèle subgroup for `S = ∅` has
an explicit multiplicative primitive. -/
theorem relativeIdeleSupported_empty_isMulCoboundary₂
    (hComplex : ∀ v : InfinitePlace K, ¬ v.IsReal)
    (hunram : Submission.Tower.IsEverywhereUnramified K L) :
    letI := relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) ∅
    ∀ (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) ∅),
      groupCohomology.IsMulCocycle₂ c →
        groupCohomology.IsMulCoboundary₂ c := by
  letI := relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
    (K := K) (L := L) ∅
  letI := relativeUnrestrictedProdOutsideAction
    (K := K) (L := L) ∅
  intro c hc
  let e := relativeIdeleSupportedEquivUnrestrictedProdOutside
    (K := K) (L := L) ∅
  have hequiv : ∀ g x, e (g • x) = g • e x :=
    relativeIdeleSupportedEquivUnrestrictedProdOutside_smul
      (K := K) (L := L) ∅
  have hc' : groupCohomology.IsMulCocycle₂ (fun gh => e (c gh)) :=
    isMulCocycle₂_map_equivariant_mulEquiv e hequiv c hc
  have hb' : groupCohomology.IsMulCoboundary₂ (fun gh => e (c gh)) :=
    relativeUnrestrictedProdOutside_empty_isMulCoboundary₂
      hComplex hunram _ hc'
  exact isMulCoboundary₂_of_map_equivariant_mulEquiv e hequiv c hb'

/-- A primitive in the supported subgroup remains a primitive after coercion
to the full relative-idèle group.  Thus any supported two-cocycle has a
full-relative-idèle primitive under the same arithmetic hypotheses. -/
theorem relativeIdele_of_supported_empty_isMulCoboundary₂
    (hComplex : ∀ v : InfinitePlace K, ¬ v.IsReal)
    (hunram : Submission.Tower.IsEverywhereUnramified K L) :
    letI := relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) ∅
    letI := relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
    ∀ (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) ∅),
      groupCohomology.IsMulCocycle₂ c →
        groupCohomology.IsMulCoboundary₂
          (fun gh => (c gh : RelativeIdeleGroup K L)) := by
  letI := relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
    (K := K) (L := L) ∅
  letI := relativeIdeleRestrictedMulDistribMulAction
    (K := K) (L := L)
  intro c hc
  obtain ⟨b, hb⟩ :=
    relativeIdeleSupported_empty_isMulCoboundary₂
      hComplex hunram c hc
  refine ⟨fun g => (b g : RelativeIdeleGroup K L), ?_⟩
  intro g h
  change
    ((g • b h / b (g * h) * b g :
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) ∅) : RelativeIdeleGroup K L) =
      (c (g, h) : RelativeIdeleGroup K L)
  exact congrArg Subtype.val (hb g h)

/-- In an everywhere-unramified extension, every two-cocycle in the product
of unrestricted and outside-integral local factors has a primitive; the
infinite factors use the archimedean clause of unramifiedness directly. -/
theorem
    relativeUnrestrictedProdOutside_empty_isMulCoboundary₂_of_everywhereUnramified
    (hunram : Submission.Tower.IsEverywhereUnramified K L) :
    letI := relativeUnrestrictedProdOutsideAction
      (K := K) (L := L) ∅
    ∀ (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
        RelativeUnrestrictedSPlaceFactors (K := K) (L := L) ∅ ×
          RelativeOutsideSPlaceFactors (K := K) (L := L) ∅),
      groupCohomology.IsMulCocycle₂ c →
        groupCohomology.IsMulCoboundary₂ c := by
  letI := relativeUnrestrictedSPlaceFactorsAction
    (K := K) (L := L) ∅
  letI := relativeOutsideSPlaceFactorsAction
    (K := K) (L := L) ∅
  letI := relativeUnrestrictedProdOutsideAction
    (K := K) (L := L) ∅
  intro c hc
  exact isMulCoboundary₂_prod_of_factors c hc
    (relativeUnrestrictedEmptyPlaceFactors_isMulCoboundary₂_of_everywhereUnramified
      hunram)
    (relativeOutsideSPlaceFactors_isMulCoboundary₂_of_everywhereUnramified
      ∅ hunram)

/-- In an everywhere-unramified extension, every two-cocycle in the actual
supported relative-idèle subgroup for `S = ∅` has an explicit primitive. -/
theorem
    relativeIdeleSupported_empty_isMulCoboundary₂_of_everywhereUnramified
    (hunram : Submission.Tower.IsEverywhereUnramified K L) :
    letI := relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) ∅
    ∀ (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) ∅),
      groupCohomology.IsMulCocycle₂ c →
        groupCohomology.IsMulCoboundary₂ c := by
  letI := relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
    (K := K) (L := L) ∅
  letI := relativeUnrestrictedProdOutsideAction
    (K := K) (L := L) ∅
  intro c hc
  let e := relativeIdeleSupportedEquivUnrestrictedProdOutside
    (K := K) (L := L) ∅
  have hequiv : ∀ g x, e (g • x) = g • e x :=
    relativeIdeleSupportedEquivUnrestrictedProdOutside_smul
      (K := K) (L := L) ∅
  have hc' : groupCohomology.IsMulCocycle₂ (fun gh => e (c gh)) :=
    isMulCocycle₂_map_equivariant_mulEquiv e hequiv c hc
  have hb' : groupCohomology.IsMulCoboundary₂ (fun gh => e (c gh)) :=
    relativeUnrestrictedProdOutside_empty_isMulCoboundary₂_of_everywhereUnramified
      hunram _ hc'
  exact isMulCoboundary₂_of_map_equivariant_mulEquiv e hequiv c hb'

/-- Any supported two-cocycle in an everywhere-unramified extension has a
primitive after coercion to the full relative-idèle group. -/
theorem
    relativeIdele_of_supported_empty_isMulCoboundary₂_of_everywhereUnramified
    (hunram : Submission.Tower.IsEverywhereUnramified K L) :
    letI := relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) ∅
    letI := relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
    ∀ (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) ∅),
      groupCohomology.IsMulCocycle₂ c →
        groupCohomology.IsMulCoboundary₂
          (fun gh => (c gh : RelativeIdeleGroup K L)) := by
  letI := relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
    (K := K) (L := L) ∅
  letI := relativeIdeleRestrictedMulDistribMulAction
    (K := K) (L := L)
  intro c hc
  obtain ⟨b, hb⟩ :=
    relativeIdeleSupported_empty_isMulCoboundary₂_of_everywhereUnramified
      hunram c hc
  refine ⟨fun g => (b g : RelativeIdeleGroup K L), ?_⟩
  intro g h
  change
    ((g • b h / b (g * h) * b g :
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) ∅) : RelativeIdeleGroup K L) =
      (c (g, h) : RelativeIdeleGroup K L)
  exact congrArg Subtype.val (hb g h)

end

end Submission.Tower.Cohomology
