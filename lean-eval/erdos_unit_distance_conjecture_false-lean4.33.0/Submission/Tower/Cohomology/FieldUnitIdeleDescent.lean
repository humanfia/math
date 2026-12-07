import Submission.Tower.Cohomology.SupportedIdeleH2
import Submission.Tower.Cohomology.MultiplicativeH2ExactDescent
import Submission.External.CFT.AlgebraicNumberTheory.Idele.Principal
import Submission.External.CFT.AlgebraicNumberTheory.Idele.Cohomology.SupportedBridge

/-!
# Descending a supported idèle primitive to field units

If the principal idèles of a field-unit two-cocycle lie in the `S = ∅`
supported subgroup, the local idèle calculation supplies a primitive in the
full relative-idèle group.  Vanishing of degree-one idèle-class cohomology and
the concrete principal-idèle short exact sequence descend that primitive to
principal idèles, and the equivariant field-unit equivalence transports it
back to the original coefficient group.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open scoped NumberField
open NumberField IsDedekindDomain
open RelativeIdeleGroup.Cohomology
open LocalClassFieldTheory

set_option linter.style.haveILetI false

noncomputable section

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- A field-unit two-cocycle whose principal-idèle values are supported at
`S = ∅` is a field-unit coboundary when the base is totally complex, the
extension is everywhere unramified, and the relative idèle class group has
vanishing `H¹`. -/
theorem fieldUnit_isMulCoboundary₂_of_supported_idele
    (hComplex : ∀ v : InfinitePlace K, ¬ v.IsReal)
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (hHOne :
      letI := ideleClassMulDistribMulAction K L
      IsZero (groupCohomology
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) 1))
    (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ)
    (hc :
      letI := galoisGroupFieldUnitsMulDistribMulAction K L
      groupCohomology.IsMulCocycle₂ c)
    (hSupported : ∀ gh,
      RelativeIdeleGroup.principalIdele K L (c gh) ∈
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) ∅) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    groupCohomology.IsMulCoboundary₂ c := by
  letI := galoisGroupFieldUnitsMulDistribMulAction K L
  letI := relativeIdeleMulDistribMulAction K L
  letI := principalIdeleMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction K L
  letI := relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
    (K := K) (L := L) ∅
  let cS : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) ∅ :=
    fun gh =>
      ⟨RelativeIdeleGroup.principalIdele K L (c gh), hSupported gh⟩
  have hcS : groupCohomology.IsMulCocycle₂ cS := by
    intro g h j
    apply Subtype.ext
    change
      RelativeIdeleGroup.principalIdele K L (c (g * h, j)) *
          RelativeIdeleGroup.principalIdele K L (c (g, h)) =
        g • RelativeIdeleGroup.principalIdele K L (c (h, j)) *
          RelativeIdeleGroup.principalIdele K L (c (g, h * j))
    rw [RelativeIdeleGroup.smul_principalIdele]
    have hmap :
        Units.map g.toRingEquiv.toMonoidHom (c (h, j)) =
          Units.mapEquiv g.toMulEquiv (c (h, j)) := by
      apply Units.ext
      rfl
    rw [hmap]
    simpa only [map_mul,
      galoisGroupFieldUnitsMulDistribMulAction_smul] using
      congrArg (RelativeIdeleGroup.principalIdele K L) (hc g h j)
  have hfull : groupCohomology.IsMulCoboundary₂
      (fun gh => (cS gh : RelativeIdeleGroup K L)) := by
    exact relativeIdele_of_supported_empty_isMulCoboundary₂
      hComplex hunram cS hcS
  let e := fieldUnitsEquivPrincipalIdeles K L
  let i := (RelativeIdeleGroup.principalSubgroup K L).subtype
  let q : RelativeIdeleGroup K L →*
      RelativeIdeleGroup.ClassGroup K L :=
    QuotientGroup.mk' (RelativeIdeleGroup.principalSubgroup K L)
  have hprincipal : groupCohomology.IsMulCoboundary₂
      (fun gh => e (c gh)) := by
    apply isMulCoboundary₂_of_exact_of_hOne_isZero
      i q
      (principalIdeleSubtype_equivariant K L)
      (ideleClassQuotientMap_equivariant K L)
      (RelativeIdeleGroup.principalSubgroup K L).subtype_injective
      (QuotientGroup.mk'_surjective
        (RelativeIdeleGroup.principalSubgroup K L))
      (principalIdele_ideleClass_exact K L)
      (fun gh => e (c gh)) hHOne
    simpa [i, e, cS] using hfull
  exact isMulCoboundary₂_of_map_equivariant_mulEquiv
    e (fieldUnitsEquivPrincipalIdeles_smul K L) c hprincipal

omit [IsGalois K L] in
/-- A torsion field unit is integral at every finite place, so its principal
relative idèle belongs to the supported subgroup for `S = ∅`. -/
theorem principalIdele_mem_supported_empty_of_pow_eq_one
    (x : Lˣ) (n : ℕ) (hn : 0 < n) (hx : x ^ n = 1) :
    RelativeIdeleGroup.principalIdele K L x ∈
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) ∅ := by
  have hxL : ((x : L) ^ n) = 1 := by
    simpa using congrArg (fun y : Lˣ => (y : L)) hx
  have hxS : x ∈ SUnitGroup (K := L)
      (finitePlacesAbove (K := K) (L := L) ∅) := by
    rw [mem_SUnitGroup_iff]
    intro v _
    have hvpow : (v.valuation L (x : L)) ^ n = 1 := by
      rw [← map_pow, hxL, map_one]
    exact (pow_eq_one_iff_left
      (a := v.valuation L (x : L)) (Nat.ne_of_gt hn)).mp hvpow
  have hOrdinary :
      IdeleGroup.principalIdele L x ∈
        IdeleGroup.supportedAt (K := L)
          (finitePlacesAbove (K := K) (L := L) ∅ : Set _) :=
    (principalIdele_mem_supportedAt_iff_sUnit
      (L := L) (finitePlacesAbove (K := K) (L := L) ∅) x).2 hxS
  apply (relativeIdeleBaseChange_mem_supportedAt_iff
    (K := K) (L := L) ∅ _).2
  simpa using hOrdinary

/-- Under the idèle hypotheses, any field-unit two-cocycle whose values have
a common positive exponent is already a field-unit two-coboundary. -/
theorem fieldUnit_isMulCoboundary₂_of_pow_eq_one
    (hComplex : ∀ v : InfinitePlace K, ¬ v.IsReal)
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (hHOne :
      letI := ideleClassMulDistribMulAction K L
      IsZero (groupCohomology
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) 1))
    (n : ℕ) (hn : 0 < n)
    (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ)
    (hc :
      letI := galoisGroupFieldUnitsMulDistribMulAction K L
      groupCohomology.IsMulCocycle₂ c)
    (htors : ∀ gh, c gh ^ n = 1) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    groupCohomology.IsMulCoboundary₂ c :=
  fieldUnit_isMulCoboundary₂_of_supported_idele
    hComplex hunram hHOne c hc
      (fun gh => principalIdele_mem_supported_empty_of_pow_eq_one
        (K := K) (L := L) (c gh) n hn (htors gh))

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
/-- An ambient principal-idèle primitive descends to a field-unit primitive
whenever the relative idèle class group has vanishing `H¹`. -/
theorem fieldUnit_isMulCoboundary₂_of_ambient_principalIdele
    (hHOne :
      letI := ideleClassMulDistribMulAction K L
      IsZero (groupCohomology
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) 1))
    (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ)
    (hfull :
      letI := relativeIdeleMulDistribMulAction K L
      groupCohomology.IsMulCoboundary₂
        (fun gh => RelativeIdeleGroup.principalIdele K L (c gh))) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    groupCohomology.IsMulCoboundary₂ c := by
  letI := galoisGroupFieldUnitsMulDistribMulAction K L
  letI := relativeIdeleMulDistribMulAction K L
  letI := principalIdeleMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction K L
  let e := fieldUnitsEquivPrincipalIdeles K L
  let i := (RelativeIdeleGroup.principalSubgroup K L).subtype
  let q : RelativeIdeleGroup K L →*
      RelativeIdeleGroup.ClassGroup K L :=
    QuotientGroup.mk' (RelativeIdeleGroup.principalSubgroup K L)
  have hprincipal : groupCohomology.IsMulCoboundary₂
      (fun gh => e (c gh)) := by
    apply isMulCoboundary₂_of_exact_of_hOne_isZero
      i q
      (principalIdeleSubtype_equivariant K L)
      (ideleClassQuotientMap_equivariant K L)
      (RelativeIdeleGroup.principalSubgroup K L).subtype_injective
      (QuotientGroup.mk'_surjective
        (RelativeIdeleGroup.principalSubgroup K L))
      (principalIdele_ideleClass_exact K L)
      (fun gh => e (c gh)) hHOne
    simpa [i, e] using hfull
  exact isMulCoboundary₂_of_map_equivariant_mulEquiv
    e (fieldUnitsEquivPrincipalIdeles_smul K L) c hprincipal

/-- For an everywhere-unramified extension, a field-unit two-cocycle whose
principal-idèle values are supported at `S = ∅` is a field-unit coboundary as
soon as the relative idèle class group has vanishing `H¹`. -/
theorem
    fieldUnit_isMulCoboundary₂_of_supported_idele_of_everywhereUnramified
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (hHOne :
      letI := ideleClassMulDistribMulAction K L
      IsZero (groupCohomology
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) 1))
    (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ)
    (hc :
      letI := galoisGroupFieldUnitsMulDistribMulAction K L
      groupCohomology.IsMulCocycle₂ c)
    (hSupported : ∀ gh,
      RelativeIdeleGroup.principalIdele K L (c gh) ∈
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) ∅) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    groupCohomology.IsMulCoboundary₂ c := by
  letI := galoisGroupFieldUnitsMulDistribMulAction K L
  letI := relativeIdeleMulDistribMulAction K L
  letI := relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
    (K := K) (L := L) ∅
  let cS : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) →
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) ∅ :=
    fun gh =>
      ⟨RelativeIdeleGroup.principalIdele K L (c gh), hSupported gh⟩
  have hcS : groupCohomology.IsMulCocycle₂ cS := by
    intro g h j
    apply Subtype.ext
    change
      RelativeIdeleGroup.principalIdele K L (c (g * h, j)) *
          RelativeIdeleGroup.principalIdele K L (c (g, h)) =
        g • RelativeIdeleGroup.principalIdele K L (c (h, j)) *
          RelativeIdeleGroup.principalIdele K L (c (g, h * j))
    rw [RelativeIdeleGroup.smul_principalIdele]
    have hmap :
        Units.map g.toRingEquiv.toMonoidHom (c (h, j)) =
          Units.mapEquiv g.toMulEquiv (c (h, j)) := by
      apply Units.ext
      rfl
    rw [hmap]
    simpa only [map_mul,
      galoisGroupFieldUnitsMulDistribMulAction_smul] using
      congrArg (RelativeIdeleGroup.principalIdele K L) (hc g h j)
  have hfull : groupCohomology.IsMulCoboundary₂
      (fun gh => RelativeIdeleGroup.principalIdele K L (c gh)) := by
    simpa [cS] using
      (relativeIdele_of_supported_empty_isMulCoboundary₂_of_everywhereUnramified
        hunram cS hcS)
  exact fieldUnit_isMulCoboundary₂_of_ambient_principalIdele hHOne c hfull

/-- For an everywhere-unramified extension with idèle-class `H¹=0`, every
field-unit two-cocycle whose values have a common positive exponent is a
field-unit two-coboundary. -/
theorem
    fieldUnit_isMulCoboundary₂_of_pow_eq_one_of_everywhereUnramified
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (hHOne :
      letI := ideleClassMulDistribMulAction K L
      IsZero (groupCohomology
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) 1))
    (n : ℕ) (hn : 0 < n)
    (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ)
    (hc :
      letI := galoisGroupFieldUnitsMulDistribMulAction K L
      groupCohomology.IsMulCocycle₂ c)
    (htors : ∀ gh, c gh ^ n = 1) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    groupCohomology.IsMulCoboundary₂ c :=
  fieldUnit_isMulCoboundary₂_of_supported_idele_of_everywhereUnramified
    hunram hHOne c hc
      (fun gh => principalIdele_mem_supported_empty_of_pow_eq_one
        (K := K) (L := L) (c gh) n hn (htors gh))

end

end Submission.Tower.Cohomology
