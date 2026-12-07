/- Vendored source; module import paths mechanically relocated under Submission.Vendor. -/
import Submission.Vendor.ClassFieldTheory.AlgebraicNumberTheory.Adele.FiniteRestrictedProductBaseChange
import Submission.Vendor.ClassFieldTheory.LocalClassFieldTheory.Finite.UnramifiedConductor
import Submission.Vendor.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.NormConductor
import Submission.Compat.Completion
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

set_option autoImplicit false

/-!
# Unramified finite places and abelian norm conductors

For a finite abelian extension of number fields, the selected local
higher-unit exponent of the actual idèle-class norm subgroup vanishes
exactly at the finite places where the chosen completed extension is
unramified.

The converse to the general unramifiedness implication uses finite local
reciprocity.  Integral units are transported from the adic completion
used by the idèle library to the absolute-value completion used by local
class field theory, and the local conductor-zero criterion then detects
unramifiedness.
-/

open scoped NumberField Classical NNReal ValuativeRel

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

omit [NumberField L] in
/-- For a finite abelian extension, the chosen finite-place norm
conductor has exponent zero exactly when the chosen completed extension
is unramified. -/
theorem
    ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v = 0 ↔
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v := by
  constructor
  · intro hzero
    have hadic :
        (v.adicCompletionIntegers K).units ≤
          _root_.chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v :=
      (ideleClassNormLocalHigherUnitExponent_eq_zero_iff
        (K := K) (L := L) v).1 hzero
    let vK := HeightOneSpectrum.adicAbv K v
    let w := _root_.chosenFinitePlaceExtension (L := L) v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v
    let hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    let : SMul K w.1.UCompletion := hK.toSMul
    let : Algebra vK.UCompletion w.1.UCompletion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    let :=
      LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
    let :=
      LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
    let E := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let : FiniteDimensional vK.UCompletion E :=
      AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
    let : IsAbelianGalois vK.UCompletion E :=
      LocalClassFieldTheory.localizedCompletion_isAbelianGalois
        vK hvK w
    let : NontriviallyNormedField vK.UCompletion :=
      absoluteValueExtension_completionNontriviallyNormedField
        vK hvK
    let : LocallyCompactSpace vK.UCompletion :=
      AbsoluteValue.UCompletion.locallyCompactSpace
        (_root_.finitePlaceCompletionBaseMap_isometry v)
    let : IsUltrametricDist vK.UCompletion :=
      completionIsUltrametricDist vK hvKna
    let : Valued vK.UCompletion ℝ≥0 :=
      _root_.finitePlaceCompletionValued vK hvKna
    let vBase : Valuation vK.UCompletion ℝ≥0 := Valued.v
    let : vBase.IsNontrivial :=
      (inferInstance :
        (NormedField.valuation
          (K := vK.UCompletion)).IsNontrivial)
    let : ValuativeRel vK.UCompletion :=
      _root_.finitePlaceCompletionValuativeRel vK hvKna
    let : vBase.Compatible :=
      Valuation.Compatible.ofValuation vBase
    let : ValuativeRel.IsNontrivial vK.UCompletion :=
      (ValuativeRel.isNontrivial_iff_isNontrivial vBase).2
        inferInstance
    let : IsValuativeTopology vK.UCompletion :=
      isValuativeTopology_of_valued_ofValuation
        vK.UCompletion ℝ≥0
    let : IsNonarchimedeanLocalField vK.UCompletion :=
      { toIsValuativeTopology := inferInstance
        toLocallyCompactSpace := inferInstance
        toIsNontrivial := inferInstance }
    let : FiniteDimensional vK.UCompletion w.1.UCompletion :=
      AlgebraicNumberTheory.Valuations.completionModuleFinite
        vK hvK w
    let : ContinuousSMul vK.UCompletion w.1.UCompletion :=
      continuousSMul_of_algebraMap _ _
        (AbsoluteValue.completionMap_isometry
          vK w.1 w.2).continuous
    let : LocallyCompactSpace w.1.UCompletion :=
      LocallyCompactSpace.of_finiteDimensional_of_complete
        vK.UCompletion w.1.UCompletion
    let eCompletion : E ≃ᵢ w.1.UCompletion :=
      { toEquiv :=
          (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
            vK hvK w).toEquiv
        isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
    let : LocallyCompactSpace E :=
      (eCompletion.toHomeomorph.locallyCompactSpace_iff).2
        inferInstance
    let : IsUltrametricDist E :=
      _root_.localizedCompletionIsUltrametricDist
        vK w hvKna
    let : Valued E ℝ≥0 :=
      _root_.localizedCompletionFinitePlaceValued
        vK w hvKna
    let : ValuativeRel E :=
      _root_.localizedCompletionFinitePlaceValuativeRel
        vK w hvKna
    let vExtension : Valuation E ℝ≥0 := Valued.v
    let : vExtension.Compatible :=
      Valuation.Compatible.ofValuation vExtension
    let vExtensionRel := ValuativeRel.valuation E
    let : Valuation.HasExtension
        (ValuativeRel.valuation vK.UCompletion)
        vExtensionRel :=
      _root_.localizedCompletionValuationHasExtension
        vK w hvKna
    let : vExtensionRel.IsNontrivial :=
      Valuation.IsNontrivial.of_hasExtension
        (ValuativeRel.valuation vK.UCompletion)
        vExtensionRel
    let : ValuativeRel.IsNontrivial E :=
      (ValuativeRel.isNontrivial_iff_isNontrivial
        vExtensionRel).2 inferInstance
    let : IsValuativeTopology E :=
      isValuativeTopology_of_valued_ofValuation E ℝ≥0
    let : IsNonarchimedeanLocalField E :=
      { toIsValuativeTopology := inferInstance
        toLocallyCompactSpace := inferInstance
        toIsNontrivial := inferInstance }
    let : Algebra 𝒪[vK.UCompletion] E :=
      Algebra.ofSubsemiring 𝒪[vK.UCompletion]
    let :
        IsIntegralClosure 𝒪[E] 𝒪[vK.UCompletion] E :=
      _root_.localizedCompletionIsIntegralClosureWithExtension
        vK w hvK hvKna
    let : Module.Finite 𝒪[vK.UCompletion] 𝒪[E] :=
      integerRing_moduleFinite_of_isIntegralClosure
        vK.UCompletion E
    let eField :
        vK.UCompletion ≃+* v.adicCompletion K :=
      _root_.finitePlaceCompletionRingEquiv v
    have hmem (x : vK.UCompletion) :
        eField x ∈ v.adicCompletionIntegers K ↔
          x ∈ 𝒪[vK.UCompletion] := by
      simpa [vK, eField] using
        (_root_.finitePlaceCompletionRingEquiv_mem_integers_iff
          v x)
    let e :
        vK.UCompletionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
      _root_.finitePlaceCompletionUnitsContinuousMulEquiv v
    have hfield :
        LocalFieldTheory.fieldPrincipalUnits
            vK.UCompletion 0 ≤
          LocalFieldTheory.localNormSubgroup
            vK.UCompletion E := by
      intro x hx
      change
        x ∈
          (LocalFieldTheory.principalUnits
            vK.UCompletion 0).map
              (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                vK.UCompletion) at hx
      rcases hx with ⟨u, _hu, rfl⟩
      have hxIntegral :
          LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.UCompletion u ∈
            (𝒪[vK.UCompletion]).units := by
        rw [Submonoid.mem_units_iff]
        exact ⟨u.1.2, u.2.2⟩
      have heIntegral :
          e (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                vK.UCompletion u) ∈
            (v.adicCompletionIntegers K).units := by
        change
          Units.mapEquiv eField.toMulEquiv
                (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
                  vK.UCompletion u) ∈
            (v.adicCompletionIntegers K).units
        exact
          (_root_.unitsMapEquiv_mem_units_iff
            eField.toMulEquiv
            (𝒪[vK.UCompletion]).toSubmonoid
            (v.adicCompletionIntegers K).toSubmonoid
            hmem
            (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.UCompletion u)).2 hxIntegral
      have heNorm := hadic heIntegral
      change
        e (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.UCompletion u) ∈
          (LocalFieldTheory.localNormSubgroup
            vK.UCompletion E).map e.toMonoidHom at heNorm
      rcases heNorm with ⟨z, hz, hze⟩
      have hzEq :
          z =
            LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
              vK.UCompletion u :=
        e.injective hze
      exact hzEq ▸ hz
    have hlocalConductor :
        LocalClassFieldTheory.localConductorExponent
            vK.UCompletion E = 0 :=
      (LocalClassFieldTheory.localConductorExponent_eq_zero_iff
        vK.UCompletion E).2 hfield
    have hunramified :
        IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
          vK.UCompletion E :=
      (LocalClassFieldTheory.isUnramifiedValuedExtension_iff_localConductorExponent_eq_zero
        vK.UCompletion E).2 hlocalConductor
    simpa [_root_.ChosenFinitePlaceIsUnramified] using
      hunramified
  · intro hunramified
    exact
      ideleClassNormLocalHigherUnitExponent_eq_zero_of_chosenUnramified
        (K := K) (L := L) v hunramified

/-- For a finite abelian extension, the constructed norm modulus is
supported at exactly the finite places where the chosen completed
extension is ramified. -/
theorem
    mem_ideleClassNormDefiningModulus_support_iff_not_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈
        (ideleClassNormDefiningModulus
          (K := K) (L := L)).support ↔
      ¬ _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v := by
  rw [mem_ideleClassNormDefiningModulus_support_iff]
  exact
    not_congr
      ((ideleClassNormLocalHigherUnitExponent_eq_zero_iff
          (K := K) (L := L) v).symm.trans
        (ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
          (K := K) (L := L) v))

end GlobalClassFields
end GlobalClassFieldTheory
