import Submission.Lib.PrimeChartGenericFiber
import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
/-! Adapted from: here:o037
The rational reciprocal-j chart is an affine Dedekind scheme. -/
namespace Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open scoped TensorProduct Polynomial nonZeroDivisors Submission.Lib.PrimeChartNormalization
noncomputable section
/-- The coordinate algebra of the rational chart. -/
abbrev rationalChartRing (p : ℕ) := ℚ ⊗[BaseRing] (chartAlgebra p)
theorem chart_normal (p : ℕ) [Fact p.Prime] : IsIntegrallyClosed (chartAlgebra p) := by
  have := chart_module_finite p
  have := chart_isIntegralClosure p
  have := chart_isFractionRing p
  apply (isIntegrallyClosed_iff (functionField p)).mpr
  exact fun {x} hx => (IsIntegralClosure.isIntegral_iff (A := chartAlgebra p)
    (R := reciprocalLine)).mp (isIntegral_trans x hx)
private def genericPolynomialMap (p : ℕ) : ℚ[X] →+* rationalChartRing p :=
  let f : BaseRing[X] →ₐ[BaseRing] chartAlgebra p := (lineToChart p).comp reciprocalLineEquiv.toAlgHom
  (Algebra.TensorProduct.map (AlgHom.id BaseRing ℚ) f).toRingHom.comp
    (polyEquivTensor BaseRing ℚ).toRingEquiv.toRingHom
private theorem genericPolynomialMap_finite (p : ℕ) [Fact p.Prime] :
    (genericPolynomialMap p).Finite := by
  have h : (lineToChart p).Finite := RingHom.finite_algebraMap.mpr (chart_module_finite p)
  have hId : (AlgHom.id BaseRing ℚ).Finite := RingHom.Finite.id ℚ
  exact (RingHom.Finite.tensorProductMap (f := AlgHom.id BaseRing ℚ)
    (g := (lineToChart p).comp reciprocalLineEquiv.toAlgHom) hId
    (h.comp reciprocalLineEquiv.toRingEquiv.finite)).comp
    (polyEquivTensor BaseRing ℚ).toRingEquiv.finite
/-- The ring of the generic fiber is normal, finite over the rational polynomial
line, and one-dimensional. -/
theorem rationalChartRing_dedekind (p : ℕ) [Fact p.Prime] :
    IsDedekindDomain (rationalChartRing p) := by
  let B := chartAlgebra p
  let A := rationalChartRing p
  let M := Algebra.algebraMapSubmonoid B BaseRing⁰
  let : Algebra B A := Algebra.TensorProduct.rightAlgebra
  have hB : Function.Injective (algebraMap BaseRing B) :=
    fun _ _ h => PowerSeries.C_injective (congrArg Subtype.val h)
  have hM : M ≤ B⁰ := map_le_nonZeroDivisors_of_injective _ hB le_rfl
  have : IsLocalization M A := IsLocalization.tensorRight ℚ BaseRing⁰
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A hM
  have : IsIntegrallyClosed B := chart_normal p
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A M hM
  let : Algebra ℚ[X] A := (genericPolynomialMap p).toAlgebra
  have : Module.Finite ℚ[X] A := genericPolynomialMap_finite p
  have : IsNoetherianRing A := isNoetherian_of_tower ℚ[X] inferInstance
  have : Ring.DimensionLEOne A := Ring.DimensionLEOne.of_isIntegral ℚ[X] A
  exact { ‹IsDomain A›, ‹IsNoetherianRing A›, ‹Ring.DimensionLEOne A›, ‹IsIntegrallyClosed A› with }
abbrev rationalChart (p : ℕ) := (Over.pullback Submission.Lib.PrimeChartGenericFiber.genericInclusion).obj (chart p)
/-- The explicit affine presentation of the rational chart. -/
def rationalChartIso (p : ℕ) : (rationalChart p).left ≅ Spec (.of (rationalChartRing p)) :=
  (pullbackSymmetry _ _) ≪≫ pullbackSpecIso BaseRing ℚ (chartAlgebra p)
local instance rationalChart_integral (p : ℕ) [Fact p.Prime] : IsIntegral (rationalChart p).left := by
  have : IsDedekindDomain (rationalChartRing p) := rationalChartRing_dedekind p
  exact IsIntegral.of_isIso (rationalChartIso p).inv
private theorem affine_dedekind_valuation (A : Type) [CommRing A] [IsDedekindDomain A]
    (y : Spec (.of A)) : ValuationRing ((Spec (.of A)).presheaf.stalk y) := by
  have : y.asIdeal.IsPrime := y.isPrime
  let L := Localization.AtPrime y.asIdeal
  have : IsDedekindDomain L := IsLocalization.AtPrime.isDedekindDomain A y.asIdeal L
  have : ValuationRing L :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain L).out 3 2).mp
      (inferInstance : IsDedekindDomain L)
  let z := (Spec.stalkIso (.of A) y).symm.commRingCatIsoToRingEquiv
  exact Function.Surjective.valuationRing z.toRingHom z.surjective
/-- All local rings on the rational chart are valuation rings, including the
generic-point field. -/
theorem rationalChart_valuation (p : ℕ) [Fact p.Prime] (x : (rationalChart p).left) :
    ValuationRing ((rationalChart p).left.presheaf.stalk x) := by
  let A := rationalChartRing p
  have : IsDedekindDomain A := rationalChartRing_dedekind p
  let e := rationalChartIso p
  have := affine_dedekind_valuation A (e.hom x)
  let z := (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  exact Function.Surjective.valuationRing z.toRingHom z.surjective
end
end Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
