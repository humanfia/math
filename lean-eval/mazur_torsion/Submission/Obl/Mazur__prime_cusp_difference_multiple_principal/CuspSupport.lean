import Submission.Lib.CuspDivisorFiber
import Submission.Lib.GeometricCuspOrders
import Submission.Lib.PrimeLevelModularUnit
import Submission.Lib.PrimeCuspPole
import Submission.Lib.AbelSumDetection.SmoothLifting
import Submission.Obl.Mazur__prime_chart_smooth_at_cusps.CuspFiber
namespace Submission.Obl.Mazur__prime_cusp_difference_multiple_principal
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.PrimeChartCusps Submission.Lib.CuspidalDivisorCriterion
open Submission.Lib.CuspDivisorFiber Submission.Lib.GeometricDivisors
noncomputable section
variable {p : ℕ} [Fact p.Prime]
/-- Over the algebraic closure, a character at parameter zero is the base
change of one of the two rational cusp characters. -/
theorem classify_character (e : chartAlgebra p →+* Qbar) (he : e (parameter p) = 0) :
    e = constants.comp (infChar p) ∨ e = constants.comp (zeroCuspChar p).toRingHom := by
  let := constants.toAlgebra
  let v : chartAlgebra p →ₐ[BaseRing] Qbar :=
    { e with commutes' := RingHom.congr_fun <|
        Submission.Lib.AbelSumDetection.baseHom_ext (e.comp (algebraMap BaseRing (chartAlgebra p))) constants }
  exact (Submission.Obl.Mazur__prime_chart_smooth_at_cusps.eq_infinity_or_zero_of_parameter_zero p v he).imp
    (congrArg AlgHom.toRingHom) (congrArg AlgHom.toRingHom)
variable {C : Over (Spec (.of ℚ))} [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] (i : (Over.pullback genericInclusion).obj (chart p) ⟶ C) [IsOpenImmersion i.left]
private local instance : IsIntegral (geometricCurve C) :=
  pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
/-- On every smooth proper completion, j is regular at each geometric point
other than the two specified rational cusps. -/
theorem j_regular_away (x : Points C)
    (hi : x ≠ cuspPoint i (infinity p)) (hz : x ≠ cuspPoint i (zeroCusp p)) :
    (chartFunctionOnModel Qbar i (sourceParameter p))⁻¹ ∈
      (algebraMap ((geometricCurve C).presheaf.stalk (divisorPoint x)) (geometricCurve C).functionField).range := by
  by_contra hj
  let w := pullback.lift x.left (𝟙 _) (x.w.trans (Category.id_comp _).symm)
  obtain ⟨v, hv, ht⟩ := Submission.Lib.PrimeCuspPole.character_of_pole Qbar i w hj
  exact (cusp_of_evaluation i classify_character x v hv ht).elim hi hz
open Submission.Lib.CuspidalTorsion Submission.Lib.PrimeLevelModularUnit
/-- The divisor of Δ(pτ)/Δ(τ) on the geometric completion. -/
theorem fieldUnit_divisor (x : Points C) :
    (geometricCurve C).ord (chartFunctionOnModel Qbar i (fieldUnit p)) (divisorPoint x) =
      (p - 1 : ℕ) * (cuspDifference p i).val x := by
  let s := geometricStructure C
  have : SmoothOfRelativeDimension 1 s := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd _ _))
  let c := ((p : ℚ)^12)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p)))
  obtain ⟨h₁, h₂⟩ := Submission.Lib.GeometricCuspOrders.cusp_unit_orders i (fieldUnit p) c hc
    (unit_integral_expansion p).symm (fricke_unit_expansion p)
  apply orders_of_support i (fun a ↦ (geometricCurve C).ord (chartFunctionOnModel Qbar i (fieldUnit p)) (divisorPoint a))
    h₁ h₂ _ x
  intro a h
  by_contra! ha
  let y := divisorPoint a
  have := Submission.Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve s y
  let q : ℚ →+* (geometricCurve C).presheaf.stalk y :=
    (Spec.preimage ((geometricCurve C).fromSpecStalk y ≫ s ≫ geometricPoint ℚ)).hom
  exact h (model_unit_order_zero Qbar i y q (j_regular_away i a ha.1 ha.2))
end
end Submission.Obl.Mazur__prime_cusp_difference_multiple_principal
