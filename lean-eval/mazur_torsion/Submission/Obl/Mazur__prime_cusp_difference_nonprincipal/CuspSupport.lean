import Submission.Lib.CuspDivisorFiber
import Submission.Lib.PrimeCuspPole
import Submission.Obl.Mazur__prime_chart_smooth_at_cusps.CuspFiber
namespace Submission.Obl.Mazur__prime_cusp_difference_nonprincipal
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.CuspidalDivisorCriterion
open Submission.Lib.GeometricDivisors Submission.Lib.CuspDivisorFiber
noncomputable section
variable {p : ℕ} [Fact p.Prime]
private theorem chart_characters (e : chartAlgebra p →+* Qbar) (ht : e (parameter p) = 0) :
    e = constants.comp (infChar p) ∨ e = constants.comp (zeroCuspChar p).toRingHom := by
  let := constants.toAlgebra
  let ev : chartAlgebra p →ₐ[BaseRing] Qbar := {
    e with commutes' := fun r =>
      (map_baseRat (e.comp (algebraMap BaseRing (chartAlgebra p))) r).trans (map_baseRat constants r).symm }
  rcases Mazur__prime_chart_smooth_at_cusps.eq_infinity_or_zero_of_parameter_zero p ev ht with h | h
  · exact Or.inl (congrArg AlgHom.toRingHom h)
  · exact Or.inr (congrArg AlgHom.toRingHom h)
variable {C : Over (Spec (.of ℚ))} [GeometricallyIntegral C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
private local instance : IsIntegral (geometricCurve C) := pullback_of_geometrically
  (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
/-- Away from the two cusps in the divisor, the source j-invariant belongs
to the local ring of the geometric curve. -/
theorem j_regular_away (i : (Over.pullback genericInclusion).obj (chart p) ⟶ C)
    [IsOpenImmersion i.left] (x : Points C) (hinf : x ≠ cuspPoint i (infinity p))
    (h₀ : x ≠ cuspPoint i (zeroCusp p)) :
    (chartFunctionOnModel Qbar i (sourceParameter p))⁻¹ ∈
      (algebraMap ((geometricCurve C).presheaf.stalk (divisorPoint x)) (geometricCurve C).functionField).range := by
  classical
  by_contra hj
  let w := pullback.lift x.left (𝟙 _) (x.w.trans (Category.id_comp _).symm)
  obtain ⟨v, hv, ht⟩ := Submission.Lib.PrimeCuspPole.character_of_pole Qbar i w hj
  exact (cusp_of_evaluation i chart_characters x v hv ht).elim hinf h₀
end
end Submission.Obl.Mazur__prime_cusp_difference_nonprincipal
