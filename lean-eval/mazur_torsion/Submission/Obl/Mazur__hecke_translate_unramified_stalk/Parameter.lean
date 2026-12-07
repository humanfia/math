import Submission.Lib.CuspParameter
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Section
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Normalization
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open Submission.Lib.ModularCuspChart Submission.Lib.CuspParameter Submission.Lib.CuspTangent
open Submission.Lib.PrimeChartNormalization
open Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Polynomial IsLocalRing
open scoped Submission.Lib.PrimeChartNormalization Submission.Lib.CuspTangent
/-- At the cusp the equation for the second coordinate has simple root 1.
Its derivative is a unit in the cusp stalk and clears normalization denominators. -/
theorem parameter_unramified (p : ℕ) [Fact p.Prime] : (lineGerm p).FormallyUnramified := by
  let t : reciprocalLine := ⟨invJ, Algebra.subset_adjoin rfl⟩
  let z := cuspCoordinate p
  let F := cuspEquation p t
  let c := PowerSeries.constantCoeff.comp (chartAlgebra p).val.toRingHom
  let L := functionField p
  let K := FractionRing reciprocalLine
  have hF : aeval z F = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cuspEquation]
    exact cuspCoordinate_root p
  have hc : c (aeval z F.derivative) = (cuspEquation p (0 : BaseRing)).derivative.eval 1 := by
    rw [aeval_def, hom_eval₂, eval₂_eq_eval_map, ← derivative_map, map_cuspEquation]
    change (cuspEquation p (PowerSeries.constantCoeff invJ)).derivative.eval
      (PowerSeries.constantCoeff (cuspCoordinate p : PowerSeries BaseRing)) = _
    rw [cuspCoordinate_const, invJ_const]
  have hunit : IsUnit (c (aeval z F.derivative)) := hc ▸
    cuspEquation_derivative_unit p (Ideal.zero_mem _) (map_one _)
  apply lineGerm_formallyUnramified_of_coordinate p z F hF
  · apply IsLocalization.map_units (cuspStalk p) (⟨aeval z F.derivative, ?_⟩ :
      (cuspPoint p).asIdeal.primeCompl)
    exact fun hm => (mem_maximalIdeal _).mp hm hunit
  · have := chart_isIntegralClosure p
    have := functionField_finite p
    have : CharZero reciprocalLine :=
      (PowerSeries.constantCoeff.comp reciprocalLine.val.toRingHom).charZero
    have : CharZero K := IsFractionRing.charZero reciprocalLine
    have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have : IsIntegrallyClosed reciprocalLine :=
      IsIntegrallyClosed.of_equiv reciprocalLineEquiv.toRingEquiv
    have hgen := coordinate_generates p z (cuspCoordinate_mul p) (by
      intro h
      have := congrArg PowerSeries.constantCoeff h
      simp [z, cuspCoordinate_const] at this)
    intro b
    apply derivative_mul_mem_adjoin hgen
    · exact (IsIntegralClosure.isIntegral reciprocalLine L z).algebraMap
    · exact (IsIntegralClosure.isIntegral reciprocalLine L b).algebraMap
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
