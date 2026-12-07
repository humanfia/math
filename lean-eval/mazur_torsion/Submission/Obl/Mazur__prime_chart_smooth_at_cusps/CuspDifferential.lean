import Submission.Lib.CuspParameter
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Section
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Normalization
namespace Submission.Obl.Mazur__prime_chart_smooth_at_cusps
open Polynomial IsLocalRing CategoryTheory
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.CuspTangent Submission.Obl.Mazur__x0_section_reducing_to_infinity
noncomputable section
private abbrev lineParameter : reciprocalLine := ⟨invJ, Algebra.subset_adjoin rfl⟩
private theorem coordinate_equation (p : ℕ) [Fact p.Prime] :
    aeval (cuspCoordinate p) (cuspEquation p lineParameter) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, map_cuspEquation]
  exact cuspCoordinate_root p
private theorem coordinate_simple (p : ℕ) [Fact p.Prime] :
    IsUnit (algebraMap (chartAlgebra p) (cuspStalk p)
      (aeval (cuspCoordinate p) (cuspEquation p lineParameter).derivative)) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [cusp_residue_germ]
  apply IsUnit.ne_zero
  apply IsUnit.map
  let c := PowerSeries.constantCoeff.comp (chartAlgebra p).val.toRingHom
  change IsUnit (c (aeval (cuspCoordinate p) (cuspEquation p lineParameter).derivative))
  rw [aeval_def, hom_eval₂, eval₂_eq_eval_map, ← derivative_map, map_cuspEquation]
  change IsUnit ((cuspEquation p (PowerSeries.constantCoeff invJ)).derivative.eval
      (PowerSeries.constantCoeff (cuspCoordinate p : PowerSeries BaseRing)))
  rw [invJ_const, cuspCoordinate_const]
  exact cuspEquation_derivative_unit p (Ideal.zero_mem _) (map_one _)
/-- A monic equation for the integral cusp coordinate whose derivative is a
unit in the special stalk and clears denominators of the normalization. -/
theorem cusp_minpoly_presentation (p : ℕ) [Fact p.Prime] :
    let z := cuspCoordinate p
    ∃ Q : reciprocalLine[X], Q.Monic ∧ aeval z Q = 0 ∧
      (∀ P : reciprocalLine[X], aeval z P = 0 → Q ∣ P) ∧
      IsUnit (algebraMap (chartAlgebra p) (cuspStalk p) (aeval z Q.derivative)) ∧
      ∀ b : chartAlgebra p, ∃ P : reciprocalLine[X], aeval z P = aeval z Q.derivative * b := by
  let K := FractionRing reciprocalLine
  let L := functionField p
  have := chart_isIntegralClosure p
  have := baseRing_isDiscreteValuationRing
  have : IsIntegrallyClosed reciprocalLine := IsIntegrallyClosed.of_equiv reciprocalLineEquiv.toRingEquiv
  have : CharZero reciprocalLine := (PowerSeries.constantCoeff.comp reciprocalLine.val.toRingHom).charZero
  have : CharZero K := IsFractionRing.charZero reciprocalLine
  have := functionField_finite p
  have := Algebra.IsAlgebraic.of_finite K L
  have := Algebra.IsAlgebraic.isSeparable_of_perfectField (K := K) (L := L)
  let i := IsScalarTower.toAlgHom reciprocalLine (chartAlgebra p) L
  let z := cuspCoordinate p
  have hz : (z : PowerSeries BaseRing) ≠ 0 := by
    intro h
    exact one_ne_zero ((cuspCoordinate_const p).symm.trans
      ((congrArg PowerSeries.constantCoeff h).trans (map_zero _)))
  have hgen := Lib.CuspParameter.coordinate_generates p z (cuspCoordinate_mul p) hz
  let Q := minpoly reciprocalLine (i z)
  let F := cuspEquation p lineParameter
  have hzint := (IsIntegralClosure.isIntegral reciprocalLine L z).map i
  have : Module.IsTorsionFree reciprocalLine L := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq reciprocalLine K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective reciprocalLine K))
  have hinj := IsIntegralClosure.algebraMap_injective (chartAlgebra p) reciprocalLine L
  have hzero : aeval z Q = 0 := hinj <| show i (aeval z Q) = i 0 by
    rw [← aeval_algHom_apply, map_zero]
    exact minpoly.aeval ..
  have hdiv (P : reciprocalLine[X]) (hP : aeval z P = 0) : Q ∣ P :=
    minpoly.isIntegrallyClosed_dvd hzint (by rw [aeval_algHom_apply i, hP, map_zero])
  obtain ⟨H, hH⟩ := hdiv F (coordinate_equation p)
  refine ⟨Q, minpoly.monic hzint, hzero, hdiv, ?_, ?_⟩
  · let g := algebraMap (chartAlgebra p) (cuspStalk p)
    apply isUnit_of_mul_isUnit_left (y := g (aeval z H))
    have hu : IsUnit (g (aeval z F.derivative)) := coordinate_simple p
    simpa only [hH, derivative_mul, map_add, map_mul, hzero, map_zero, zero_mul, add_zero] using hu
  · intro b
    have hm := derivative_mul_mem_adjoin (K := K) hgen hzint
      ((IsIntegralClosure.isIntegral reciprocalLine L b).map i)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
    obtain ⟨P, hP⟩ := hm
    refine ⟨P, hinj <| show i (aeval z P) = i (aeval z Q.derivative * b) by
      rw [map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply]
      exact hP⟩
/-- The reciprocal-j morphism is formally unramified at the special width-one cusp. -/
theorem lineGerm_formallyUnramified (p : ℕ) [Fact p.Prime] : (lineGerm p).FormallyUnramified := by
  obtain ⟨Q, _, hzero, _, hu, hden⟩ := cusp_minpoly_presentation p
  let := (lineGerm p).toAlgebra
  have : IsScalarTower reciprocalLine (chartAlgebra p) (cuspStalk p) := IsScalarTower.of_algebraMap_eq' rfl
  exact Lib.CuspParameter.formallyUnramified_of_denominator (cuspPoint p).asIdeal.primeCompl
    (cuspCoordinate p) Q Q.derivative hzero hu hu hden
end
end Submission.Obl.Mazur__prime_chart_smooth_at_cusps
