-- Adapted from o093/x0210 and x0211 at 76d217c.
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ThreeParameter
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ModularFiniteJ
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.LegendreEmbedding
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
import Submission.Lib.LegendreCover.LegendreFibers
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ThreeParameter
open Polynomial
open Submission.Lib.LegendreCover (tFieldMap tFieldMap_injective tFieldMap_fractionRing)
open Submission.Obl.Mazur__normalized_finite_j_open_smooth (complex_embedding_of_ratFunc)
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
open scoped Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
noncomputable section
variable (R : Type) [CommRing R] [IsDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
def chartToField : Chart R →+* RatFunc ℚ :=
  IsLocalization.Away.lift (denominator R) (isUnit_iff_ne_zero.mpr <|
    (map_ne_zero_iff _ (tFieldMap_injective R)).mpr (denominator_ne R))
theorem chartToField_parameter (p : R[X]) : chartToField R (parameterMap R p) = tFieldMap R p :=
  IsLocalization.Away.lift_eq _ _ _
theorem chartToField_t : chartToField R (t R) = RatFunc.X := by
  rw [t, chartToField_parameter]
  change algebraMap ℚ[X] (RatFunc ℚ) (X.map (algebraMap R ℚ)) = _
  rw [Polynomial.map_X, RatFunc.algebraMap_X]
theorem chart_fractionRing :
    letI := (chartToField R).toAlgebra
    IsFractionRing (Chart R) (RatFunc ℚ) := by
  let := (tFieldMap R).toAlgebra
  let := (chartToField R).toAlgebra
  have : IsFractionRing R[X] (RatFunc ℚ) := tFieldMap_fractionRing R
  have : IsScalarTower R[X] (Chart R) (RatFunc ℚ) := .of_algebraMap_eq fun p ↦
    (chartToField_parameter R p).symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (denominator R)) _ _
/-- A constant j would force the rational-function parameter to satisfy a monic equation
over the rational numbers. -/
theorem j_transcendental : Transcendental ℚ (chartToField R (curve R).j) := by
  have hAlg : (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) = RatFunc.instAlgebraOfPolynomial ℚ ℚ :=
    Subsingleton.elim _ _
  rw [curve_j, hAlg]
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨a, ha⟩
  have h := congrArg (chartToField R) (j_mul_delta R)
  simp only [delta_eq, map_mul, map_sub, map_pow, map_ofNat, chartToField_t, ha] at h
  apply RatFunc.transcendental_X (K := ℚ)
  refine ⟨equation a, (equation_monic a).ne_zero, ?_⟩
  simp only [equation, map_sub, map_mul, map_pow, map_ofNat, aeval_X, aeval_C, RatFunc.algebraMap_eq_C]
  exact sub_eq_zero.mpr h.symm
/-- The three-parameter equation gives smoothness over every rational DVR with 3
and the level invertible. -/
theorem finite_j_smooth [IsDiscreteValuationRing R] [PerfectField (IsLocalRing.ResidueField R)]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : R)) (h3 : IsUnit (3 : R)) :
    (ModularFiniteJ.structureMap R p).Smooth := by
  let := (chartToField R).toAlgebra
  have := chart_domain R
  have := chart_normal R
  have := chart_fractionRing R
  obtain ⟨c⟩ := complex_embedding_of_ratFunc (K := RatFunc ℚ)
  have hfin : (eval₂RingHom (algebraMap R (Chart R)) (curve R).j).Finite := by
    rw [curve_j]
    exact jLineMap_finite R h3
  exact ModularFiniteJ.smooth_of_parameter R p (Chart R) (RatFunc ℚ)
    (by simpa only [map_natCast] using hp.map (algebraMap R (Chart R))) (curve R) c
    (j_transcendental R) hfin (chart_fiber_dedekind R)
theorem finite_j_smooth_away_three (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hrp : r ≠ p)
    (hr3 : r ≠ 3) : (ModularFiniteJ.structureMap (O r) p).Smooth := by
  apply finite_j_smooth
  · have hp := (Fact.out : p.Prime)
    simpa only [Int.cast_natCast] using unit_away r (d := (p : ℤ))
      (by exact_mod_cast hp.ne_zero) (by simpa [hp] using hrp)
  · exact_mod_cast unit_away r (d := 3) (by decide) (by simpa [show Nat.Prime 3 by decide] using hr3)
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ThreeParameter
