-- Adapted from o093/x0210 and x0211 at 76d217c.
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ThreeParameterSmooth
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.FiniteJNormal
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.FiniteJAway
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
open scoped Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
open scoped Submission.Lib.PrimeLevelModularUnit
/-- The integral closure of the finite j-line in the marked modular field is smooth
over the localization of the integers at every prime different from the level. -/
theorem smooth (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hrp : r ≠ p) :
    letI := (LocalizedOrder.structureRingHom (O r) (sourceParameter p)⁻¹).toAlgebra
    Algebra.Smooth (O r) (LocalizedOrder.ord (O r) (sourceParameter p)⁻¹) := by
  by_cases h : r = 2
  · exact ThreeParameter.finite_j_smooth_away_three p r hrp (by omega)
  · exact FiniteJNormal.smooth_at_odd p r hrp h
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.FiniteJAway
