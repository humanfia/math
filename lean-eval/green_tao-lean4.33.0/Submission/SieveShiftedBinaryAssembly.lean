import Submission.SieveShiftedBinaryMixture

open scoped BigOperators

namespace Submission.SieveShiftedBinaryAssembly

open Finset
open Submission.FiniteAverage
open Submission.SieveCoefficientBounds
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveMajorant
open Submission.SieveShiftedBinaryMixture
open Submission.SieveShiftedFamilyLocal

noncomputable def shiftedSignedFixedPatternMainTerm
    {terms : ℕ} (level ambient wModulus residue : ℕ) (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  ∑ assignment ∈ squarefreeDivisorAssignments level terms,
    assignmentCoefficient level assignment *
      shiftedFixedPatternMixtureDensity level ambient wModulus residue hAmbient
        shifts assignment

theorem shiftedSignedAssignmentSum_fixedPattern_error
    {terms level ambient wModulus residue : ℕ} (hLevel : 2 ≤ level)
    (hAmbient : 0 < ambient) (shifts : Fin terms → ZMod ambient) :
    |(∑ assignment ∈ squarefreeDivisorAssignments level terms,
          assignmentCoefficient level assignment *
            sieveConfigurationDensity hAmbient wModulus residue
              (shiftedFamily shifts) assignment) -
        shiftedSignedFixedPatternMainTerm level ambient wModulus residue hAmbient
          shifts| ≤
      (squarefreeDivisorAssignments level terms).card *
        Real.log level ^ (2 * terms) *
          (2 ^ terms * (2 * level ^ (2 * terms) / ambient)) := by
  unfold shiftedSignedFixedPatternMainTerm
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    |∑ assignment ∈ squarefreeDivisorAssignments level terms,
        assignmentCoefficient level assignment *
          (sieveConfigurationDensity hAmbient wModulus residue
              (shiftedFamily shifts) assignment -
            shiftedFixedPatternMixtureDensity level ambient wModulus residue
              hAmbient shifts assignment)| ≤
      ∑ assignment ∈ squarefreeDivisorAssignments level terms,
        |assignmentCoefficient level assignment *
          (sieveConfigurationDensity hAmbient wModulus residue
              (shiftedFamily shifts) assignment -
            shiftedFixedPatternMixtureDensity level ambient wModulus residue
              hAmbient shifts assignment)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _assignment ∈ squarefreeDivisorAssignments level terms,
        Real.log level ^ (2 * terms) *
          (2 ^ terms * (2 * level ^ (2 * terms) / ambient)) := by
      apply Finset.sum_le_sum
      intro assignment hAssignment
      rw [abs_mul]
      have hDivisorAssignment := (mem_squarefreeDivisorAssignments.mp hAssignment).1
      have hDensityError :=
        sieveConfigurationDensity_shiftedFixedPatternMixture_error
          (wModulus := wModulus) (residue := residue)
          hAmbient shifts assignment hDivisorAssignment
      have hLcm := assignmentLcm_le_level_pow hDivisorAssignment
      calc
        |assignmentCoefficient level assignment| *
            |sieveConfigurationDensity hAmbient wModulus residue
                (shiftedFamily shifts) assignment -
              shiftedFixedPatternMixtureDensity level ambient wModulus residue
                hAmbient shifts assignment| ≤
          Real.log level ^ (2 * terms) *
            (2 ^ terms * (2 * assignmentLcm assignment / ambient)) :=
          mul_le_mul
            (abs_assignmentCoefficient_le_log_pow hLevel hDivisorAssignment)
            hDensityError (abs_nonneg _) (by positivity)
        _ ≤ Real.log level ^ (2 * terms) *
            (2 ^ terms * (2 * level ^ (2 * terms) / ambient)) := by
          gcongr
          exact_mod_cast hLcm
    _ = (squarefreeDivisorAssignments level terms).card *
        Real.log level ^ (2 * terms) *
          (2 ^ terms * (2 * level ^ (2 * terms) / ambient)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

noncomputable def shiftedNormalizedConfigurationLatticeErrorBound
    (cutoff level terms ambient : ℕ) : ℝ :=
  majorantNormalizer (primorial cutoff) level ^ terms *
    ((squarefreeDivisorAssignments level terms).card *
      Real.log level ^ (2 * terms) *
        (2 ^ terms * (2 * level ^ (2 * terms) / ambient)))

theorem normalized_shiftedEnvelopingMajorant_configurationAverage_sub_main_le
    {terms level ambient cutoff residue : ℕ} (hLevel : 3 ≤ level)
    (hAmbient : 0 < ambient) (hResidue : 0 < residue)
    (shifts : Fin terms → ZMod ambient) :
    |configurationAverage hAmbient
          (fun point : Fin 1 → ZMod ambient =>
            ∏ index, envelopingMajorant (primorial cutoff) residue level
              ((shiftedFamily shifts index).evalMod point)) -
        majorantNormalizer (primorial cutoff) level ^ terms *
          shiftedSignedFixedPatternMainTerm level ambient (primorial cutoff)
            residue hAmbient shifts| ≤
      shiftedNormalizedConfigurationLatticeErrorBound cutoff level terms ambient := by
  rw [envelopingMajorant_configurationAverage_eq_squarefreeAssignmentSum
    hAmbient hResidue]
  rw [← mul_sub, abs_mul]
  have hNormalizer : 0 ≤ majorantNormalizer (primorial cutoff) level :=
    Submission.SieveConditionedFactorBound.majorantNormalizer_nonnegative
      hLevel (primorial_pos cutoff)
  rw [abs_of_nonneg (pow_nonneg hNormalizer terms)]
  unfold shiftedNormalizedConfigurationLatticeErrorBound
  exact mul_le_mul_of_nonneg_left
    (shiftedSignedAssignmentSum_fixedPattern_error (by omega) hAmbient shifts)
    (pow_nonneg hNormalizer terms)

end Submission.SieveShiftedBinaryAssembly
