import Submission.SieveCellLattice

open scoped BigOperators

namespace Submission.SieveCellAssembly

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCellLattice
open Submission.SieveCellPeriodicity
open Submission.SieveCoefficientBounds
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveWrapCells
open Submission.SieveWrapDecomposition

lemma configurationAverage_eq_sum_div
    {arity modulus : ℕ} (hModulus : 0 < modulus)
    (function : (Fin arity → ZMod modulus) → ℝ) :
    configurationAverage hModulus function =
      (∑ point ∈ ambientConfigurations hModulus, function point) / modulus ^ arity := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  unfold configurationAverage typeAverage ambientConfigurations
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, div_eq_inv_mul]
  rw [Nat.cast_pow]

noncomputable def fixedPatternMixtureDensity
    {arity forms : ℕ} (level ambient coefficientBound wModulus residue : ℕ)
    (hAmbient : 0 < ambient) (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ) : ℝ :=
  if hAssignment : assignment ∈ divisorAssignments level forms then
    ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
      (((affineWrapCell hAmbient family pattern).card : ℝ) /
        (ambient : ℝ) ^ arity) *
        fixedPatternLocalDensity wModulus residue ambient family pattern assignment
          hAssignment
  else 0

lemma fixedPatternMixtureDensity_eq
    {arity forms level ambient coefficientBound wModulus residue : ℕ}
    (hAmbient : 0 < ambient) (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    fixedPatternMixtureDensity level ambient coefficientBound wModulus residue hAmbient
        family assignment =
      ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        (((affineWrapCell hAmbient family pattern).card : ℝ) /
          (ambient : ℝ) ^ arity) *
          fixedPatternLocalDensity wModulus residue ambient family pattern assignment
            hAssignment := by
  rw [fixedPatternMixtureDensity, dif_pos hAssignment]

theorem sieveConfigurationDensity_eq_wrapCellSum
    {arity forms ambient coefficientBound wModulus residue : ℕ}
    (hAmbient : 0 < ambient) (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family)
    (assignment : Fin forms → ℕ × ℕ) :
    sieveConfigurationDensity hAmbient wModulus residue family assignment =
      ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        (∑ point ∈ affineWrapCell hAmbient family pattern,
          intAssignmentIndicator assignment
            (shiftedRepresentativeFormValue wModulus residue family pattern point)) /
          ambient ^ arity := by
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  rw [configurationAverage_eq_sum_div]
  rw [sum_eq_sum_wrapCells hAmbient family hBounded]
  rw [← Finset.sum_div]
  apply congrArg (fun value : ℝ => value / ambient ^ arity)
  apply Finset.sum_congr rfl
  intro pattern hPattern
  exact assignmentIndicator_cell_sum_eq_shifted hAmbient wModulus residue family
    assignment pattern

theorem sieveConfigurationDensity_fixedPatternMixture_error
    {arity forms level ambient coefficientBound wModulus residue : ℕ}
    (hAmbient : 0 < ambient) (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    |sieveConfigurationDensity hAmbient wModulus residue family assignment -
        fixedPatternMixtureDensity level ambient coefficientBound wModulus residue hAmbient
          family assignment| ≤
      (affineWrapPatternSupport arity forms coefficientBound).card *
        (2 * arity * assignmentLcm assignment / ambient) := by
  rw [sieveConfigurationDensity_eq_wrapCellSum hAmbient family hBounded assignment]
  rw [fixedPatternMixtureDensity_eq hAmbient family assignment hAssignment]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        ((∑ point ∈ affineWrapCell hAmbient family pattern,
          intAssignmentIndicator assignment
            (shiftedRepresentativeFormValue wModulus residue family pattern point)) /
          ambient ^ arity -
        (affineWrapCell hAmbient family pattern).card / ambient ^ arity *
          fixedPatternLocalDensity wModulus residue ambient family pattern assignment
            hAssignment)| ≤
        ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
          |((∑ point ∈ affineWrapCell hAmbient family pattern,
            intAssignmentIndicator assignment
              (shiftedRepresentativeFormValue wModulus residue family pattern point)) /
            ambient ^ arity -
          (affineWrapCell hAmbient family pattern).card / ambient ^ arity *
            fixedPatternLocalDensity wModulus residue ambient family pattern assignment
              hAssignment)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        (2 * arity * assignmentLcm assignment / ambient : ℝ) := by
      apply Finset.sum_le_sum
      intro pattern hPattern
      exact fixedPattern_wrapCell_density_error hAmbient wModulus residue family pattern
        assignment hAssignment
    _ = (affineWrapPatternSupport arity forms coefficientBound).card *
        (2 * arity * assignmentLcm assignment / ambient) := by simp

noncomputable def signedFixedPatternMainTerm
    {arity forms : ℕ} (level ambient coefficientBound wModulus residue : ℕ)
    (hAmbient : 0 < ambient) (family : Fin forms → AffineForm arity) : ℝ :=
  ∑ assignment ∈ squarefreeDivisorAssignments level forms,
    assignmentCoefficient level assignment *
      fixedPatternMixtureDensity level ambient coefficientBound wModulus residue hAmbient
        family assignment

theorem signedAssignmentSum_fixedPattern_error
    {arity forms level ambient coefficientBound wModulus residue : ℕ}
    (hLevel : 2 ≤ level) (hAmbient : 0 < ambient)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family) :
    |(∑ assignment ∈ squarefreeDivisorAssignments level forms,
          assignmentCoefficient level assignment *
            sieveConfigurationDensity hAmbient wModulus residue family assignment) -
        signedFixedPatternMainTerm level ambient coefficientBound wModulus residue hAmbient
          family| ≤
      (squarefreeDivisorAssignments level forms).card *
        Real.log level ^ (2 * forms) *
          ((affineWrapPatternSupport arity forms coefficientBound).card *
            (2 * arity * level ^ (2 * forms) / ambient)) := by
  unfold signedFixedPatternMainTerm
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    |∑ assignment ∈ squarefreeDivisorAssignments level forms,
        assignmentCoefficient level assignment *
          (sieveConfigurationDensity hAmbient wModulus residue family assignment -
            fixedPatternMixtureDensity level ambient coefficientBound wModulus residue
              hAmbient family assignment)| ≤
        ∑ assignment ∈ squarefreeDivisorAssignments level forms,
          |assignmentCoefficient level assignment *
            (sieveConfigurationDensity hAmbient wModulus residue family assignment -
              fixedPatternMixtureDensity level ambient coefficientBound wModulus residue
                hAmbient family assignment)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _assignment ∈ squarefreeDivisorAssignments level forms,
        Real.log level ^ (2 * forms) *
          ((affineWrapPatternSupport arity forms coefficientBound).card *
            (2 * arity * level ^ (2 * forms) / ambient)) := by
      apply Finset.sum_le_sum
      intro assignment hAssignment
      rw [abs_mul]
      have hDivisorAssignment := (mem_squarefreeDivisorAssignments.mp hAssignment).1
      have hDensityError := sieveConfigurationDensity_fixedPatternMixture_error
        (wModulus := wModulus) (residue := residue)
        hAmbient family hBounded assignment hDivisorAssignment
      have hLcm := assignmentLcm_le_level_pow hDivisorAssignment
      have hAmbientReal : (0 : ℝ) < ambient := by positivity
      calc
        |assignmentCoefficient level assignment| *
            |sieveConfigurationDensity hAmbient wModulus residue family assignment -
              fixedPatternMixtureDensity level ambient coefficientBound wModulus residue
                hAmbient family assignment| ≤
            Real.log level ^ (2 * forms) *
              ((affineWrapPatternSupport arity forms coefficientBound).card *
                (2 * arity * assignmentLcm assignment / ambient)) :=
          mul_le_mul
            (abs_assignmentCoefficient_le_log_pow hLevel hDivisorAssignment)
            hDensityError (abs_nonneg _) (by positivity)
        _ ≤ Real.log level ^ (2 * forms) *
              ((affineWrapPatternSupport arity forms coefficientBound).card *
                (2 * arity * level ^ (2 * forms) / ambient)) := by
          gcongr
          exact_mod_cast hLcm
    _ = (squarefreeDivisorAssignments level forms).card *
        Real.log level ^ (2 * forms) *
          ((affineWrapPatternSupport arity forms coefficientBound).card *
            (2 * arity * level ^ (2 * forms) / ambient)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

end Submission.SieveCellAssembly
