import Submission.SieveShiftedBinaryPatterns

open scoped BigOperators

namespace Submission.SieveShiftedBinaryMixture

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCellAssembly
open Submission.SieveCellLattice
open Submission.SieveCellPeriodicity
open Submission.SieveExpansion
open Submission.SieveFixedPatternLocal
open Submission.SieveShiftedBinaryPatterns
open Submission.SieveShiftedFamilyLocal
open Submission.SieveWrapCells
open Submission.SieveWrapDecomposition

noncomputable def shiftedFixedPatternMixtureDensity
    {terms : ℕ} (level ambient wModulus residue : ℕ) (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  if hAssignment : assignment ∈ divisorAssignments level terms then
    ∑ pattern ∈ shiftedWrapPatternSupport terms,
      (((affineWrapCell hAmbient (shiftedFamily shifts) pattern).card : ℝ) /
        (ambient : ℝ)) *
        fixedPatternLocalDensity wModulus residue ambient (shiftedFamily shifts)
          pattern assignment hAssignment
  else 0

lemma shiftedFixedPatternMixtureDensity_eq
    {terms level ambient wModulus residue : ℕ} (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level terms) :
    shiftedFixedPatternMixtureDensity level ambient wModulus residue hAmbient
        shifts assignment =
      ∑ pattern ∈ shiftedWrapPatternSupport terms,
        (((affineWrapCell hAmbient (shiftedFamily shifts) pattern).card : ℝ) /
          (ambient : ℝ)) *
          fixedPatternLocalDensity wModulus residue ambient (shiftedFamily shifts)
            pattern assignment hAssignment := by
  rw [shiftedFixedPatternMixtureDensity, dif_pos hAssignment]

theorem sum_eq_sum_shiftedWrapCells
    {terms ambient : ℕ} (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient)
    (function : (Fin 1 → ZMod ambient) → ℝ) :
    (∑ point ∈ ambientConfigurations hAmbient, function point) =
      ∑ pattern ∈ shiftedWrapPatternSupport terms,
        ∑ point ∈ affineWrapCell hAmbient (shiftedFamily shifts) pattern,
          function point := by
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  symm
  calc
    (∑ pattern ∈ shiftedWrapPatternSupport terms,
        ∑ point ∈ affineWrapCell hAmbient (shiftedFamily shifts) pattern,
          function point) =
      ∑ pattern ∈ shiftedWrapPatternSupport terms,
        ∑ point, if affineWrapPattern (shiftedFamily shifts) point = pattern then
          function point else 0 := by
        apply Finset.sum_congr rfl
        intro pattern hPattern
        rw [show affineWrapCell hAmbient (shiftedFamily shifts) pattern =
            Finset.univ.filter fun point =>
              affineWrapPattern (shiftedFamily shifts) point = pattern by
          simp [affineWrapCell]]
        exact Finset.sum_filter _ _
    _ = ∑ point, ∑ pattern ∈ shiftedWrapPatternSupport terms,
        if affineWrapPattern (shiftedFamily shifts) point = pattern then
          function point else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ point ∈ ambientConfigurations hAmbient, function point := by
      change (∑ point, ∑ pattern ∈ shiftedWrapPatternSupport terms,
        if affineWrapPattern (shiftedFamily shifts) point = pattern then
          function point else 0) = ∑ point, function point
      apply Finset.sum_congr rfl
      intro point hPoint
      rw [Finset.sum_ite_eq]
      simp [shiftedWrapPattern_mem_support hAmbient shifts point]

theorem sieveConfigurationDensity_eq_shiftedWrapCellSum
    {terms ambient wModulus residue : ℕ} (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) (assignment : Fin terms → ℕ × ℕ) :
    sieveConfigurationDensity hAmbient wModulus residue (shiftedFamily shifts)
        assignment =
      ∑ pattern ∈ shiftedWrapPatternSupport terms,
        (∑ point ∈ affineWrapCell hAmbient (shiftedFamily shifts) pattern,
          intAssignmentIndicator assignment
            (shiftedRepresentativeFormValue wModulus residue
              (shiftedFamily shifts) pattern point)) / ambient := by
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  rw [configurationAverage_eq_sum_div]
  rw [sum_eq_sum_shiftedWrapCells hAmbient shifts]
  rw [← Finset.sum_div]
  simp only [pow_one]
  apply congrArg (fun value : ℝ => value / ambient)
  apply Finset.sum_congr rfl
  intro pattern hPattern
  exact assignmentIndicator_cell_sum_eq_shifted hAmbient wModulus residue
    (shiftedFamily shifts) assignment pattern

theorem sieveConfigurationDensity_shiftedFixedPatternMixture_error
    {terms level ambient wModulus residue : ℕ} (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level terms) :
    |sieveConfigurationDensity hAmbient wModulus residue (shiftedFamily shifts)
        assignment -
      shiftedFixedPatternMixtureDensity level ambient wModulus residue hAmbient
        shifts assignment| ≤
      2 ^ terms * (2 * assignmentLcm assignment / ambient : ℝ) := by
  rw [sieveConfigurationDensity_eq_shiftedWrapCellSum hAmbient shifts assignment]
  rw [shiftedFixedPatternMixtureDensity_eq hAmbient shifts assignment hAssignment]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ pattern ∈ shiftedWrapPatternSupport terms,
        ((∑ point ∈ affineWrapCell hAmbient (shiftedFamily shifts) pattern,
            intAssignmentIndicator assignment
              (shiftedRepresentativeFormValue wModulus residue
                (shiftedFamily shifts) pattern point)) / ambient -
          (affineWrapCell hAmbient (shiftedFamily shifts) pattern).card / ambient *
            fixedPatternLocalDensity wModulus residue ambient
              (shiftedFamily shifts) pattern assignment hAssignment)| ≤
      ∑ pattern ∈ shiftedWrapPatternSupport terms,
        |((∑ point ∈ affineWrapCell hAmbient (shiftedFamily shifts) pattern,
            intAssignmentIndicator assignment
              (shiftedRepresentativeFormValue wModulus residue
                (shiftedFamily shifts) pattern point)) / ambient -
          (affineWrapCell hAmbient (shiftedFamily shifts) pattern).card / ambient *
            fixedPatternLocalDensity wModulus residue ambient
              (shiftedFamily shifts) pattern assignment hAssignment)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _pattern ∈ shiftedWrapPatternSupport terms,
        (2 * assignmentLcm assignment / ambient : ℝ) := by
      apply Finset.sum_le_sum
      intro pattern hPattern
      simpa only [pow_one, Nat.cast_one, mul_one] using
        (fixedPattern_wrapCell_density_error hAmbient wModulus residue
          (shiftedFamily shifts) pattern assignment hAssignment)
    _ = 2 ^ terms * (2 * assignmentLcm assignment / ambient : ℝ) := by
      simp [shiftedWrapPatternSupport_card]

end Submission.SieveShiftedBinaryMixture
