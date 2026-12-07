import Submission.SieveCoefficientBounds

open scoped BigOperators

namespace Submission.SieveCellPeriodicity

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCanonical
open Submission.SieveExpansion
open Submission.SieveLocal
open Submission.SievePrimewise
open Submission.SieveWrapDecomposition

def shiftedCoordinateFormValue
    {arity forms : ℕ} (wModulus residue ambient : ℕ)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ)
    (coordinates : Fin arity → ℕ) (index : Fin forms) : ℤ :=
  wModulus * (family index).evalInt (fun coordinate => coordinates coordinate) + residue -
    wModulus * ambient * pattern index

lemma shiftedRepresentativeFormValue_eq_coordinateValue
    {arity forms ambient : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ)
    (point : Fin arity → ZMod ambient) (index : Fin forms) :
    shiftedRepresentativeFormValue wModulus residue family pattern point index =
      shiftedCoordinateFormValue wModulus residue ambient family pattern
        (fun coordinate => (point coordinate).val) index := by
  rfl

lemma intDivisibilityIndicator_eq_of_modEq
    {divisor : ℕ} {first second : ℤ}
    (hValues : first ≡ second [ZMOD divisor]) :
    intDivisibilityIndicator divisor first =
      intDivisibilityIndicator divisor second := by
  unfold intDivisibilityIndicator
  congr 1
  apply propext
  rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  constructor
  · exact fun hFirst => hValues.symm.trans hFirst
  · exact fun hSecond => hValues.trans hSecond

lemma intAssignmentIndicator_eq_of_modEq
    {forms : ℕ} (assignment : Fin forms → ℕ × ℕ)
    {first second : Fin forms → ℤ}
    (hValues : ∀ index, first index ≡ second index [ZMOD assignmentLcm assignment]) :
    intAssignmentIndicator assignment first =
      intAssignmentIndicator assignment second := by
  unfold intAssignmentIndicator intDivisorPairIndicator
  apply Finset.prod_congr rfl
  intro index hIndex
  have hFirstDivisor : ((assignment index).1 : ℤ) ∣ assignmentLcm assignment := by
    exact_mod_cast assignment_first_dvd_lcm assignment index
  have hSecondDivisor : ((assignment index).2 : ℤ) ∣ assignmentLcm assignment := by
    exact_mod_cast assignment_second_dvd_lcm assignment index
  rw [intDivisibilityIndicator_eq_of_modEq
      ((hValues index).of_dvd hFirstDivisor),
    intDivisibilityIndicator_eq_of_modEq
      ((hValues index).of_dvd hSecondDivisor)]

lemma evalInt_modEq_of_coordinatewise
    {arity modulus : ℕ} (form : AffineForm arity)
    (first second : Fin arity → ℕ)
    (hCoordinates : ∀ coordinate,
      (first coordinate : ℤ) ≡ second coordinate [ZMOD modulus]) :
    form.evalInt (fun coordinate => first coordinate) ≡
      form.evalInt (fun coordinate => second coordinate) [ZMOD modulus] := by
  unfold AffineForm.evalInt
  apply Int.ModEq.add Int.ModEq.rfl
  apply Int.ModEq.sum
  intro coordinate hCoordinate
  exact (hCoordinates coordinate).mul_left (form.coefficient coordinate)

lemma shiftedCoordinateFormValue_modEq
    {arity forms modulus : ℕ} (wModulus residue ambient : ℕ)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ)
    (first second : Fin arity → ℕ)
    (hCoordinates : ∀ coordinate,
      (first coordinate : ℤ) ≡ second coordinate [ZMOD modulus])
    (index : Fin forms) :
    shiftedCoordinateFormValue wModulus residue ambient family pattern first index ≡
      shiftedCoordinateFormValue wModulus residue ambient family pattern second index
        [ZMOD modulus] := by
  unfold shiftedCoordinateFormValue
  apply Int.ModEq.sub
  · apply Int.ModEq.add
    · exact (evalInt_modEq_of_coordinatewise (family index) first second
        hCoordinates).mul_left wModulus
    · exact Int.ModEq.rfl
  · exact Int.ModEq.rfl

def reduceCoordinates {arity : ℕ} (modulus : ℕ) (coordinates : Fin arity → ℕ) :
    Fin arity → ℕ :=
  fun coordinate => ((coordinates coordinate : ZMod modulus).val)

lemma coordinate_modEq_reduceCoordinates
    {arity modulus : ℕ} (hModulus : 0 < modulus)
    (coordinates : Fin arity → ℕ) (coordinate : Fin arity) :
    (coordinates coordinate : ℤ) ≡
      (reduceCoordinates modulus coordinates coordinate : ℤ) [ZMOD modulus] := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  rw [Int.natCast_modEq_iff]
  apply (ZMod.natCast_eq_natCast_iff _ _ modulus).mp
  exact (ZMod.natCast_zmod_val (coordinates coordinate : ZMod modulus)).symm

theorem intAssignmentIndicator_reduceCoordinates
    {arity forms level : ℕ}
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms)
    (wModulus residue ambient : ℕ)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ)
    (coordinates : Fin arity → ℕ) :
    intAssignmentIndicator assignment
        (shiftedCoordinateFormValue wModulus residue ambient family pattern coordinates) =
      intAssignmentIndicator assignment
        (shiftedCoordinateFormValue wModulus residue ambient family pattern
          (reduceCoordinates (assignmentLcm assignment) coordinates)) := by
  apply intAssignmentIndicator_eq_of_modEq
  intro index
  apply shiftedCoordinateFormValue_modEq
  exact coordinate_modEq_reduceCoordinates (assignmentLcm_pos hAssignment) coordinates

lemma intDivisibilityIndicator_nonnegative (divisor : ℕ) (value : ℤ) :
    0 ≤ intDivisibilityIndicator divisor value := by
  unfold intDivisibilityIndicator
  split <;> norm_num

lemma intDivisibilityIndicator_le_one (divisor : ℕ) (value : ℤ) :
    intDivisibilityIndicator divisor value ≤ 1 := by
  unfold intDivisibilityIndicator
  split <;> norm_num

lemma intDivisorPairIndicator_nonnegative (pair : ℕ × ℕ) (value : ℤ) :
    0 ≤ intDivisorPairIndicator pair value := by
  exact mul_nonneg (intDivisibilityIndicator_nonnegative _ _)
    (intDivisibilityIndicator_nonnegative _ _)

lemma intDivisorPairIndicator_le_one (pair : ℕ × ℕ) (value : ℤ) :
    intDivisorPairIndicator pair value ≤ 1 := by
  exact mul_le_one₀ (intDivisibilityIndicator_le_one _ _)
    (intDivisibilityIndicator_nonnegative _ _)
    (intDivisibilityIndicator_le_one _ _)

lemma intAssignmentIndicator_nonnegative
    {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) (values : Fin forms → ℤ) :
    0 ≤ intAssignmentIndicator assignment values := by
  unfold intAssignmentIndicator
  exact Finset.prod_nonneg fun index hIndex =>
    intDivisorPairIndicator_nonnegative (assignment index) (values index)

lemma intAssignmentIndicator_le_one
    {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) (values : Fin forms → ℤ) :
    intAssignmentIndicator assignment values ≤ 1 := by
  unfold intAssignmentIndicator
  exact Finset.prod_le_one₀ (fun index hIndex =>
    intDivisorPairIndicator_nonnegative (assignment index) (values index))
    (fun index hIndex =>
      intDivisorPairIndicator_le_one (assignment index) (values index))

noncomputable def fixedPatternLocalDensity
    {arity forms level : ℕ} (wModulus residue ambient : ℕ)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) : ℝ :=
  configurationAverage (assignmentLcm_pos hAssignment) fun point =>
    intAssignmentIndicator assignment
      (shiftedCoordinateFormValue wModulus residue ambient family pattern
        (fun coordinate => (point coordinate).val))

theorem fixedPattern_fullBox_density_error
    {arity forms level ambient : ℕ} (hAmbient : 0 < ambient)
    (wModulus residue : ℕ) (family : Fin forms → AffineForm arity)
    (pattern : Fin forms → ℤ) (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    |configurationAverage hAmbient (fun point =>
          intAssignmentIndicator assignment
            (shiftedRepresentativeFormValue wModulus residue family pattern point)) -
        fixedPatternLocalDensity wModulus residue ambient family pattern assignment
          hAssignment| ≤
      arity * assignmentLcm assignment / ambient := by
  let localFunction : (Fin arity → ZMod (assignmentLcm assignment)) → ℝ :=
    fun point => intAssignmentIndicator assignment
      (shiftedCoordinateFormValue wModulus residue ambient family pattern
        (fun coordinate => (point coordinate).val))
  have hPointwise (point : Fin arity → ZMod ambient) :
      intAssignmentIndicator assignment
          (shiftedRepresentativeFormValue wModulus residue family pattern point) =
        localFunction (fun coordinate =>
          ((point coordinate).val : ZMod (assignmentLcm assignment))) := by
    rw [show shiftedRepresentativeFormValue wModulus residue family pattern point =
        shiftedCoordinateFormValue wModulus residue ambient family pattern
          (fun coordinate => (point coordinate).val) from rfl]
    exact intAssignmentIndicator_reduceCoordinates assignment hAssignment wModulus residue
      ambient family pattern (fun coordinate => (point coordinate).val)
  simp_rw [hPointwise]
  exact configurationAverage_canonicalReduction_error hAmbient
    (assignmentLcm_pos hAssignment) localFunction
    (fun point => intAssignmentIndicator_nonnegative _ _)
    (fun point => intAssignmentIndicator_le_one _ _)

end Submission.SieveCellPeriodicity
