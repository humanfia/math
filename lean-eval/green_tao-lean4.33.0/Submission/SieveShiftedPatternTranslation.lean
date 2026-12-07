import Submission.SieveShiftedCoprimeCorrelationZero
import Submission.SievePrimorialLinearForms

open scoped BigOperators

namespace Submission.SieveShiftedPatternTranslation

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveExpansion
open Submission.SieveEffective
open Submission.SieveFixedPatternLocal
open Submission.SieveLocal
open Submission.SieveShiftedFamilyLocal
open Submission.SieveSignedPattern
open Submission.SieveWrap
open Submission.SieveWrapCells

lemma shiftedPatternFamily_evalMod_eq_translatedShifts
    {ambient terms localModulus : ℕ} (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) (pattern : Fin terms → ℤ)
    (cellPoint : Fin 1 → ZMod ambient)
    (hPattern : affineWrapPattern (shiftedFamily shifts) cellPoint = pattern)
    (point : Fin 1 → ZMod localModulus) (index : Fin terms) :
    (shiftedPatternFamily ambient pattern (shiftedFamily shifts) index).evalMod point =
      (shiftedFamily (fun other => cellPoint 0 + shifts other) index).evalMod
        (fun coordinate => point coordinate -
          ((cellPoint 0).val : ZMod localModulus)) := by
  have hRepresentative := affineRepresentativeValue_eq_evalMod_val_add_wrap
    hAmbient (shiftedFamily shifts index) cellPoint
  have hPatternIndex : affineWrapQuotient ambient (shiftedFamily shifts index) cellPoint =
      pattern index := by
    exact congrFun hPattern index
  have hRepresentativeValue :
      affineRepresentativeValue (shiftedFamily shifts index) cellPoint =
        ((shifts index).val : ℤ) + (cellPoint 0).val := by
    simp [affineRepresentativeValue, AffineForm.evalInt, shiftedFamily, shiftedForm]
  have hEvalValue :
      ((shiftedFamily shifts index).evalMod cellPoint).val =
        (cellPoint 0 + shifts index).val := by
    change ((shiftedForm (shifts index)).evalMod cellPoint).val = _
    rw [shiftedForm_evalMod_ambient hAmbient]
  have hConstant :
      (shifts index).val - (ambient : ℤ) * pattern index =
        ((cellPoint 0 + shifts index).val : ℤ) - (cellPoint 0).val := by
    rw [hRepresentativeValue, hEvalValue, hPatternIndex] at hRepresentative
    linarith
  simp only [shiftedPatternFamily, shiftedFamily, shiftedForm, AffineForm.evalMod,
    Fin.sum_univ_one]
  have hConstantMod := congrArg (fun value : ℤ => (value : ZMod localModulus)) hConstant
  rw [hConstantMod]
  push_cast
  ring

theorem assignmentLocalDensity_shiftedPatternFamily_eq_translatedShifts
    {ambient terms level : ℕ} (hAmbient : 0 < ambient)
    (wModulus residue : ℕ) (shifts : Fin terms → ZMod ambient)
    (pattern : Fin terms → ℤ) (cellPoint : Fin 1 → ZMod ambient)
    (hPattern : affineWrapPattern (shiftedFamily shifts) cellPoint = pattern)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level terms) :
    assignmentLocalDensity wModulus residue
        (shiftedPatternFamily ambient pattern (shiftedFamily shifts))
        assignment hAssignment =
      assignmentLocalDensity wModulus residue
        (shiftedFamily (fun index => cellPoint 0 + shifts index))
        assignment hAssignment := by
  unfold assignmentLocalDensity sieveConfigurationDensity simultaneousDivisibilityDensity
  let localModulus := assignmentLcm assignment
  have hLocalModulus : 0 < localModulus := assignmentLcm_pos hAssignment
  let translate : Fin 1 → ZMod localModulus :=
    fun _ => -((cellPoint 0).val : ZMod localModulus)
  have hPointwise : ∀ point : Fin 1 → ZMod localModulus,
      assignmentIndicator assignment
          (wTrickedFormValue wModulus residue
            (shiftedPatternFamily ambient pattern (shiftedFamily shifts)) point) =
        assignmentIndicator assignment
          (wTrickedFormValue wModulus residue
            (shiftedFamily (fun index => cellPoint 0 + shifts index))
              (fun coordinate => point coordinate + translate coordinate)) := by
    intro point
    apply congrArg (assignmentIndicator assignment)
    funext index
    unfold wTrickedFormValue
    congr 2
    apply congrArg ZMod.val
    simpa only [translate, sub_eq_add_neg] using
      shiftedPatternFamily_evalMod_eq_translatedShifts
        hAmbient shifts pattern cellPoint hPattern point index
  calc
    configurationAverage hLocalModulus
        (fun point => assignmentIndicator assignment
          (wTrickedFormValue wModulus residue
            (shiftedPatternFamily ambient pattern (shiftedFamily shifts)) point)) =
      configurationAverage hLocalModulus
        (fun point => assignmentIndicator assignment
          (wTrickedFormValue wModulus residue
            (shiftedFamily (fun index => cellPoint 0 + shifts index))
              (fun coordinate => point coordinate + translate coordinate))) := by
        apply congrArg (configurationAverage hLocalModulus)
        funext point
        exact hPointwise point
    _ = configurationAverage hLocalModulus
        (fun point => assignmentIndicator assignment
          (wTrickedFormValue wModulus residue
            (shiftedFamily (fun index => cellPoint 0 + shifts index)) point)) :=
      configurationAverage_translate hLocalModulus translate
        (fun point : Fin 1 → ZMod localModulus =>
          assignmentIndicator assignment
            (wTrickedFormValue wModulus residue
              (shiftedFamily (fun index => cellPoint 0 + shifts index)) point))

theorem signedAssignmentLocalTerm_shiftedPatternFamily_eq_translatedShifts
    {ambient terms level : ℕ} (hAmbient : 0 < ambient)
    (wModulus residue : ℕ) (shifts : Fin terms → ZMod ambient)
    (pattern : Fin terms → ℤ) (cellPoint : Fin 1 → ZMod ambient)
    (hPattern : affineWrapPattern (shiftedFamily shifts) cellPoint = pattern) :
    signedAssignmentLocalTerm level wModulus residue
        (shiftedPatternFamily ambient pattern (shiftedFamily shifts)) =
      signedAssignmentLocalTerm level wModulus residue
        (shiftedFamily (fun index => cellPoint 0 + shifts index)) := by
  unfold signedAssignmentLocalTerm
  apply Finset.sum_congr rfl
  intro assignment hAssignment
  have hDivisorAssignment := (mem_squarefreeDivisorAssignments.mp hAssignment).1
  rw [totalAssignmentLocalDensity_eq _ assignment hDivisorAssignment,
    totalAssignmentLocalDensity_eq _ assignment hDivisorAssignment,
    assignmentLocalDensity_shiftedPatternFamily_eq_translatedShifts
      hAmbient wModulus residue shifts pattern cellPoint hPattern assignment
        hDivisorAssignment]

lemma translatedShifts_sub
    {ambient terms : ℕ} (base : ZMod ambient)
    (shifts : Fin terms → ZMod ambient) (first second : Fin terms) :
    (base + shifts first) - (base + shifts second) =
      shifts first - shifts second := by
  abel

end Submission.SieveShiftedPatternTranslation
