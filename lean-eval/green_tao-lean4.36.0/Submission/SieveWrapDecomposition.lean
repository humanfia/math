import Submission.SieveWrapCells

open scoped BigOperators

namespace Submission.SieveWrapDecomposition

open Finset
open Submission.LinearForms
open Submission.SieveExpansion
open Submission.SieveWrap
open Submission.SieveWrapCells

def intDivisibilityIndicator (divisor : ℕ) (value : ℤ) : ℝ :=
  if (divisor : ℤ) ∣ value then 1 else 0

def intDivisorPairIndicator (pair : ℕ × ℕ) (value : ℤ) : ℝ :=
  intDivisibilityIndicator pair.1 value * intDivisibilityIndicator pair.2 value

def intAssignmentIndicator {forms : ℕ} (assignment : Fin forms → ℕ × ℕ)
    (values : Fin forms → ℤ) : ℝ :=
  ∏ index, intDivisorPairIndicator (assignment index) (values index)

def shiftedRepresentativeFormValue
    {arity forms ambient : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ)
    (point : Fin arity → ZMod ambient) (index : Fin forms) : ℤ :=
  wModulus * affineRepresentativeValue (family index) point + residue -
    wModulus * ambient * pattern index

noncomputable def ambientConfigurations {arity ambient : ℕ} (hAmbient : 0 < ambient) :
    Finset (Fin arity → ZMod ambient) := by
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  exact Finset.univ

lemma divisibilityIndicator_eq_intIndicator_shifted
    {arity ambient : ℕ} (hAmbient : 0 < ambient)
    (divisor wModulus residue : ℕ) (form : AffineForm arity)
    (point : Fin arity → ZMod ambient) :
    divisibilityIndicator divisor (wModulus * (form.evalMod point).val + residue) =
      intDivisibilityIndicator divisor
        (wModulus * affineRepresentativeValue form point + residue -
          wModulus * ambient * affineWrapQuotient ambient form point) := by
  unfold divisibilityIndicator intDivisibilityIndicator
  congr 1
  apply propext
  exact dvd_wTricked_evalMod_iff_dvd_shiftedRepresentative hAmbient
    divisor wModulus residue form point

lemma divisorPairIndicator_eq_intIndicator_shifted
    {arity ambient : ℕ} (hAmbient : 0 < ambient)
    (pair : ℕ × ℕ) (wModulus residue : ℕ) (form : AffineForm arity)
    (point : Fin arity → ZMod ambient) :
    divisorPairIndicator pair (wModulus * (form.evalMod point).val + residue) =
      intDivisorPairIndicator pair
        (wModulus * affineRepresentativeValue form point + residue -
          wModulus * ambient * affineWrapQuotient ambient form point) := by
  unfold divisorPairIndicator intDivisorPairIndicator
  rw [divisibilityIndicator_eq_intIndicator_shifted hAmbient,
    divisibilityIndicator_eq_intIndicator_shifted hAmbient]

theorem assignmentIndicator_eq_intIndicator_on_wrapCell
    {arity forms ambient : ℕ} (hAmbient : 0 < ambient)
    (wModulus residue : ℕ) (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ) (pattern : Fin forms → ℤ)
    (point : Fin arity → ZMod ambient)
    (hPoint : point ∈ affineWrapCell hAmbient family pattern) :
    assignmentIndicator assignment (wTrickedFormValue wModulus residue family point) =
      intAssignmentIndicator assignment
        (shiftedRepresentativeFormValue wModulus residue family pattern point) := by
  have hPattern := (mem_affineWrapCell hAmbient family pattern point).mp hPoint
  unfold assignmentIndicator intAssignmentIndicator
  apply Finset.prod_congr rfl
  intro index hIndex
  simp only [wTrickedFormValue, shiftedRepresentativeFormValue]
  rw [divisorPairIndicator_eq_intIndicator_shifted hAmbient]
  rw [show affineWrapQuotient ambient (family index) point = pattern index from
    congrFun hPattern index]

theorem sum_eq_sum_wrapCells
    {arity forms ambient coefficientBound : ℕ} (hAmbient : 0 < ambient)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family)
    (function : (Fin arity → ZMod ambient) → ℝ) :
    (∑ point ∈ ambientConfigurations hAmbient, function point) =
      ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        ∑ point ∈ affineWrapCell hAmbient family pattern, function point := by
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  symm
  calc
    (∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        ∑ point ∈ affineWrapCell hAmbient family pattern, function point) =
        ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
          ∑ point, if affineWrapPattern family point = pattern then function point else 0 := by
      apply Finset.sum_congr rfl
      intro pattern hPattern
      rw [show affineWrapCell hAmbient family pattern =
          Finset.univ.filter fun point => affineWrapPattern family point = pattern by
        simp [affineWrapCell]]
      exact Finset.sum_filter _ _
    _ = ∑ point, ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
          if affineWrapPattern family point = pattern then function point else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ point ∈ ambientConfigurations hAmbient, function point := by
      change (∑ point, ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        if affineWrapPattern family point = pattern then function point else 0) =
          ∑ point, function point
      apply Finset.sum_congr rfl
      intro point hPoint
      rw [Finset.sum_ite_eq]
      simp [affineWrapPattern_mem_support hAmbient family hBounded point]

theorem assignmentIndicator_cell_sum_eq_shifted
    {arity forms ambient : ℕ} (hAmbient : 0 < ambient)
    (wModulus residue : ℕ) (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ) (pattern : Fin forms → ℤ) :
    (∑ point ∈ affineWrapCell hAmbient family pattern,
        assignmentIndicator assignment
          (wTrickedFormValue wModulus residue family point)) =
      ∑ point ∈ affineWrapCell hAmbient family pattern,
        intAssignmentIndicator assignment
          (shiftedRepresentativeFormValue wModulus residue family pattern point) := by
  apply Finset.sum_congr rfl
  intro point hPoint
  exact assignmentIndicator_eq_intIndicator_on_wrapCell hAmbient wModulus residue
    family assignment pattern point hPoint

end Submission.SieveWrapDecomposition
