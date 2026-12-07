import Submission.SieveCellAssembly
import Submission.SieveFixedPatternLocal

open scoped BigOperators

namespace Submission.SieveSignedPattern

open Finset
open Submission.LinearForms
open Submission.SieveCellAssembly
open Submission.SieveEffective
open Submission.SieveEulerLocalProduct
open Submission.SieveExpansion
open Submission.SieveFixedPatternLocal
open Submission.SieveLocal
open Submission.SieveWrapCells

noncomputable def fixedPatternWeight
    {arity forms ambient : ℕ} (hAmbient : 0 < ambient)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ) : ℝ :=
  (affineWrapCell hAmbient family pattern).card / (ambient : ℝ) ^ arity

lemma fixedPatternWeight_nonnegative
    {arity forms ambient : ℕ} (hAmbient : 0 < ambient)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ) :
    0 ≤ fixedPatternWeight hAmbient family pattern := by
  unfold fixedPatternWeight
  positivity

theorem fixedPatternWeight_sum
    {arity forms ambient coefficientBound : ℕ} (hAmbient : 0 < ambient)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family) :
    ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        fixedPatternWeight hAmbient family pattern = 1 := by
  unfold fixedPatternWeight
  rw [← Finset.sum_div]
  norm_cast
  rw [affineWrapCell_card_sum hAmbient family hBounded]
  exact div_self (by positivity)

noncomputable def totalFixedPatternLocalDensity
    {arity forms : ℕ} (level wModulus residue ambient : ℕ)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ)
    (assignment : Fin forms → ℕ × ℕ) : ℝ :=
  if hAssignment : assignment ∈ divisorAssignments level forms then
    Submission.SieveCellPeriodicity.fixedPatternLocalDensity
      wModulus residue ambient family pattern assignment hAssignment
  else 0

lemma totalFixedPatternLocalDensity_eq
    {arity forms level wModulus residue ambient : ℕ}
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    totalFixedPatternLocalDensity level wModulus residue ambient family pattern assignment =
      Submission.SieveCellPeriodicity.fixedPatternLocalDensity
        wModulus residue ambient family pattern assignment hAssignment := by
  rw [totalFixedPatternLocalDensity, dif_pos hAssignment]

noncomputable def totalAssignmentLocalDensity
    {arity forms : ℕ} (level wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity) (assignment : Fin forms → ℕ × ℕ) : ℝ :=
  if hAssignment : assignment ∈ divisorAssignments level forms then
    assignmentLocalDensity wModulus residue family assignment hAssignment
  else 0

lemma totalAssignmentLocalDensity_eq
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    totalAssignmentLocalDensity level wModulus residue family assignment =
      assignmentLocalDensity wModulus residue family assignment hAssignment := by
  rw [totalAssignmentLocalDensity, dif_pos hAssignment]

noncomputable def signedAssignmentLocalTerm
    {arity forms : ℕ} (level wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity) : ℝ :=
  ∑ assignment ∈ squarefreeDivisorAssignments level forms,
    assignmentCoefficient level assignment *
      totalAssignmentLocalDensity level wModulus residue family assignment

noncomputable def signedFixedPatternLocalTerm
    {arity forms : ℕ} (level wModulus residue ambient : ℕ)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ) : ℝ :=
  ∑ assignment ∈ squarefreeDivisorAssignments level forms,
    assignmentCoefficient level assignment *
      totalFixedPatternLocalDensity level wModulus residue ambient family pattern assignment

noncomputable def signedLocalEulerAbsoluteBound (level forms : ℕ) : ℝ :=
  ∑ assignment ∈ squarefreeDivisorAssignments level forms,
    |assignmentCoefficient level assignment| *
      ∏ prime : (assignmentLcm assignment).primeFactors,
        primeLocalCardinalityBound prime assignment

theorem abs_signedFixedPatternLocalTerm_le_eulerAbsoluteBound
    {arity forms level ambient bound w residue : ℕ}
    (hBound : Submission.SieveExceptionalPrime.coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAdmissible : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (pattern : Fin forms → ℤ) :
    |signedFixedPatternLocalTerm level (primorial w) residue ambient family pattern| ≤
      signedLocalEulerAbsoluteBound level forms := by
  unfold signedFixedPatternLocalTerm signedLocalEulerAbsoluteBound
  calc
    |∑ assignment ∈ squarefreeDivisorAssignments level forms,
        assignmentCoefficient level assignment *
          totalFixedPatternLocalDensity level (primorial w) residue ambient family pattern
            assignment| ≤
        ∑ assignment ∈ squarefreeDivisorAssignments level forms,
          |assignmentCoefficient level assignment *
            totalFixedPatternLocalDensity level (primorial w) residue ambient family pattern
              assignment| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ assignment ∈ squarefreeDivisorAssignments level forms,
        |assignmentCoefficient level assignment| *
          ∏ prime : (assignmentLcm assignment).primeFactors,
            primeLocalCardinalityBound prime assignment := by
      apply Finset.sum_le_sum
      intro assignment hAssignment
      have hDivisorAssignment :=
        (mem_squarefreeDivisorAssignments.mp hAssignment).1
      have hDensityNonnegative : 0 ≤
          Submission.SieveCellPeriodicity.fixedPatternLocalDensity
            (primorial w) residue ambient family pattern assignment hDivisorAssignment := by
        rw [Submission.SieveFixedPatternLocal.fixedPatternLocalDensity_eq_assignmentLocalDensity]
        exact assignmentLocalDensity_nonnegative (primorial w) residue
          (shiftedPatternFamily ambient pattern family) assignment hDivisorAssignment
      rw [abs_mul, totalFixedPatternLocalDensity_eq family pattern assignment
        hDivisorAssignment, abs_of_nonneg hDensityNonnegative]
      exact mul_le_mul_of_nonneg_left
        (Submission.SieveFixedPatternLocal.fixedPatternLocalDensity_le_primeLocalProduct
          hBound hResidue family hBounded hAdmissible pattern assignment hAssignment)
        (abs_nonneg _)

theorem signedFixedPatternLocalTerm_eq_shiftedFamily
    {arity forms level wModulus residue ambient : ℕ}
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ) :
    signedFixedPatternLocalTerm level wModulus residue ambient family pattern =
      signedAssignmentLocalTerm level wModulus residue
        (shiftedPatternFamily ambient pattern family) := by
  unfold signedFixedPatternLocalTerm signedAssignmentLocalTerm
  apply Finset.sum_congr rfl
  intro assignment hAssignment
  have hDivisorAssignment :=
    (mem_squarefreeDivisorAssignments.mp hAssignment).1
  rw [totalFixedPatternLocalDensity_eq family pattern assignment hDivisorAssignment,
    totalAssignmentLocalDensity_eq _ assignment hDivisorAssignment,
    fixedPatternLocalDensity_eq_assignmentLocalDensity]

theorem signedFixedPatternMainTerm_eq_patternSum
    {arity forms level ambient coefficientBound wModulus residue : ℕ}
    (hAmbient : 0 < ambient) (family : Fin forms → AffineForm arity) :
    signedFixedPatternMainTerm level ambient coefficientBound wModulus residue hAmbient family =
      ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        fixedPatternWeight hAmbient family pattern *
          signedFixedPatternLocalTerm level wModulus residue ambient family pattern := by
  unfold signedFixedPatternMainTerm signedFixedPatternLocalTerm
  calc
    (∑ assignment ∈ squarefreeDivisorAssignments level forms,
        assignmentCoefficient level assignment *
          fixedPatternMixtureDensity level ambient coefficientBound wModulus residue hAmbient
            family assignment) =
        ∑ assignment ∈ squarefreeDivisorAssignments level forms,
          ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
            assignmentCoefficient level assignment *
              (fixedPatternWeight hAmbient family pattern *
                totalFixedPatternLocalDensity level wModulus residue ambient family pattern
                  assignment) := by
      apply Finset.sum_congr rfl
      intro assignment hAssignment
      have hDivisorAssignment :=
        (mem_squarefreeDivisorAssignments.mp hAssignment).1
      rw [fixedPatternMixtureDensity_eq hAmbient family assignment hDivisorAssignment,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro pattern hPattern
      rw [totalFixedPatternLocalDensity_eq family pattern assignment hDivisorAssignment]
      rfl
    _ = ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        ∑ assignment ∈ squarefreeDivisorAssignments level forms,
          assignmentCoefficient level assignment *
            (fixedPatternWeight hAmbient family pattern *
              totalFixedPatternLocalDensity level wModulus residue ambient family pattern
                assignment) := by
      rw [Finset.sum_comm]
    _ = ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        fixedPatternWeight hAmbient family pattern *
          ∑ assignment ∈ squarefreeDivisorAssignments level forms,
            assignmentCoefficient level assignment *
              totalFixedPatternLocalDensity level wModulus residue ambient family pattern
                assignment := by
      apply Finset.sum_congr rfl
      intro pattern hPattern
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro assignment hAssignment
      ring

theorem signedFixedPatternMainTerm_sub_le_of_local
    {arity forms level ambient coefficientBound wModulus residue : ℕ}
    (hAmbient : 0 < ambient) (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family)
    (target error : ℝ)
    (hLocal : ∀ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
      |signedFixedPatternLocalTerm level wModulus residue ambient family pattern - target| ≤
        error) :
    |signedFixedPatternMainTerm level ambient coefficientBound wModulus residue hAmbient family -
        target| ≤ error := by
  rw [signedFixedPatternMainTerm_eq_patternSum hAmbient family]
  have hTarget : target =
      ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        fixedPatternWeight hAmbient family pattern * target := by
    rw [← Finset.sum_mul, fixedPatternWeight_sum hAmbient family hBounded, one_mul]
  rw [hTarget, ← Finset.sum_sub_distrib]
  calc
    |∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        (fixedPatternWeight hAmbient family pattern *
            signedFixedPatternLocalTerm level wModulus residue ambient family pattern -
          fixedPatternWeight hAmbient family pattern * target)| ≤
        ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
          |fixedPatternWeight hAmbient family pattern *
              signedFixedPatternLocalTerm level wModulus residue ambient family pattern -
            fixedPatternWeight hAmbient family pattern * target| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        fixedPatternWeight hAmbient family pattern *
          |signedFixedPatternLocalTerm level wModulus residue ambient family pattern - target| := by
      apply Finset.sum_congr rfl
      intro pattern hPattern
      rw [← mul_sub, abs_mul,
        abs_of_nonneg (fixedPatternWeight_nonnegative hAmbient family pattern)]
    _ ≤ ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        fixedPatternWeight hAmbient family pattern * error := by
      apply Finset.sum_le_sum
      intro pattern hPattern
      exact mul_le_mul_of_nonneg_left (hLocal pattern hPattern)
        (fixedPatternWeight_nonnegative hAmbient family pattern)
    _ = error := by
      rw [← Finset.sum_mul, fixedPatternWeight_sum hAmbient family hBounded, one_mul]

end Submission.SieveSignedPattern
