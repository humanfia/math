import Submission.SieveCellAssembly

open scoped BigOperators

namespace Submission.SieveFixedPatternLocal

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCellPeriodicity
open Submission.SieveEffective
open Submission.SieveEulerLocalProduct
open Submission.SieveExceptionalPrime
open Submission.SieveExpansion
open Submission.SieveHyperplane
open Submission.SieveHyperplanePair
open Submission.SieveLocal
open Submission.SieveLocalEstimate
open Submission.SieveLocalPrime
open Submission.SievePrimewise
open Submission.SieveQuotientAverage
open Submission.SieveWrap
open Submission.SieveWrapDecomposition

def shiftedPatternFamily
    {arity forms : ℕ} (ambient : ℕ) (pattern : Fin forms → ℤ)
    (family : Fin forms → AffineForm arity) : Fin forms → AffineForm arity :=
  fun index => {
    constant := (family index).constant - ambient * pattern index
    coefficient := (family index).coefficient
  }

lemma shiftedPatternFamily_evalInt
    {arity forms : ℕ} (ambient : ℕ) (pattern : Fin forms → ℤ)
    (family : Fin forms → AffineForm arity) (index : Fin forms)
    (coordinates : Fin arity → ℤ) :
    (shiftedPatternFamily ambient pattern family index).evalInt coordinates =
      (family index).evalInt coordinates - ambient * pattern index := by
  unfold shiftedPatternFamily AffineForm.evalInt
  ring

def FamilyLinearCoefficientsBounded
    {arity forms : ℕ} (bound : ℕ) (family : Fin forms → AffineForm arity) : Prop :=
  ∀ index coordinate, ((family index).coefficient coordinate).natAbs ≤ bound

lemma familyLinearCoefficientsBounded_of_coefficientsBounded
    {arity forms bound : ℕ} {family : Fin forms → AffineForm arity}
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family) :
    FamilyLinearCoefficientsBounded bound family := by
  intro index coordinate
  exact (hBounded index).2 coordinate

lemma shiftedPatternFamily_linearCoefficientsBounded
    {arity forms bound ambient : ℕ} (pattern : Fin forms → ℤ)
    (family : Fin forms → AffineForm arity)
    (hBounded : FamilyLinearCoefficientsBounded bound family) :
    FamilyLinearCoefficientsBounded bound (shiftedPatternFamily ambient pattern family) := by
  intro index coordinate
  exact hBounded index coordinate

lemma shiftedPatternFamily_admissibleMod_iff
    {arity forms modulus ambient : ℕ} (pattern : Fin forms → ℤ)
    (family : Fin forms → AffineForm arity) :
    AffineForm.AdmissibleFamilyMod (N := modulus)
        (shiftedPatternFamily ambient pattern family) ↔
      AffineForm.AdmissibleFamilyMod (N := modulus) family := by
  rfl

lemma intAssignmentIndicator_natCast
    {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) (values : Fin forms → ℕ) :
    intAssignmentIndicator assignment (fun index => (values index : ℤ)) =
      assignmentIndicator assignment values := by
  unfold intAssignmentIndicator assignmentIndicator intDivisorPairIndicator
    divisorPairIndicator intDivisibilityIndicator divisibilityIndicator
  apply Finset.prod_congr rfl
  intro index hIndex
  simp only [Int.natCast_dvd_natCast]

lemma shiftedPattern_value_modEq_wTricked
    {arity forms ambient localModulus : ℕ} (hLocal : 0 < localModulus)
    (wModulus residue : ℕ) (family : Fin forms → AffineForm arity)
    (pattern : Fin forms → ℤ) (point : Fin arity → ZMod localModulus)
    (index : Fin forms) :
    shiftedCoordinateFormValue wModulus residue ambient family pattern
        (fun coordinate => (point coordinate).val) index ≡
      (wTrickedFormValue wModulus residue
        (shiftedPatternFamily ambient pattern family) point index : ℕ)
        [ZMOD localModulus] := by
  let shiftedForm := shiftedPatternFamily ambient pattern family index
  have hRepresentative := affineRepresentativeValue_eq_evalMod_val_add_wrap
    hLocal shiftedForm point
  have hEval : shiftedForm.evalInt (fun coordinate => (point coordinate).val) ≡
      ((shiftedForm.evalMod point).val : ℤ) [ZMOD localModulus] := by
    rw [Int.modEq_iff_dvd]
    change (localModulus : ℤ) ∣
      (shiftedForm.evalMod point).val - affineRepresentativeValue shiftedForm point
    rw [hRepresentative]
    ring_nf
    exact dvd_neg.mpr (dvd_mul_right (localModulus : ℤ)
      (affineWrapQuotient localModulus shiftedForm point))
  have hShiftedValue :
      shiftedCoordinateFormValue wModulus residue ambient family pattern
          (fun coordinate => (point coordinate).val) index =
        wModulus * shiftedForm.evalInt (fun coordinate => (point coordinate).val) +
          residue := by
    unfold shiftedCoordinateFormValue shiftedForm
    rw [shiftedPatternFamily_evalInt]
    ring
  rw [hShiftedValue]
  unfold wTrickedFormValue
  exact (hEval.mul_left wModulus).add Int.ModEq.rfl

theorem fixedPatternLocalDensity_eq_assignmentLocalDensity
    {arity forms level : ℕ} (wModulus residue ambient : ℕ)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    fixedPatternLocalDensity wModulus residue ambient family pattern assignment
        hAssignment =
      assignmentLocalDensity wModulus residue
        (shiftedPatternFamily ambient pattern family) assignment hAssignment := by
  unfold fixedPatternLocalDensity assignmentLocalDensity sieveConfigurationDensity
    simultaneousDivisibilityDensity
  apply congrArg (configurationAverage (assignmentLcm_pos hAssignment))
  funext point
  rw [← intAssignmentIndicator_natCast assignment
    (wTrickedFormValue wModulus residue
      (shiftedPatternFamily ambient pattern family) point)]
  apply intAssignmentIndicator_eq_of_modEq
  intro index
  exact shiftedPattern_value_modEq_wTricked (assignmentLcm_pos hAssignment)
    wModulus residue family pattern point index

lemma coefficientMinor_natAbs_le_linear
    {arity forms bound : ℕ} {family : Fin forms → AffineForm arity}
    (hBounded : FamilyLinearCoefficientsBounded bound family)
    (first second : Fin forms) (left right : Fin arity) :
    ((family first).coefficient left * (family second).coefficient right -
        (family first).coefficient right * (family second).coefficient left).natAbs ≤
      2 * bound ^ 2 := by
  calc
    ((family first).coefficient left * (family second).coefficient right -
        (family first).coefficient right * (family second).coefficient left).natAbs ≤
        ((family first).coefficient left *
          (family second).coefficient right).natAbs +
        ((family first).coefficient right *
          (family second).coefficient left).natAbs := Int.natAbs_sub_le _ _
    _ = ((family first).coefficient left).natAbs *
          ((family second).coefficient right).natAbs +
        ((family first).coefficient right).natAbs *
          ((family second).coefficient left).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
    _ ≤ bound * bound + bound * bound := by
      gcongr
      · exact hBounded first left
      · exact hBounded second right
      · exact hBounded first right
      · exact hBounded second left
    _ = 2 * bound ^ 2 := by ring

theorem admissibleFamilyMod_of_large_prime_linear
    {arity forms ambient prime bound : ℕ}
    (family : Fin forms → AffineForm arity)
    (hBounded : FamilyLinearCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (hLarge : coefficientExceptionalPrimeBound bound < prime) :
    AffineForm.AdmissibleFamilyMod (N := prime) family := by
  constructor
  · intro index
    obtain ⟨coordinate, hCoordinate⟩ := hAmbient.1 index
    refine ⟨coordinate, intCast_ne_zero_of_natAbs_lt ?_ ?_⟩
    · intro hZero
      rw [hZero] at hCoordinate
      exact hCoordinate Int.cast_zero
    · exact (hBounded index coordinate).trans_lt
        (lt_of_le_of_lt (le_max_left _ _) hLarge)
  · intro first second hNe hProportional
    have hAmbientPair := hAmbient.2 first second hNe
    simp only [AffineForm.LinearPartsProportionalMod] at hAmbientPair
    push Not at hAmbientPair
    obtain ⟨left, right, hMinorAmbient⟩ := hAmbientPair
    let minor := (family first).coefficient left * (family second).coefficient right -
      (family first).coefficient right * (family second).coefficient left
    have hMinorNonzero : minor ≠ 0 := by
      intro hZero
      apply hMinorAmbient
      have hInteger :
          (family first).coefficient left * (family second).coefficient right =
            (family first).coefficient right * (family second).coefficient left :=
        sub_eq_zero.mp hZero
      simpa only [Int.cast_mul] using
        congrArg (fun value : ℤ => (value : ZMod ambient)) hInteger
    have hMinorSmall : minor.natAbs < prime :=
      (coefficientMinor_natAbs_le_linear hBounded first second left right).trans_lt
        (lt_of_le_of_lt (le_max_right _ _) hLarge)
    have hMinorCast : (minor : ZMod prime) ≠ 0 :=
      intCast_ne_zero_of_natAbs_lt hMinorNonzero hMinorSmall
    apply hMinorCast
    dsimp [minor]
    push_cast
    rw [hProportional left right]
    ring

theorem primeDensity_le_cardinalityBound_linear
    {arity forms level ambient prime bound w residue : ℕ}
    (hPrime : prime.Prime)
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : FamilyLinearCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms) :
    sieveConfigurationDensity hPrime.pos (primorial w) residue family
        (primePowerAssignment prime assignment) ≤
      primeLocalCardinalityBound prime assignment := by
  unfold primeLocalCardinalityBound
  by_cases hPrimeW : prime ∣ primorial w
  · by_cases hEmpty : (primeSelectedIndices prime assignment).card = 0
    · have hSelectedEmpty : primeSelectedIndices prime assignment = ∅ :=
        Finset.card_eq_zero.mp hEmpty
      rw [if_pos hEmpty,
        primeDensity_eq_one_of_selected_empty hPrime family assignment hAssignment
          hSelectedEmpty]
    · have hNonempty : (primeSelectedIndices prime assignment).Nonempty :=
        Finset.card_ne_zero.mp hEmpty
      rw [primeDensity_eq_zero_of_dvd_wModulus hPrime hPrimeW hResidue family
        assignment hAssignment hNonempty, if_neg hEmpty]
      split_ifs <;> positivity
  · have hLarge := exceptionalPrimeBound_lt_of_not_dvd_primorial hPrime hBound hPrimeW
    have hFamilyPrime := admissibleFamilyMod_of_large_prime_linear family hBounded
      hAmbient hLarge
    by_cases hEmpty : (primeSelectedIndices prime assignment).card = 0
    · have hSelectedEmpty : primeSelectedIndices prime assignment = ∅ :=
        Finset.card_eq_zero.mp hEmpty
      rw [if_pos hEmpty,
        primeDensity_eq_one_of_selected_empty hPrime family assignment hAssignment
          hSelectedEmpty]
    · rw [if_neg hEmpty]
      by_cases hOne : (primeSelectedIndices prime assignment).card = 1
      · rw [if_pos hOne,
          primeDensity_eq_one_div_of_selected_card_eq_one hPrime hPrimeW family
            hFamilyPrime assignment hAssignment hOne]
      · rw [if_neg hOne]
        apply primeDensity_le_one_div_sq_of_two_le_selected hPrime hPrimeW family
          hFamilyPrime assignment hAssignment
        omega

theorem assignmentLocalDensity_le_primeLocalProduct_linear
    {arity forms level ambient bound w residue : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : FamilyLinearCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms) :
    assignmentLocalDensity (primorial w) residue family assignment
        (mem_squarefreeDivisorAssignments.mp hAssignment).1 ≤
      ∏ prime : (assignmentLcm assignment).primeFactors,
        primeLocalCardinalityBound prime assignment := by
  let hDivisorAssignment := (mem_squarefreeDivisorAssignments.mp hAssignment).1
  unfold assignmentLocalDensity
  rw [sieveConfigurationDensity_primewise family assignment hDivisorAssignment]
  apply Finset.prod_le_prod₀
  · intro prime hPrimeMember
    exact simultaneousDivisibilityDensity_nonnegative _ _ _
  · intro prime hPrimeMember
    rw [squarefree_primeLocalDensity_eq_primeDensity family assignment hAssignment prime]
    exact primeDensity_le_cardinalityBound_linear
      (Nat.prime_of_mem_primeFactors prime.property) hBound hResidue family hBounded
      hAmbient assignment hAssignment

theorem fixedPatternLocalDensity_le_primeLocalProduct
    {arity forms level ambient bound w residue : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAdmissible : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (pattern : Fin forms → ℤ) (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms) :
    fixedPatternLocalDensity (primorial w) residue ambient family pattern assignment
        (mem_squarefreeDivisorAssignments.mp hAssignment).1 ≤
      ∏ prime : (assignmentLcm assignment).primeFactors,
        primeLocalCardinalityBound prime assignment := by
  rw [fixedPatternLocalDensity_eq_assignmentLocalDensity]
  apply assignmentLocalDensity_le_primeLocalProduct_linear hBound hResidue
    (shiftedPatternFamily ambient pattern family)
  · exact shiftedPatternFamily_linearCoefficientsBounded pattern family
      (familyLinearCoefficientsBounded_of_coefficientsBounded hBounded)
  · exact (shiftedPatternFamily_admissibleMod_iff pattern family).mpr hAdmissible
  · exact hAssignment

end Submission.SieveFixedPatternLocal
