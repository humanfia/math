import Submission.FiniteAverage
import Submission.LinearForms

open scoped BigOperators

namespace Submission.Pseudorandom

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.LinearForms.AffineForm

def formsComplexity (length : ℕ) : ℕ :=
  2 ^ (2 ^ (length + 4))

structure ComplexityBudget where
  variableCount : ℕ
  formCount : ℕ
  coefficientBound : ℕ
  correlationTermCount : ℕ
  momentOrder : ℕ
  momentValueBound : ℕ

structure ComplexityBudget.Dominates (larger smaller : ComplexityBudget) : Prop where
  variableCount : smaller.variableCount ≤ larger.variableCount
  formCount : smaller.formCount ≤ larger.formCount
  coefficientBound : smaller.coefficientBound ≤ larger.coefficientBound
  correlationTermCount : smaller.correlationTermCount ≤ larger.correlationTermCount
  momentOrder : smaller.momentOrder ≤ larger.momentOrder
  momentValueBound : larger.momentValueBound ≤ smaller.momentValueBound

structure ComplexityBudget.LinearFormsDominates
    (larger smaller : ComplexityBudget) : Prop where
  variableCount : smaller.variableCount ≤ larger.variableCount
  formCount : smaller.formCount ≤ larger.formCount
  coefficientBound : smaller.coefficientBound ≤ larger.coefficientBound

lemma ComplexityBudget.Dominates.linearForms {larger smaller : ComplexityBudget}
    (hBudget : larger.Dominates smaller) : larger.LinearFormsDominates smaller := by
  exact ⟨hBudget.variableCount, hBudget.formCount, hBudget.coefficientBound⟩

lemma ComplexityBudget.dominates_refl (budget : ComplexityBudget) :
    budget.Dominates budget := by
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

lemma ComplexityBudget.Dominates.trans {largest middle smallest : ComplexityBudget}
    (hLargest : largest.Dominates middle) (hMiddle : middle.Dominates smallest) :
    largest.Dominates smallest := by
  exact ⟨hMiddle.variableCount.trans hLargest.variableCount,
    hMiddle.formCount.trans hLargest.formCount,
    hMiddle.coefficientBound.trans hLargest.coefficientBound,
    hMiddle.correlationTermCount.trans hLargest.correlationTermCount,
    hMiddle.momentOrder.trans hLargest.momentOrder,
    hLargest.momentValueBound.trans hMiddle.momentValueBound⟩

def uniformComplexityBudget (length : ℕ) : ComplexityBudget where
  variableCount := formsComplexity length
  formCount := formsComplexity length
  coefficientBound := formsComplexity length
  correlationTermCount := formsComplexity length
  momentOrder := formsComplexity length
  momentValueBound := formsComplexity length

lemma formsComplexity_pos (length : ℕ) : 0 < formsComplexity length := by
  exact pow_pos (by omega) _

lemma length_le_formsComplexity (length : ℕ) : length ≤ formsComplexity length := by
  have hExponent : length ≤ 2 ^ (length + 4) := calc
    length ≤ 2 ^ length := Nat.le_of_lt length.lt_two_pow_self
    _ ≤ 2 ^ (length + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  exact (Nat.le_of_lt length.lt_two_pow_self).trans
    (Nat.pow_le_pow_right (by omega) hExponent)

lemma two_le_formsComplexity (length : ℕ) : 2 ≤ formsComplexity length := by
  exact Nat.le_pow (pow_pos (by omega) _)

structure IsAdmissibleFamilyAt (length modulus : ℕ) {arity forms : ℕ}
    (family : Fin forms → AffineForm arity) : Prop where
  arity_le : arity ≤ formsComplexity length
  forms_le : forms ≤ formsComplexity length
  coefficients_bounded :
    Submission.LinearForms.AffineForm.FamilyCoefficientsBounded
      (formsComplexity length) family
  admissible_mod :
    Submission.LinearForms.AffineForm.AdmissibleFamilyMod (N := modulus) family

structure IsAdmissibleFamilyWithin (budget : ComplexityBudget) (modulus : ℕ)
    {arity forms : ℕ} (family : Fin forms → AffineForm arity) : Prop where
  arity_le : arity ≤ budget.variableCount
  forms_le : forms ≤ budget.formCount
  coefficients_bounded :
    Submission.LinearForms.AffineForm.FamilyCoefficientsBounded budget.coefficientBound family
  admissible_mod :
    Submission.LinearForms.AffineForm.AdmissibleFamilyMod (N := modulus) family

lemma IsAdmissibleFamilyWithin.mono {larger smaller : ComplexityBudget}
    {modulus arity forms : ℕ} {family : Fin forms → AffineForm arity}
    (hBudget : larger.Dominates smaller)
    (hFamily : IsAdmissibleFamilyWithin smaller modulus family) :
    IsAdmissibleFamilyWithin larger modulus family where
  arity_le := hFamily.arity_le.trans hBudget.variableCount
  forms_le := hFamily.forms_le.trans hBudget.formCount
  coefficients_bounded := by
    intro index
    exact ⟨(hFamily.coefficients_bounded index).1.trans hBudget.coefficientBound,
      fun coordinate =>
        ((hFamily.coefficients_bounded index).2 coordinate).trans hBudget.coefficientBound⟩
  admissible_mod := hFamily.admissible_mod

lemma IsAdmissibleFamilyWithin.monoLinearForms {larger smaller : ComplexityBudget}
    {modulus arity forms : ℕ} {family : Fin forms → AffineForm arity}
    (hBudget : larger.LinearFormsDominates smaller)
    (hFamily : IsAdmissibleFamilyWithin smaller modulus family) :
    IsAdmissibleFamilyWithin larger modulus family where
  arity_le := hFamily.arity_le.trans hBudget.variableCount
  forms_le := hFamily.forms_le.trans hBudget.formCount
  coefficients_bounded := by
    intro index
    exact ⟨(hFamily.coefficients_bounded index).1.trans hBudget.coefficientBound,
      fun coordinate =>
        ((hFamily.coefficients_bounded index).2 coordinate).trans hBudget.coefficientBound⟩
  admissible_mod := hFamily.admissible_mod

lemma IsAdmissibleFamilyAt.withinUniform {length modulus arity forms : ℕ}
    {family : Fin forms → AffineForm arity}
    (hFamily : IsAdmissibleFamilyAt length modulus family) :
    IsAdmissibleFamilyWithin (uniformComplexityBudget length) modulus family := by
  exact ⟨hFamily.arity_le, hFamily.forms_le, hFamily.coefficients_bounded,
    hFamily.admissible_mod⟩

lemma apFamily_isAdmissibleAt {length modulus : ℕ} (hLength : 2 ≤ length)
    (hLengthModulus : length < modulus) :
    IsAdmissibleFamilyAt length modulus
      (Submission.LinearForms.AffineForm.apFamily length) where
  arity_le := two_le_formsComplexity length
  forms_le := length_le_formsComplexity length
  coefficients_bounded :=
    Submission.LinearForms.AffineForm.apFamily_coefficientsBounded
      (by have := two_le_formsComplexity length; omega) (length_le_formsComplexity length)
  admissible_mod :=
    Submission.LinearForms.AffineForm.apFamily_admissibleMod hLength hLengthModulus

def LinearFormsConditionAt (length : ℕ) (error : ℝ) (modulus : ℕ)
    (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ) : Prop :=
  ∀ (arity forms : ℕ) (family : Fin forms → AffineForm arity),
    IsAdmissibleFamilyAt length modulus family →
      |Submission.FiniteAverage.configurationAverage hModulus
          (fun point => ∏ index, majorant ((family index).evalMod point)) - 1| ≤ error

def LinearFormsConditionWithin (budget : ComplexityBudget) (error : ℝ) (modulus : ℕ)
    (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ) : Prop :=
  ∀ (arity forms : ℕ) (family : Fin forms → AffineForm arity),
    IsAdmissibleFamilyWithin budget modulus family →
      |Submission.FiniteAverage.configurationAverage hModulus
          (fun point => ∏ index, majorant ((family index).evalMod point)) - 1| ≤ error

lemma LinearFormsConditionWithin.mono {larger smaller : ComplexityBudget}
    {error : ℝ} {modulus : ℕ} {hModulus : 0 < modulus}
    {majorant : ZMod modulus → ℝ} (hBudget : larger.Dominates smaller)
    (hCondition : LinearFormsConditionWithin larger error modulus hModulus majorant) :
    LinearFormsConditionWithin smaller error modulus hModulus majorant := by
  intro arity forms family hFamily
  exact hCondition arity forms family (hFamily.mono hBudget)

def PairCorrelationSum {terms modulus : ℕ} (witness : ZMod modulus → ℝ)
    (shifts : Fin terms → ZMod modulus) : ℝ :=
  ∑ first, ∑ second ∈ Ioi first, witness (shifts first - shifts second)

structure CorrelationWitnessAt (length modulus : ℕ) (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) where
  witness : ZMod modulus → ℝ
  witness_nonnegative : ∀ shift, 0 ≤ witness shift
  witness_zero_le : witness 0 ≤ Real.sqrt modulus
  moment_le : ∀ exponent : ℕ, 1 ≤ exponent → exponent ≤ formsComplexity length →
    zmodAverage hModulus (fun shift => witness shift ^ exponent) ≤ formsComplexity length
  correlation_le : ∀ (terms : ℕ), 2 ≤ terms → terms ≤ formsComplexity length →
    ∀ shifts : Fin terms → ZMod modulus,
      zmodAverage hModulus (fun value => ∏ index, majorant (value + shifts index)) ≤
        PairCorrelationSum witness shifts

structure CorrelationWitnessWithin (budget : ComplexityBudget) (modulus : ℕ)
    (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ) where
  witness : ZMod modulus → ℝ
  witness_nonnegative : ∀ shift, 0 ≤ witness shift
  witness_zero_le : witness 0 ≤ Real.sqrt modulus
  moment_le : ∀ exponent : ℕ, 1 ≤ exponent → exponent ≤ budget.momentOrder →
    zmodAverage hModulus (fun shift => witness shift ^ exponent) ≤ budget.momentValueBound
  correlation_le : ∀ (terms : ℕ), 2 ≤ terms → terms ≤ budget.correlationTermCount →
    ∀ shifts : Fin terms → ZMod modulus,
      zmodAverage hModulus (fun value => ∏ index, majorant (value + shifts index)) ≤
        PairCorrelationSum witness shifts

def CorrelationWitnessWithin.restrict {larger smaller : ComplexityBudget}
    {modulus : ℕ} {hModulus : 0 < modulus} {majorant : ZMod modulus → ℝ}
    (hBudget : larger.Dominates smaller)
    (hWitness : CorrelationWitnessWithin larger modulus hModulus majorant) :
    CorrelationWitnessWithin smaller modulus hModulus majorant where
  witness := hWitness.witness
  witness_nonnegative := hWitness.witness_nonnegative
  witness_zero_le := hWitness.witness_zero_le
  moment_le := by
    intro exponent hExponent hBound
    have hValueBound : (larger.momentValueBound : ℝ) ≤ smaller.momentValueBound := by
      exact_mod_cast hBudget.momentValueBound
    exact (hWitness.moment_le exponent hExponent
      (hBound.trans hBudget.momentOrder)).trans hValueBound
  correlation_le := by
    intro terms hTerms hBound shifts
    exact hWitness.correlation_le terms hTerms
      (hBound.trans hBudget.correlationTermCount) shifts

def CorrelationConditionAt (length modulus : ℕ) (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) : Prop :=
  Nonempty (CorrelationWitnessAt length modulus hModulus majorant)

def CorrelationConditionWithin (budget : ComplexityBudget) (modulus : ℕ)
    (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ) : Prop :=
  Nonempty (CorrelationWitnessWithin budget modulus hModulus majorant)

structure IsPseudorandomWithin (length : ℕ) (budget : ComplexityBudget) (error : ℝ)
    (modulus : ℕ) (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ) : Prop where
  two_le_length : 2 ≤ length
  length_lt_modulus : length < modulus
  error_nonnegative : 0 ≤ error
  majorant_nonnegative : ∀ value, 0 ≤ majorant value
  normalized : |zmodAverage hModulus majorant - 1| ≤ error
  linear_forms : LinearFormsConditionWithin budget error modulus hModulus majorant
  correlation : CorrelationConditionWithin budget modulus hModulus majorant

theorem IsPseudorandomWithin.restrict {length : ℕ} {larger smaller : ComplexityBudget}
    {error : ℝ} {modulus : ℕ} {hModulus : 0 < modulus}
    {majorant : ZMod modulus → ℝ} (hBudget : larger.Dominates smaller)
    (hMajorant : IsPseudorandomWithin length larger error modulus hModulus majorant) :
    IsPseudorandomWithin length smaller error modulus hModulus majorant where
  two_le_length := hMajorant.two_le_length
  length_lt_modulus := hMajorant.length_lt_modulus
  error_nonnegative := hMajorant.error_nonnegative
  majorant_nonnegative := hMajorant.majorant_nonnegative
  normalized := hMajorant.normalized
  linear_forms := hMajorant.linear_forms.mono hBudget
  correlation := by
    obtain ⟨witness⟩ := hMajorant.correlation
    exact ⟨witness.restrict hBudget⟩

structure IsPseudorandomAt (length : ℕ) (error : ℝ) (modulus : ℕ)
    (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ) : Prop where
  two_le_length : 2 ≤ length
  length_lt_modulus : length < modulus
  error_nonnegative : 0 ≤ error
  majorant_nonnegative : ∀ value, 0 ≤ majorant value
  normalized : |zmodAverage hModulus majorant - 1| ≤ error
  linear_forms : LinearFormsConditionAt length error modulus hModulus majorant
  correlation : CorrelationConditionAt length modulus hModulus majorant

def CorrelationWitnessAt.toWithinUniform {length modulus : ℕ} {hModulus : 0 < modulus}
    {majorant : ZMod modulus → ℝ}
    (hWitness : CorrelationWitnessAt length modulus hModulus majorant) :
    CorrelationWitnessWithin (uniformComplexityBudget length) modulus hModulus majorant := by
  exact ⟨hWitness.witness, hWitness.witness_nonnegative, hWitness.witness_zero_le,
    hWitness.moment_le, hWitness.correlation_le⟩

lemma IsPseudorandomAt.withinUniform {length modulus : ℕ} {error : ℝ}
    {hModulus : 0 < modulus} {majorant : ZMod modulus → ℝ}
    (hMajorant : IsPseudorandomAt length error modulus hModulus majorant) :
    IsPseudorandomWithin length (uniformComplexityBudget length) error modulus hModulus majorant := by
  refine ⟨hMajorant.two_le_length, hMajorant.length_lt_modulus,
    hMajorant.error_nonnegative, hMajorant.majorant_nonnegative, hMajorant.normalized, ?_, ?_⟩
  · intro arity forms family hFamily
    exact hMajorant.linear_forms arity forms family {
      arity_le := hFamily.arity_le
      forms_le := hFamily.forms_le
      coefficients_bounded := hFamily.coefficients_bounded
      admissible_mod := hFamily.admissible_mod }
  · obtain ⟨witness⟩ := hMajorant.correlation
    exact ⟨witness.toWithinUniform⟩

lemma IsPseudorandomAt.average_nonnegative {length modulus : ℕ} {error : ℝ}
    {hModulus : 0 < modulus} {majorant : ZMod modulus → ℝ}
    (hMajorant : IsPseudorandomAt length error modulus hModulus majorant) :
    0 ≤ zmodAverage hModulus majorant :=
  zmodAverage_nonneg hModulus hMajorant.majorant_nonnegative

lemma IsPseudorandomAt.average_close_to_one {length modulus : ℕ} {error : ℝ}
    {hModulus : 0 < modulus} {majorant : ZMod modulus → ℝ}
    (hMajorant : IsPseudorandomAt length error modulus hModulus majorant) :
    1 - error ≤ zmodAverage hModulus majorant ∧
      zmodAverage hModulus majorant ≤ 1 + error := by
  have hNormalized := hMajorant.normalized
  rw [abs_le] at hNormalized
  constructor <;> linarith [hNormalized.1, hNormalized.2]

end Submission.Pseudorandom
