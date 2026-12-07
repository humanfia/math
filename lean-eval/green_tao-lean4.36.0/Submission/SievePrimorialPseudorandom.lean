import Submission.SievePrimorialLinearFormsCondition
import Submission.SieveShiftedCorrelationWitness

open scoped BigOperators Topology

namespace Submission.SievePrimorialPseudorandom

open Filter Finset
open Submission.DirectDenseModel
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.Pseudorandom
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SievePrimorialLatticeDiagonal
open Submission.SievePrimorialLinearFormsCondition
open Submission.SieveShiftedCorrelationWitness
open Submission.Transference
open Submission.UniformTransference

lemma normalized_of_linearFormsConditionWithin
    {budget : ComplexityBudget} {error : ℝ} {ambient : ℕ}
    (hAmbient : 0 < ambient) (hAmbientOne : 1 < ambient)
    (majorant : ZMod ambient → ℝ)
    (hVariableCount : 1 ≤ budget.variableCount)
    (hFormCount : 1 ≤ budget.formCount)
    (hCoefficientBound : 1 ≤ budget.coefficientBound)
    (hLinearForms : LinearFormsConditionWithin
      budget error ambient hAmbient majorant) :
    |zmodAverage hAmbient majorant - 1| ≤ error := by
  let family : Fin 1 → AffineForm 1 := fun _ =>
    { constant := 0
      coefficient := fun _ => 1 }
  have hFamily : IsAdmissibleFamilyWithin budget ambient family := by
    refine {
      arity_le := hVariableCount
      forms_le := hFormCount
      coefficients_bounded := ?_
      admissible_mod := ?_ }
    · change ∀ index, (family index).constant.natAbs ≤ budget.coefficientBound ∧
        ∀ coordinate, ((family index).coefficient coordinate).natAbs ≤
          budget.coefficientBound
      intro index
      exact ⟨by simp [family], fun coordinate => by simpa [family] using hCoefficientBound⟩
    · letI : Fact (1 < ambient) := ⟨hAmbientOne⟩
      change (∀ index, ∃ coordinate,
          ((family index).coefficient coordinate : ZMod ambient) ≠ 0) ∧
        ∀ first second, first ≠ second →
          ¬AffineForm.LinearPartsProportionalMod
            (N := ambient) (family first) (family second)
      constructor
      · intro index
        refine ⟨0, ?_⟩
        simp [family]
      · intro first second hNe
        exact (hNe (Subsingleton.elim first second)).elim
  have hBound := hLinearForms 1 1 family hFamily
  simpa [family, AffineForm.evalMod, configurationAverage_succ_fubini hAmbient] using hBound

theorem eventually_primorialEnvelopingMajorant_pseudorandomWithin
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ ambient : ℕ in atTop,
        ∀ {residue : ℕ} (hAmbient : 0 < ambient),
          0 < residue →
          residue.Coprime (primorial cutoff) →
          IsPseudorandomWithin length
            (relativeBudget length hLength density hDensity hDensityUpper)
            (relativePseudorandomErrorThreshold
              length hLength density hDensity hDensityUpper)
            ambient hAmbient
            (envelopingMajorant (primorial cutoff) residue
              (sieveLevel
                (sieveExponent length hLength density hDensity hDensityUpper)
                ambient)) := by
  let budget := relativeBudget length hLength density hDensity hDensityUpper
  let error := relativePseudorandomErrorThreshold
    length hLength density hDensity hDensityUpper
  let exponent := sieveExponent length hLength density hDensity hDensityUpper
  have hErrorPositive : 0 < error := by
    exact denseModelPseudorandomErrorThreshold_pos length
      (relativeTolerance_pos length hLength density hDensity hDensityUpper)
  have hVariableCount : 1 ≤ budget.variableCount := by
    simp [budget, relativeBudget, denseModelBudget,
      uniformPositivePartLinearFormsBudget, dualMomentBudget]
  have hFormCount : 1 ≤ budget.formCount := by
    simp [budget, relativeBudget, denseModelBudget,
      uniformPositivePartLinearFormsBudget, dualMomentBudget]
  have hCoefficientBound : 1 ≤ budget.coefficientBound := by
    simp [budget, relativeBudget, denseModelBudget,
      uniformPositivePartLinearFormsBudget, dualMomentBudget]
    omega
  have hLinearForms :=
    eventually_primorialEnvelopingMajorant_sieveLevel_linearFormsConditionWithin
      length hLength density hDensity hDensityUpper hErrorPositive
  have hCorrelation :=
    eventually_primorialEnvelopingMajorant_correlationWitnessWithin
      length hLength density hDensity hDensityUpper
  filter_upwards [hLinearForms, hCorrelation] with cutoff hLinearForms hCorrelation
  have hLevel : ∀ᶠ ambient : ℕ in atTop, 2 ≤ sieveLevel exponent ambient :=
    (tendsto_sieveLevel_atTop
      (sieveExponent_pos length hLength density hDensity hDensityUpper)).eventually_ge_atTop 2
  filter_upwards [hLinearForms, hCorrelation, hLevel, eventually_gt_atTop length]
    with ambient hLinearForms hCorrelation hLevel hLengthAmbient
  intro residue hAmbient hResiduePositive hResidueCoprime
  have hLinear := hLinearForms hAmbient hResiduePositive hResidueCoprime
  refine {
    two_le_length := hLength
    length_lt_modulus := hLengthAmbient
    error_nonnegative := hErrorPositive.le
    majorant_nonnegative := fun value =>
      envelopingMajorant_nonnegative (primorial_pos cutoff) hLevel value
    normalized := ?_
    linear_forms := ?_
    correlation := ?_ }
  · exact normalized_of_linearFormsConditionWithin hAmbient (by omega) _
      hVariableCount hFormCount hCoefficientBound hLinear
  · simpa only [budget, error, exponent] using hLinear
  · simpa only [budget, exponent] using
      hCorrelation hAmbient hResiduePositive hResidueCoprime

end Submission.SievePrimorialPseudorandom
