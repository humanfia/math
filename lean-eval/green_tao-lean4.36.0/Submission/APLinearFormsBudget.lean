import Submission.SievePrimorialLatticeDiagonal

noncomputable section

open scoped BigOperators Topology

namespace Submission.APLinearFormsBudget

open Filter Finset
open Submission.LinearForms
open Submission.Pseudorandom
open Submission.SieveMajorant
open Submission.SievePrimorialLatticeDiagonal

def apLinearFormsBudget (length : ℕ) : ComplexityBudget where
  variableCount := 2 * length
  formCount := length * 2 ^ length
  coefficientBound := length
  correlationTermCount := 0
  momentOrder := 0
  momentValueBound := 0

noncomputable def apSieveExponent (length : ℕ) : ℝ :=
  (((12 * ((apLinearFormsBudget length).formCount + 1) : ℕ) : ℝ))⁻¹

lemma apSieveExponent_pos (length : ℕ) :
    0 < apSieveExponent length := by
  unfold apSieveExponent
  positivity

lemma apSieveExponent_lt_one (length : ℕ) :
    apSieveExponent length < 1 := by
  unfold apSieveExponent
  rw [inv_lt_one₀]
  · exact_mod_cast (show 1 < 12 * ((apLinearFormsBudget length).formCount + 1) by omega)
  · positivity

lemma apSieveExponent_mul_six_forms_lt_one
    (length : ℕ) {forms : ℕ}
    (hForms : forms ≤ (apLinearFormsBudget length).formCount) :
    apSieveExponent length * (6 * forms : ℕ) < 1 := by
  have hDenominator : (0 : ℝ) <
      (12 * ((apLinearFormsBudget length).formCount + 1) : ℕ) := by
    positivity
  unfold apSieveExponent
  rw [inv_mul_eq_div, div_lt_one hDenominator]
  exact_mod_cast (show 6 * forms <
    12 * ((apLinearFormsBudget length).formCount + 1) by omega)

theorem eventually_primorialEnvelopingMajorant_apLinearFormsConditionWithin
    (length : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ ambient : ℕ in atTop,
        ∀ {residue : ℕ} (hAmbient : 0 < ambient),
          0 < residue →
          residue.Coprime (primorial cutoff) →
          LinearFormsConditionWithin
            (apLinearFormsBudget length) tolerance ambient hAmbient
            (envelopingMajorant (primorial cutoff) residue
              (sieveLevel (apSieveExponent length) ambient)) := by
  let budget := apLinearFormsBudget length
  let exponent := apSieveExponent length
  have hExponent : 0 < exponent := apSieveExponent_pos length
  have hUniformCutoff : ∀ᶠ cutoff : ℕ in atTop,
      ∀ arity ∈ range (budget.variableCount + 1),
        ∀ forms ∈ range (budget.formCount + 1),
          ∀ᶠ ambient : ℕ in atTop,
            ∀ {residue : ℕ} (hAmbient : 0 < ambient),
              0 < residue →
              ∀ family : Fin forms → AffineForm arity,
                AffineForm.FamilyCoefficientsBounded
                    budget.coefficientBound family →
                AffineForm.AdmissibleFamilyMod (N := ambient) family →
                residue.Coprime (primorial cutoff) →
                |Submission.FiniteAverage.configurationAverage hAmbient
                    (fun point : Fin arity → ZMod ambient =>
                      ∏ index, envelopingMajorant (primorial cutoff) residue
                        (sieveLevel exponent ambient)
                          ((family index).evalMod point)) - 1| < tolerance := by
    rw [Finset.eventually_all]
    intro arity hArity
    rw [Finset.eventually_all]
    intro forms hForms
    apply eventually_primorialEnvelopingMajorant_sieveLevel_configurationAverage_abs_sub_one_lt
      arity forms budget.coefficientBound hExponent
    · apply apSieveExponent_mul_six_forms_lt_one
      simpa [budget] using (Finset.mem_range.mp hForms)
    · exact hTolerance
  filter_upwards [hUniformCutoff] with cutoff hCutoff
  have hUniformAmbient : ∀ᶠ ambient : ℕ in atTop,
      ∀ arity ∈ range (budget.variableCount + 1),
        ∀ forms ∈ range (budget.formCount + 1),
          ∀ {residue : ℕ} (hAmbient : 0 < ambient),
            0 < residue →
            ∀ family : Fin forms → AffineForm arity,
              AffineForm.FamilyCoefficientsBounded budget.coefficientBound family →
              AffineForm.AdmissibleFamilyMod (N := ambient) family →
              residue.Coprime (primorial cutoff) →
              |Submission.FiniteAverage.configurationAverage hAmbient
                  (fun point : Fin arity → ZMod ambient =>
                    ∏ index, envelopingMajorant (primorial cutoff) residue
                      (sieveLevel exponent ambient)
                        ((family index).evalMod point)) - 1| < tolerance := by
    rw [Finset.eventually_all]
    intro arity hArity
    rw [Finset.eventually_all]
    intro forms hForms
    exact hCutoff arity hArity forms hForms
  filter_upwards [hUniformAmbient] with ambient hAmbientUniform
  intro residue hAmbient hResidue hCoprime arity forms family hFamily
  apply (hAmbientUniform arity
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hFamily.arity_le)) forms
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hFamily.forms_le)) hAmbient hResidue
    family hFamily.coefficients_bounded hFamily.admissible_mod hCoprime).le

end Submission.APLinearFormsBudget
