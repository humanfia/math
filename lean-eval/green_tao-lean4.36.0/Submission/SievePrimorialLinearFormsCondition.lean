import Submission.SievePrimorialLatticeDiagonal

open scoped BigOperators Topology

namespace Submission.SievePrimorialLinearFormsCondition

open Filter Finset
open Submission.LinearForms
open Submission.Pseudorandom
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SievePrimorialLatticeDiagonal

lemma sieveExponent_mul_six_forms_lt_one
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {forms : ℕ}
    (hForms : forms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).formCount) :
    sieveExponent length hLength density hDensity hDensityUpper *
        (6 * forms : ℕ) < 1 := by
  have hComplexity : forms <
      sieveComplexity length hLength density hDensity hDensityUpper := by
    let budget := relativeBudget length hLength density hDensity hDensityUpper
    change forms ≤ budget.formCount at hForms
    change forms < 1 + (budget.variableCount + budget.formCount +
      budget.coefficientBound + budget.correlationTermCount +
      budget.momentOrder + budget.momentValueBound)
    omega
  have hComplexityPositive : (0 : ℝ) <
      (((100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
        128 ^ sieveComplexity length hLength density hDensity hDensityUpper : ℕ) : ℝ)) := by
    exact_mod_cast Nat.mul_pos
      (Nat.mul_pos (by norm_num)
        (pow_pos (sieveComplexity_pos length hLength density hDensity hDensityUpper) 5))
      (pow_pos (by norm_num) _)
  have hComplexityOne : 1 ≤
      sieveComplexity length hLength density hDensity hDensityUpper :=
    sieveComplexity_pos length hLength density hDensity hDensityUpper
  have hComplexityFifth :
      sieveComplexity length hLength density hDensity hDensityUpper ≤
        sieveComplexity length hLength density hDensity hDensityUpper ^ 5 := by
    simpa using Nat.pow_le_pow_right hComplexityOne (show 1 ≤ 5 by omega)
  have hExponential : 1 ≤
      128 ^ sieveComplexity length hLength density hDensity hDensityUpper :=
    Nat.one_le_pow
      (sieveComplexity length hLength density hDensity hDensityUpper) 128 (by norm_num)
  have hDenominatorLower :
      100 * sieveComplexity length hLength density hDensity hDensityUpper ≤
        100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
          128 ^ sieveComplexity length hLength density hDensity hDensityUpper := by
    calc
      100 * sieveComplexity length hLength density hDensity hDensityUpper ≤
          100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 :=
        Nat.mul_le_mul_left 100 hComplexityFifth
      _ = 100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 * 1 :=
        by simp
      _ ≤ 100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
          128 ^ sieveComplexity length hLength density hDensity hDensityUpper :=
        Nat.mul_le_mul_left _ hExponential
  unfold sieveExponent
  rw [inv_mul_eq_div, div_lt_one hComplexityPositive]
  exact_mod_cast (show 6 * forms <
    100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
      128 ^ sieveComplexity length hLength density hDensity hDensityUpper by omega)

theorem eventually_primorialEnvelopingMajorant_sieveLevel_linearFormsConditionWithin
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ ambient : ℕ in atTop,
        ∀ {residue : ℕ} (hAmbient : 0 < ambient),
          0 < residue →
          residue.Coprime (primorial cutoff) →
          LinearFormsConditionWithin
            (relativeBudget length hLength density hDensity hDensityUpper)
            tolerance ambient hAmbient
            (envelopingMajorant (primorial cutoff) residue
              (sieveLevel
                (sieveExponent length hLength density hDensity hDensityUpper)
                ambient)) := by
  let budget := relativeBudget length hLength density hDensity hDensityUpper
  let exponent := sieveExponent length hLength density hDensity hDensityUpper
  have hExponent : 0 < exponent :=
    sieveExponent_pos length hLength density hDensity hDensityUpper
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
    · apply sieveExponent_mul_six_forms_lt_one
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
  apply (hAmbientUniform arity (Finset.mem_range.mpr (Nat.lt_succ_of_le hFamily.arity_le))
    forms (Finset.mem_range.mpr (Nat.lt_succ_of_le hFamily.forms_le)) hAmbient hResidue
    family hFamily.coefficients_bounded hFamily.admissible_mod hCoprime).le

end Submission.SievePrimorialLinearFormsCondition
