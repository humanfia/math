import Submission.APFamilyRelativeSzemeredi
import Submission.SievePrimorialPseudorandom

namespace Submission.APFamilySievePseudorandom

noncomputable section

open scoped BigOperators Topology

open Filter Finset
open Submission.APLinearFormsBudget
open Submission.APFamilyRelativeCount
open Submission.DirectDenseModel
open Submission.GeneralizedVonNeumann
open Submission.LinearForms
open Submission.Pseudorandom
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SievePrimorialLatticeDiagonal
open Submission.SievePrimorialLinearFormsCondition
open Submission.SievePrimorialPseudorandom
open Submission.SieveShiftedCorrelationWitness
open Submission.Transference
open Submission.UniformTransference

def familySieveAuxiliaryLength (rank : ℕ) : ℕ :=
  (apLinearFormsBudget (rank + 2)).formCount

lemma progressionLength_le_familySieveAuxiliaryLength (rank : ℕ) :
    rank + 2 ≤ familySieveAuxiliaryLength rank := by
  simp only [familySieveAuxiliaryLength, apLinearFormsBudget]
  calc
    rank + 2 = (rank + 2) * 1 := by omega
    _ ≤ (rank + 2) * 2 ^ (rank + 2) :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))

lemma familySieveAuxiliaryLength_two_le (rank : ℕ) :
    2 ≤ familySieveAuxiliaryLength rank :=
  (show 2 ≤ rank + 2 by omega).trans
    (progressionLength_le_familySieveAuxiliaryLength rank)

noncomputable def familySieveExponent (rank : ℕ) : ℝ :=
  sieveExponent (familySieveAuxiliaryLength rank)
    (familySieveAuxiliaryLength_two_le rank) (1 / 2) (by norm_num) (by norm_num)

lemma familySieveExponent_pos (rank : ℕ) : 0 < familySieveExponent rank := by
  exact sieveExponent_pos (familySieveAuxiliaryLength rank)
    (familySieveAuxiliaryLength_two_le rank) (1 / 2) (by norm_num) (by norm_num)

lemma familySieveExponent_lt_one (rank : ℕ) : familySieveExponent rank < 1 := by
  exact sieveExponent_lt_one (familySieveAuxiliaryLength rank)
    (familySieveAuxiliaryLength_two_le rank) (1 / 2) (by norm_num) (by norm_num)

lemma familySieveAuxiliaryLength_le_auxiliaryCorrelationTermCount (rank : ℕ) :
    familySieveAuxiliaryLength rank ≤
      (relativeBudget (familySieveAuxiliaryLength rank)
        (familySieveAuxiliaryLength_two_le rank)
        (1 / 2) (by norm_num) (by norm_num)).correlationTermCount := by
  let tolerance := relativeTolerance (familySieveAuxiliaryLength rank)
    (familySieveAuxiliaryLength_two_le rank) (1 / 2) (by norm_num) (by norm_num)
  have hTolerance : 0 < tolerance :=
    relativeTolerance_pos (familySieveAuxiliaryLength rank)
      (familySieveAuxiliaryLength_two_le rank) (1 / 2) (by norm_num) (by norm_num)
  simpa only [relativeBudget, tolerance] using
    length_le_denseModelBudget_correlationTermCount
      (familySieveAuxiliaryLength rank) hTolerance

lemma apFormCount_le_auxiliaryRelativeFormCount (rank : ℕ) :
    (apLinearFormsBudget (rank + 2)).formCount ≤
      (relativeBudget (familySieveAuxiliaryLength rank)
        (familySieveAuxiliaryLength_two_le rank)
        (1 / 2) (by norm_num) (by norm_num)).formCount := by
  let tolerance := relativeTolerance (familySieveAuxiliaryLength rank)
    (familySieveAuxiliaryLength_two_le rank) (1 / 2) (by norm_num) (by norm_num)
  have hTolerance : 0 < tolerance :=
    relativeTolerance_pos (familySieveAuxiliaryLength rank)
      (familySieveAuxiliaryLength_two_le rank) (1 / 2) (by norm_num) (by norm_num)
  have hUniform : familySieveAuxiliaryLength rank ≤
      (uniformPositivePartLinearFormsBudget
        (familySieveAuxiliaryLength rank) tolerance hTolerance).formCount := by
    have hOrder : 1 ≤ uniformPositivePartMomentOrder
        (familySieveAuxiliaryLength rank) tolerance hTolerance := by
      simpa only [uniformPositivePartMomentOrder] using
        (uniformPositivePartParameters
          (familySieveAuxiliaryLength rank) tolerance hTolerance).momentOrder_pos
    change familySieveAuxiliaryLength rank ≤
      uniformPositivePartMomentOrder
          (familySieveAuxiliaryLength rank) tolerance hTolerance *
        familySieveAuxiliaryLength rank + 1
    calc
      familySieveAuxiliaryLength rank =
          1 * familySieveAuxiliaryLength rank := by simp
      _ ≤ uniformPositivePartMomentOrder
            (familySieveAuxiliaryLength rank) tolerance hTolerance *
          familySieveAuxiliaryLength rank :=
        Nat.mul_le_mul_right _ hOrder
      _ ≤ _ := Nat.le_add_right _ _
  have hDense := (denseModelBudget_dominates_uniform
    (familySieveAuxiliaryLength rank) tolerance hTolerance).formCount
  simpa only [familySieveAuxiliaryLength, relativeBudget, tolerance] using
    hUniform.trans hDense

lemma familySieveExponent_mul_six_forms_lt_one
    (rank : ℕ) {forms : ℕ}
    (hForms : forms ≤ (apLinearFormsBudget (rank + 2)).formCount) :
    familySieveExponent rank * (6 * forms : ℕ) < 1 := by
  apply sieveExponent_mul_six_forms_lt_one
    (familySieveAuxiliaryLength rank) (familySieveAuxiliaryLength_two_le rank)
    (1 / 2) (by norm_num) (by norm_num)
  exact hForms.trans (apFormCount_le_auxiliaryRelativeFormCount rank)

theorem eventually_primorialEnvelopingMajorant_familyLinearFormsConditionWithin
    (rank : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ ambient : ℕ in atTop,
        ∀ {residue : ℕ} (hAmbient : 0 < ambient),
          0 < residue →
          residue.Coprime (primorial cutoff) →
          LinearFormsConditionWithin
            (apLinearFormsBudget (rank + 2)) tolerance ambient hAmbient
            (envelopingMajorant (primorial cutoff) residue
              (sieveLevel (familySieveExponent rank) ambient)) := by
  let budget := apLinearFormsBudget (rank + 2)
  let exponent := familySieveExponent rank
  have hExponent : 0 < exponent := familySieveExponent_pos rank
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
    · apply familySieveExponent_mul_six_forms_lt_one
      simpa [budget, exponent] using (Finset.mem_range.mp hForms)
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

theorem eventually_primorialEnvelopingMajorant_familyPseudorandomWithin
    (rank : ℕ) {error : ℝ} (hError : 0 < error) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ ambient : ℕ in atTop,
        ∀ {residue : ℕ} (hAmbient : 0 < ambient),
          0 < residue →
          residue.Coprime (primorial cutoff) →
          IsPseudorandomWithin (rank + 2) (familyRelativeBudget rank)
            error ambient hAmbient
            (envelopingMajorant (primorial cutoff) residue
              (sieveLevel (familySieveExponent rank) ambient)) := by
  have hLinearForms :=
    eventually_primorialEnvelopingMajorant_familyLinearFormsConditionWithin
      rank hError
  have hCorrelation :=
    eventually_primorialEnvelopingMajorant_correlationWitnessWithin
      (familySieveAuxiliaryLength rank) (familySieveAuxiliaryLength_two_le rank)
      (1 / 2) (by norm_num) (by norm_num)
  filter_upwards [hLinearForms, hCorrelation] with cutoff hLinearForms hCorrelation
  have hLevel : ∀ᶠ ambient : ℕ in atTop,
      2 ≤ sieveLevel (familySieveExponent rank) ambient :=
    (tendsto_sieveLevel_atTop (familySieveExponent_pos rank)).eventually_ge_atTop 2
  filter_upwards [hLinearForms, hCorrelation, hLevel,
      eventually_gt_atTop (rank + 2)] with ambient hLinearForms hCorrelation hLevel hLength
  intro residue hAmbient hResidue hCoprime
  let majorant : ZMod ambient → ℝ := envelopingMajorant (primorial cutoff) residue
    (sieveLevel (familySieveExponent rank) ambient)
  have hLinear : LinearFormsConditionWithin (familyRelativeBudget rank)
      error ambient hAmbient majorant := by
    have hAPLinear := hLinearForms hAmbient hResidue hCoprime
    intro arity forms family hFamily
    exact hAPLinear arity forms family {
      arity_le := hFamily.arity_le
      forms_le := hFamily.forms_le
      coefficients_bounded := hFamily.coefficients_bounded
      admissible_mod := hFamily.admissible_mod
    }
  have hOldCorrelation := hCorrelation hAmbient hResidue hCoprime
  obtain ⟨oldWitness⟩ := hOldCorrelation
  have hTerms : rank + 2 ≤
      (relativeBudget (familySieveAuxiliaryLength rank)
        (familySieveAuxiliaryLength_two_le rank)
        (1 / 2) (by norm_num) (by norm_num)).correlationTermCount :=
    (progressionLength_le_familySieveAuxiliaryLength rank).trans
      (familySieveAuxiliaryLength_le_auxiliaryCorrelationTermCount rank)
  refine {
    two_le_length := by omega
    length_lt_modulus := hLength
    error_nonnegative := hError.le
    majorant_nonnegative := fun value =>
      envelopingMajorant_nonnegative (primorial_pos cutoff) hLevel value
    normalized := ?_
    linear_forms := hLinear
    correlation := ?_ }
  · apply normalized_of_linearFormsConditionWithin hAmbient (by omega) majorant
      (by simp [familyRelativeBudget, apLinearFormsBudget]; omega)
      (by
        change 1 ≤ (rank + 2) * 2 ^ (rank + 2)
        exact Nat.mul_pos (by omega) (pow_pos (by omega) _))
      (by simp [familyRelativeBudget, apLinearFormsBudget]) hLinear
  · refine ⟨{
      witness := oldWitness.witness
      witness_nonnegative := oldWitness.witness_nonnegative
      witness_zero_le := oldWitness.witness_zero_le
      moment_le := ?_
      correlation_le := ?_ }⟩
    · intro exponent hExponentPositive hExponent
      simp [familyRelativeBudget, apLinearFormsBudget] at hExponent
      omega
    · intro terms hTermsPositive hTermsBound shifts
      exact oldWitness.correlation_le terms hTermsPositive
        (hTermsBound.trans hTerms) shifts

end

end Submission.APFamilySievePseudorandom
