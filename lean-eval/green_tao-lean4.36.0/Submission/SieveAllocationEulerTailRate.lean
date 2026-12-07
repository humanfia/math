import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Submission.SieveAllocationEulerTail

open scoped BigOperators

namespace Submission.SieveAllocationEulerTailRate

open MeasureTheory Set
open Submission.SieveAllocationCoprimeOuter
open Submission.SieveAllocationEulerTail
open Submission.SieveAllocationPrimeDecay
open Submission.SieveSignedPrimeOuter

lemma rpow_neg_two_eq_inv_sq (value : ℝ) (hValue : 0 ≤ value) :
    value ^ (-2 : ℝ) = ((1 : ℝ) / value) ^ 2 := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hValue,
    Real.rpow_two, one_div, inv_pow]

theorem raw_reciprocalSquareTail_le_inv
    {cutoff : ℕ} (hCutoff : 0 < cutoff) :
    (∑' offset : ℕ,
        ((1 : ℝ) / ((offset + (cutoff + 1) : ℕ) : ℝ)) ^ 2) ≤
      (cutoff : ℝ)⁻¹ := by
  let integrand := fun value : ℝ => value ^ (-2 : ℝ)
  have hAntitone : AntitoneOn integrand (Set.Ici (cutoff : ℝ)) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)).mono
    intro value hValue
    exact (Nat.cast_pos.mpr hCutoff).trans_le (Set.mem_Ici.mp hValue)
  have hIntegrable : IntegrableOn integrand (Set.Ioi (cutoff : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (Nat.cast_pos.mpr hCutoff)
  have hNonnegative : ∀ value ∈ Set.Ioi (cutoff : ℝ), 0 ≤ integrand value := by
    intro value hValue
    exact Real.rpow_nonneg
      (le_of_lt ((Nat.cast_pos.mpr hCutoff).trans hValue)) _
  have hBound := hAntitone.tsum_comp_add_le_integral
    cutoff hIntegrable hNonnegative
  have hIntegral :
      (∫ value : ℝ in Set.Ioi (cutoff : ℝ), integrand value) =
        (cutoff : ℝ)⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (Nat.cast_pos.mpr hCutoff),
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  rw [hIntegral] at hBound
  convert hBound using 1
  apply tsum_congr
  intro offset
  exact (rpow_neg_two_eq_inv_sq _ (Nat.cast_nonneg _)).symm

theorem allocationReciprocalSquareTail_le_inv
    (forms : ℕ) {cutoff : ℕ} (hCutoff : 0 < cutoff) :
    allocationReciprocalSquareTail forms cutoff ≤
      normalizedAllocationLocalWeightConstant forms * (cutoff : ℝ)⁻¹ := by
  rw [allocationReciprocalSquareTail, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (raw_reciprocalSquareTail_le_inv hCutoff)
    (normalizedAllocationLocalWeightConstant_nonnegative forms)

lemma exp_sub_one_le_two_mul_of_nonnegative_of_le_one
    {value : ℝ} (hValueNonnegative : 0 ≤ value) (hValueOne : value ≤ 1) :
    Real.exp value - 1 ≤ 2 * value := by
  have hBound := Real.abs_exp_sub_one_le
    (x := value) (by simpa [abs_of_nonneg hValueNonnegative] using hValueOne)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hValueNonnegative)),
    abs_of_nonneg hValueNonnegative] at hBound
  exact hBound

theorem exp_allocationReciprocalSquareTail_sub_one_le
    (forms : ℕ) {cutoff : ℕ} (hCutoff : 0 < cutoff)
    (hConstantCutoff :
      normalizedAllocationLocalWeightConstant forms ≤ cutoff) :
    Real.exp (allocationReciprocalSquareTail forms cutoff) - 1 ≤
      2 * normalizedAllocationLocalWeightConstant forms * (cutoff : ℝ)⁻¹ := by
  have hTailRate := allocationReciprocalSquareTail_le_inv forms hCutoff
  have hCutoffReal : (0 : ℝ) < cutoff := Nat.cast_pos.mpr hCutoff
  have hTailOne : allocationReciprocalSquareTail forms cutoff ≤ 1 := by
    calc
      allocationReciprocalSquareTail forms cutoff ≤
          normalizedAllocationLocalWeightConstant forms * (cutoff : ℝ)⁻¹ :=
        hTailRate
      _ ≤ 1 := by
        rw [mul_inv_le_iff₀ hCutoffReal]
        simpa using hConstantCutoff
  calc
    Real.exp (allocationReciprocalSquareTail forms cutoff) - 1 ≤
        2 * allocationReciprocalSquareTail forms cutoff :=
      exp_sub_one_le_two_mul_of_nonnegative_of_le_one
        (allocationReciprocalSquareTail_nonnegative forms cutoff) hTailOne
    _ ≤ 2 * (normalizedAllocationLocalWeightConstant forms * (cutoff : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hTailRate (by norm_num)
    _ = 2 * normalizedAllocationLocalWeightConstant forms * (cutoff : ℝ)⁻¹ := by
      ring

theorem coprimeAllocationEulerProduct_sub_one_le_inv
    (level forms : ℕ) {cutoff : ℕ} (hCutoff : 0 < cutoff)
    (hConstantCutoff :
      normalizedAllocationLocalWeightConstant forms ≤ cutoff) :
    (∏ prime ∈ assignmentPrimeRange level forms,
        (1 + coprimeAllocationPrimeDecayWeight
          (primorial cutoff) forms prime)) - 1 ≤
      2 * normalizedAllocationLocalWeightConstant forms * (cutoff : ℝ)⁻¹ := by
  exact (coprimeAllocationEulerProduct_sub_one_le_exp_tail_sub_one
    level forms cutoff).trans
      (exp_allocationReciprocalSquareTail_sub_one_le
        forms hCutoff hConstantCutoff)

end Submission.SieveAllocationEulerTailRate
