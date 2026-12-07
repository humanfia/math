import Mathlib.Analysis.PSeries
import Submission.SieveShiftedEulerSeparation

open scoped BigOperators

namespace Submission.SieveShiftedEulerDivisorEnvelope

open Finset
open Submission.SieveAllocationPrimeDecay
open Submission.SieveShiftedEulerSeparation
open Submission.SieveSignedPrimeOuter

noncomputable def shiftedGenericDecayEulerBound (terms : ℕ) : ℝ :=
  Real.exp (∑' value : ℕ,
    normalizedAllocationLocalWeightConstant terms *
      ((1 : ℝ) / value) ^ 2)

lemma summable_shiftedGenericDecayWeight (terms : ℕ) :
    Summable fun value : ℕ =>
      normalizedAllocationLocalWeightConstant terms *
        ((1 : ℝ) / value) ^ 2 := by
  have hSeries : Summable fun value : ℕ => ((value : ℝ) ^ 2)⁻¹ :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  simpa only [one_div, inv_pow] using
    hSeries.mul_left (normalizedAllocationLocalWeightConstant terms)

lemma shiftedGenericDecayEulerBound_positive (terms : ℕ) :
    0 < shiftedGenericDecayEulerBound terms := by
  unfold shiftedGenericDecayEulerBound
  exact Real.exp_pos _

theorem shiftedGenericDecayEulerProduct_le_bound (level terms : ℕ) :
    shiftedGenericDecayEulerProduct level terms ≤
      shiftedGenericDecayEulerBound terms := by
  have hProduct := Real.prod_one_add_le_exp_sum
    (assignmentPrimeRange level terms)
    (f := fun prime => normalizedAllocationLocalWeightConstant terms *
      ((1 : ℝ) / prime) ^ 2)
    (fun prime => mul_nonneg
      (normalizedAllocationLocalWeightConstant_nonnegative terms) (sq_nonneg _))
  have hSum := (summable_shiftedGenericDecayWeight terms).sum_le_tsum
    (assignmentPrimeRange level terms)
    (fun value hValue => mul_nonneg
      (normalizedAllocationLocalWeightConstant_nonnegative terms) (sq_nonneg _))
  simpa [shiftedGenericDecayEulerProduct, shiftedGenericDecayEulerBound] using
    hProduct.trans (Real.exp_le_exp.mpr hSum)

noncomputable def shiftedPairCollisionDivisorEnvelope
    (terms difference : ℕ) : ℝ :=
  ∏ prime ∈ difference.primeFactors,
    (1 + normalizedAllocationLocalWeightConstant terms *
      ((1 : ℝ) / prime))

lemma shiftedPairCollisionDivisorEnvelope_nonnegative
    (terms difference : ℕ) :
    0 ≤ shiftedPairCollisionDivisorEnvelope terms difference := by
  unfold shiftedPairCollisionDivisorEnvelope
  exact Finset.prod_nonneg fun prime hPrime =>
    add_nonneg (by norm_num)
      (mul_nonneg (normalizedAllocationLocalWeightConstant_nonnegative terms)
        (by positivity))

lemma one_le_shiftedPairCollisionDivisorEnvelope
    (terms difference : ℕ) :
    1 ≤ shiftedPairCollisionDivisorEnvelope terms difference := by
  unfold shiftedPairCollisionDivisorEnvelope
  exact Finset.one_le_prod₀ fun prime hPrime =>
    le_add_of_nonneg_right
      (mul_nonneg (normalizedAllocationLocalWeightConstant_nonnegative terms)
        (by positivity))

theorem shiftedPairCollisionEulerProduct_le_divisorEnvelope_of_ne_zero
    {ambient : ℕ} (level terms : ℕ) (first second : ZMod ambient)
    (hDifference :
      Submission.SieveShiftedFamilyLocal.shiftRepresentativeDifference
        first second ≠ 0) :
    shiftedPairCollisionEulerProduct level terms first second ≤
      shiftedPairCollisionDivisorEnvelope terms
        (Submission.SieveShiftedFamilyLocal.shiftRepresentativeDifference
          first second) := by
  let difference :=
    Submission.SieveShiftedFamilyLocal.shiftRepresentativeDifference first second
  let selected := (assignmentPrimeRange level terms).filter
    fun prime => prime ∣ difference
  have hProductFilter :
      shiftedPairCollisionEulerProduct level terms first second =
        ∏ prime ∈ selected,
          (1 + normalizedAllocationLocalWeightConstant terms *
            ((1 : ℝ) / prime)) := by
    unfold shiftedPairCollisionEulerProduct
    dsimp only [selected, difference]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro prime hPrime
    by_cases hDivides : prime ∣
        Submission.SieveShiftedFamilyLocal.shiftRepresentativeDifference
          first second
    · simp [hDivides]
    · simp [hDivides]
  have hSelectedSubset : selected ⊆ difference.primeFactors := by
    intro prime hPrime
    have hData := Finset.mem_filter.mp hPrime
    have hPrimeValue : prime.Prime := by
      have hPrimeRange := hData.1
      change prime ∈ (Icc 2 (level ^ (2 * terms))).filter Nat.Prime at hPrimeRange
      exact (Finset.mem_filter.mp hPrimeRange).2
    exact hPrimeValue.mem_primeFactors hData.2 hDifference
  rw [hProductFilter]
  unfold shiftedPairCollisionDivisorEnvelope
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hSelectedSubset
  · intro prime hPrime
    exact add_nonneg (by norm_num)
      (mul_nonneg (normalizedAllocationLocalWeightConstant_nonnegative terms)
        (by positivity))
  · intro prime hPrime hNotSelected
    exact le_add_of_nonneg_right
      (mul_nonneg (normalizedAllocationLocalWeightConstant_nonnegative terms)
        (by positivity))

end Submission.SieveShiftedEulerDivisorEnvelope
