import Mathlib.Order.Filter.AtTopBot.Basic
import Submission.SieveAllocationPrimorialSupport

open scoped BigOperators Topology

namespace Submission.SieveAllocationEulerTail

open Finset Filter
open Submission.SieveAllocationCoprimeOuter
open Submission.SieveAllocationPrimeDecay
open Submission.SieveAllocationPrimorialSupport
open Submission.SieveAllocationSubsetOuter
open Submission.SieveSignedPrimeOuter

noncomputable def allocationReciprocalSquareTail
    (forms cutoff : ℕ) : ℝ :=
  ∑' offset : ℕ, normalizedAllocationLocalWeightConstant forms *
    ((1 : ℝ) / ((offset + (cutoff + 1) : ℕ) : ℝ)) ^ 2

lemma summable_allocationReciprocalSquareTail (forms cutoff : ℕ) :
    Summable fun offset : ℕ => normalizedAllocationLocalWeightConstant forms *
      ((1 : ℝ) / ((offset + (cutoff + 1) : ℕ) : ℝ)) ^ 2 := by
  have hSeries : Summable fun value : ℕ => ((value : ℝ) ^ 2)⁻¹ :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hScaled : Summable fun value : ℕ =>
      normalizedAllocationLocalWeightConstant forms *
        ((1 : ℝ) / value) ^ 2 := by
    simpa only [one_div, inv_pow] using
      hSeries.mul_left (normalizedAllocationLocalWeightConstant forms)
  exact
    (summable_nat_add_iff (f := fun value : ℕ =>
      normalizedAllocationLocalWeightConstant forms *
        ((1 : ℝ) / value) ^ 2) (cutoff + 1)).mpr hScaled

lemma allocationReciprocalSquareTail_nonnegative (forms cutoff : ℕ) :
    0 ≤ allocationReciprocalSquareTail forms cutoff := by
  unfold allocationReciprocalSquareTail
  exact tsum_nonneg fun _ => mul_nonneg
    (normalizedAllocationLocalWeightConstant_nonnegative forms) (sq_nonneg _)

theorem tendsto_allocationReciprocalSquareTail (forms : ℕ) :
    Tendsto (allocationReciprocalSquareTail forms) atTop (𝓝 0) := by
  let series := fun value : ℕ => normalizedAllocationLocalWeightConstant forms *
    ((1 : ℝ) / value) ^ 2
  have hTail := tendsto_sum_nat_add series
  have hShift := hTail.comp (tendsto_add_atTop_nat 1)
  have hTailEq : allocationReciprocalSquareTail forms =
      fun cutoff => ∑' offset : ℕ, series (offset + (cutoff + 1)) := by
    funext cutoff
    rfl
  rw [hTailEq]
  change Tendsto (fun cutoff => ∑' offset : ℕ,
    series (offset + (cutoff + 1))) atTop (𝓝 0) at hShift
  exact hShift

lemma coprimeAllocationPrimeDecayWeight_le_unfiltered
    (wModulus forms prime : ℕ) :
    coprimeAllocationPrimeDecayWeight wModulus forms prime ≤
      allocationPrimeDecayWeight forms prime := by
  unfold coprimeAllocationPrimeDecayWeight
  split_ifs
  · exact le_rfl
  · exact allocationPrimeDecayWeight_nonnegative forms prime

theorem sum_coprimeAllocationPrimeDecayWeight_le_tail
    (level forms cutoff : ℕ) :
    (∑ prime ∈ assignmentPrimeRange level forms,
        coprimeAllocationPrimeDecayWeight (primorial cutoff) forms prime) ≤
      allocationReciprocalSquareTail forms cutoff := by
  let selected := (assignmentPrimeRange level forms).filter fun prime => cutoff < prime
  let offset := fun prime : ℕ => prime - (cutoff + 1)
  let series := fun index : ℕ => normalizedAllocationLocalWeightConstant forms *
    ((1 : ℝ) / ((index + (cutoff + 1) : ℕ) : ℝ)) ^ 2
  have hFiltered :
      (∑ prime ∈ assignmentPrimeRange level forms,
          coprimeAllocationPrimeDecayWeight (primorial cutoff) forms prime) =
        ∑ prime ∈ selected,
          coprimeAllocationPrimeDecayWeight (primorial cutoff) forms prime := by
    rw [show selected = (assignmentPrimeRange level forms).filter
      (fun prime => cutoff < prime) by rfl, Finset.sum_filter]
    symm
    apply Finset.sum_congr rfl
    intro prime hPrime
    by_cases hCutoff : cutoff < prime
    · simp [hCutoff]
    · have hPrimeNat : prime.Prime := (Finset.mem_filter.mp hPrime).2
      have hPrimeLe : prime ≤ cutoff := by omega
      simp [hCutoff,
        coprimeAllocationPrimeDecayWeight_eq_zero_of_le_cutoff hPrimeNat hPrimeLe]
  have hOffsetInjective : Set.InjOn offset selected := by
    intro first hFirst second hSecond hEqual
    have hFirstCutoff : cutoff < first := (Finset.mem_filter.mp hFirst).2
    have hSecondCutoff : cutoff < second := (Finset.mem_filter.mp hSecond).2
    dsimp only [offset] at hEqual
    omega
  rw [hFiltered]
  calc
    (∑ prime ∈ selected,
        coprimeAllocationPrimeDecayWeight (primorial cutoff) forms prime) ≤
      ∑ prime ∈ selected, series (offset prime) := by
        apply Finset.sum_le_sum
        intro prime hPrime
        have hCutoff : cutoff < prime := (Finset.mem_filter.mp hPrime).2
        have hValue : offset prime + (cutoff + 1) = prime := by
          dsimp only [offset]
          omega
        rw [show series (offset prime) = allocationPrimeDecayWeight forms prime by
          simp only [series, allocationPrimeDecayWeight, hValue]]
        exact coprimeAllocationPrimeDecayWeight_le_unfiltered
          (primorial cutoff) forms prime
    _ = ∑ index ∈ selected.image offset, series index := by
      rw [Finset.sum_image hOffsetInjective]
    _ ≤ ∑' index : ℕ, series index := by
      exact (summable_allocationReciprocalSquareTail forms cutoff).sum_le_tsum
        (selected.image offset) fun _ _ => mul_nonneg
          (normalizedAllocationLocalWeightConstant_nonnegative forms) (sq_nonneg _)
    _ = allocationReciprocalSquareTail forms cutoff := rfl

theorem coprimeAllocationEulerProduct_sub_one_le_exp_tail_sub_one
    (level forms cutoff : ℕ) :
    (∏ prime ∈ assignmentPrimeRange level forms,
        (1 + coprimeAllocationPrimeDecayWeight
          (primorial cutoff) forms prime)) - 1 ≤
      Real.exp (allocationReciprocalSquareTail forms cutoff) - 1 := by
  have hProduct := Real.prod_one_add_le_exp_sum
    (assignmentPrimeRange level forms)
    (fun prime => coprimeAllocationPrimeDecayWeight_nonnegative
      (primorial cutoff) forms prime)
  have hSum := sum_coprimeAllocationPrimeDecayWeight_le_tail level forms cutoff
  exact sub_le_sub_right (hProduct.trans (Real.exp_le_exp.mpr hSum)) 1

theorem exists_cutoff_exp_allocationReciprocalSquareTail_sub_one_lt
    (forms : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∃ cutoff : ℕ,
      Real.exp (allocationReciprocalSquareTail forms cutoff) - 1 < tolerance := by
  have hTendsto : Tendsto
      (fun cutoff => Real.exp (allocationReciprocalSquareTail forms cutoff) - 1)
      atTop (𝓝 0) := by
    simpa using (((Real.continuous_exp.tendsto 0).comp
      (tendsto_allocationReciprocalSquareTail forms)).sub_const 1)
  exact ((tendsto_order.mp hTendsto).2 tolerance hTolerance).exists

end Submission.SieveAllocationEulerTail
