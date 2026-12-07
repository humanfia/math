import Submission.SieveAllocationPrimorialSupport
import Submission.SieveShiftedCoprimeCenteredEnvelope
import Submission.SieveShiftedEulerMomentBound

open scoped BigOperators

namespace Submission.SieveShiftedCoprimeMomentTail

open Finset
open Submission.SieveAllocationPrimorialSupport
open Submission.SieveShiftedCoprimeCenteredEnvelope
open Submission.SieveShiftedEulerMomentBound
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerNonzeroMoment
open Submission.SieveSignedPrimeOuter

noncomputable def shiftedPairMomentReciprocalSquareTail
    (terms exponent cutoff : ℕ) : ℝ :=
  ∑' offset : ℕ,
    shiftedPairEulerMomentDecayConstant terms exponent *
      ((1 : ℝ) / ((offset + (cutoff + 1) : ℕ) : ℝ)) ^ 2

lemma summable_shiftedPairMomentReciprocalSquareTail
    (terms exponent cutoff : ℕ) :
    Summable fun offset : ℕ =>
      shiftedPairEulerMomentDecayConstant terms exponent *
        ((1 : ℝ) / ((offset + (cutoff + 1) : ℕ) : ℝ)) ^ 2 := by
  exact (summable_nat_add_iff (f := fun value : ℕ =>
    shiftedPairEulerMomentDecayConstant terms exponent *
      ((1 : ℝ) / value) ^ 2) (cutoff + 1)).mpr
        (summable_shiftedPairEulerMomentDecay terms exponent)

lemma shiftedPairMomentReciprocalSquareTail_nonnegative
    (terms exponent cutoff : ℕ) :
    0 ≤ shiftedPairMomentReciprocalSquareTail terms exponent cutoff := by
  unfold shiftedPairMomentReciprocalSquareTail
  exact tsum_nonneg fun offset => mul_nonneg
    (shiftedPairEulerMomentDecayConstant_nonnegative terms exponent)
    (sq_nonneg _)

lemma prime_of_mem_coprimeAssignmentPrimeRange
    {cutoff level terms prime : ℕ}
    (hPrime : prime ∈ coprimeAssignmentPrimeRange cutoff level terms) :
    prime.Prime := by
  have hRange := (mem_coprimeAssignmentPrimeRange.mp hPrime).1
  exact (Finset.mem_filter.mp hRange).2

theorem sum_shiftedPairEulerMomentDecay_le_tail
    (level terms exponent cutoff : ℕ) :
    (∑ prime ∈ coprimeAssignmentPrimeRange cutoff level terms,
        shiftedPairEulerMomentDecayConstant terms exponent *
          ((1 : ℝ) / prime) ^ 2) ≤
      shiftedPairMomentReciprocalSquareTail terms exponent cutoff := by
  let support := coprimeAssignmentPrimeRange cutoff level terms
  let offset := fun prime : ℕ => prime - (cutoff + 1)
  let series := fun index : ℕ =>
    shiftedPairEulerMomentDecayConstant terms exponent *
      ((1 : ℝ) / ((index + (cutoff + 1) : ℕ) : ℝ)) ^ 2
  have hOffsetInjective : Set.InjOn offset support := by
    intro first hFirst second hSecond hEqual
    have hFirstData := mem_coprimeAssignmentPrimeRange.mp hFirst
    have hSecondData := mem_coprimeAssignmentPrimeRange.mp hSecond
    have hFirstCutoff : cutoff < first :=
      cutoff_lt_of_prime_coprime_primorial
        (prime_of_mem_coprimeAssignmentPrimeRange hFirst) hFirstData.2
    have hSecondCutoff : cutoff < second :=
      cutoff_lt_of_prime_coprime_primorial
        (prime_of_mem_coprimeAssignmentPrimeRange hSecond) hSecondData.2
    dsimp only [offset] at hEqual
    omega
  calc
    (∑ prime ∈ coprimeAssignmentPrimeRange cutoff level terms,
        shiftedPairEulerMomentDecayConstant terms exponent *
          ((1 : ℝ) / prime) ^ 2) =
      ∑ prime ∈ support, series (offset prime) := by
        apply Finset.sum_congr rfl
        intro prime hPrime
        have hData := mem_coprimeAssignmentPrimeRange.mp hPrime
        have hCutoff : cutoff < prime :=
          cutoff_lt_of_prime_coprime_primorial
            (prime_of_mem_coprimeAssignmentPrimeRange hPrime) hData.2
        have hValue : offset prime + (cutoff + 1) = prime := by
          dsimp only [offset]
          omega
        simp only [series, hValue]
    _ = ∑ index ∈ support.image offset, series index := by
      rw [Finset.sum_image hOffsetInjective]
    _ ≤ ∑' index : ℕ, series index := by
      exact (summable_shiftedPairMomentReciprocalSquareTail
        terms exponent cutoff).sum_le_tsum (support.image offset) fun _ _ =>
          mul_nonneg
            (shiftedPairEulerMomentDecayConstant_nonnegative terms exponent)
            (sq_nonneg _)
    _ = shiftedPairMomentReciprocalSquareTail terms exponent cutoff := rfl

theorem shiftedPairEulerMomentMainProduct_coprime_sub_one_le_exp_tail_sub_one
    (level terms exponent cutoff : ℕ) :
    shiftedPairEulerMomentMainProduct terms exponent
          (coprimeAssignmentPrimeRange cutoff level terms) - 1 ≤
      Real.exp (shiftedPairMomentReciprocalSquareTail
        terms exponent cutoff) - 1 := by
  let support := coprimeAssignmentPrimeRange cutoff level terms
  have hLocalProduct :
      shiftedPairEulerMomentMainProduct terms exponent support ≤
        ∏ prime ∈ support,
          (1 + shiftedPairEulerMomentDecayConstant terms exponent *
            ((1 : ℝ) / prime) ^ 2) := by
    unfold shiftedPairEulerMomentMainProduct
    apply Finset.prod_le_prod₀
    · intro prime hPrime
      exact add_nonneg (by norm_num)
        (div_nonneg
          (shiftedPairEulerLocalMomentExcess_nonnegative terms exponent prime)
          (by positivity))
    · intro prime hPrime
      simpa only [add_comm] using add_le_add_left
        (shiftedPairEulerLocalMomentExcess_div_le_inv_sq
          terms exponent (prime_of_mem_coprimeAssignmentPrimeRange hPrime)) 1
  have hProduct := Real.prod_one_add_le_exp_sum support
    (f := fun prime =>
      shiftedPairEulerMomentDecayConstant terms exponent *
        ((1 : ℝ) / prime) ^ 2)
    (fun prime => mul_nonneg
      (shiftedPairEulerMomentDecayConstant_nonnegative terms exponent)
      (sq_nonneg _))
  have hSum := sum_shiftedPairEulerMomentDecay_le_tail
    level terms exponent cutoff
  exact sub_le_sub_right
    (hLocalProduct.trans <| hProduct.trans <|
      Real.exp_le_exp.mpr hSum) 1

end Submission.SieveShiftedCoprimeMomentTail
