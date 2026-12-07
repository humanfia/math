import Mathlib.NumberTheory.Chebyshev
import Submission.SieveAllocationEulerTailRate

open scoped BigOperators

namespace Submission.SievePrimorialReciprocalSum

open Finset
open Submission.SieveSelbergEulerProductBound

noncomputable def primeReciprocalSum (cutoff : ℕ) : ℝ :=
  ∑ prime ∈ cutoff.primesLE, (prime : ℝ)⁻¹

lemma primeReciprocalSum_nonnegative (cutoff : ℕ) :
    0 ≤ primeReciprocalSum cutoff := by
  unfold primeReciprocalSum
  positivity

lemma primeReciprocalSum_succ (cutoff : ℕ) :
    primeReciprocalSum (cutoff + 1) =
      primeReciprocalSum cutoff +
        if (cutoff + 1).Prime then ((cutoff + 1 : ℕ) : ℝ)⁻¹ else 0 := by
  by_cases hPrime : (cutoff + 1).Prime
  · simp [primeReciprocalSum, Nat.primesLE_succ, hPrime,
      Finset.sum_insert (Nat.notMem_primesLE cutoff), add_comm]
  · simp [primeReciprocalSum, Nat.primesLE_succ, hPrime]

lemma primeCounting_succ_cast (cutoff : ℕ) :
    ((Nat.primeCounting (cutoff + 1) : ℕ) : ℝ) =
      Nat.primeCounting cutoff + if (cutoff + 1).Prime then 1 else 0 := by
  have hCard : Nat.primeCounting (cutoff + 1) =
      Nat.primeCounting cutoff + if (cutoff + 1).Prime then 1 else 0 := by
    rw [← Nat.primesLE_card_eq_primeCounting,
      ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ]
    by_cases hPrime : (cutoff + 1).Prime
    · simp [hPrime,
        Finset.card_insert_of_notMem (Nat.notMem_primesLE cutoff)]
    · simp [hPrime]
  exact_mod_cast hCard

theorem primeReciprocalSum_eq_partialSummation (cutoff : ℕ) :
    primeReciprocalSum cutoff =
      (Nat.primeCounting cutoff : ℝ) / (cutoff + 1) +
        ∑ index ∈ Finset.Icc 1 cutoff,
          (Nat.primeCounting index : ℝ) /
            ((index : ℝ) * (index + 1)) := by
  induction cutoff with
  | zero =>
      simp [primeReciprocalSum]
  | succ cutoff inductionHypothesis =>
      rw [primeReciprocalSum_succ, Finset.sum_Icc_succ_top (by omega),
        inductionHypothesis]
      have hCount := primeCounting_succ_cast cutoff
      by_cases hPrime : (cutoff + 1).Prime
      · rw [if_pos hPrime]
        simp [hPrime] at hCount
        rw [hCount]
        push_cast
        have hPositive : (0 : ℝ) < cutoff + 1 := by positivity
        have hPositive' : (0 : ℝ) < cutoff + 2 := by positivity
        field_simp
        ring
      · rw [if_neg hPrime]
        simp [hPrime] at hCount
        rw [hCount]
        push_cast
        have hPositive : (0 : ℝ) < cutoff + 1 := by positivity
        have hPositive' : (0 : ℝ) < cutoff + 2 := by positivity
        field_simp
        ring

lemma reciprocalEulerExceptionalNorm_primorial (cutoff : ℕ) :
    reciprocalEulerExceptionalNorm (primorial cutoff) =
      ∏ prime ∈ cutoff.primesLE, (1 + (prime : ℝ)⁻¹) := by
  rw [reciprocalEulerExceptionalNorm, primeFactors_primorial]

end Submission.SievePrimorialReciprocalSum
