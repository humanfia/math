import Submission.SieveLattice
import Submission.SieveShiftedEulerMomentBound

open scoped BigOperators

namespace Submission.SieveShiftedEulerZModMoment

open Finset
open Submission.FiniteAverage
open Submission.SieveLattice
open Submission.SieveShiftedEulerMomentBound
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerNonzeroMoment
open Submission.SieveShiftedEulerSeparation
open Submission.SieveSignedPrimeOuter

theorem shiftedPairCollisionEulerProduct_eq_natural
    {ambient : ℕ} (level terms : ℕ) (first second : ZMod ambient) :
    shiftedPairCollisionEulerProduct level terms first second =
      shiftedPairNaturalEulerProduct terms
        (assignmentPrimeRange level terms)
        (Submission.SieveShiftedFamilyLocal.shiftRepresentativeDifference
          first second) := by
  rfl

theorem zmodAverage_shiftedPairNaturalEulerProduct_pow_le
    {ambient terms exponent : ℕ} (hAmbient : 0 < ambient)
    (support : Finset ℕ) (hPrimes : ∀ prime ∈ support, prime.Prime) :
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedPairNaturalEulerProduct terms support difference.val ^ exponent) ≤
      shiftedPairNaturalEulerProduct terms support 0 ^ exponent /
          (ambient : ℝ) +
        shiftedPairEulerMomentBound terms exponent := by
  rw [zmodAverage_val_eq_natIntervalAverage hAmbient
    (fun value => shiftedPairNaturalEulerProduct
      terms support value ^ exponent)]
  unfold natIntervalAverage
  have hRange : Finset.range ambient =
      insert 0 (Ioc 0 (ambient - 1)) := by
    ext value
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hRange, Finset.sum_insert (by simp)]
  have hNonzero := sum_Ioc_shiftedPairNaturalEulerProduct_pow_le
    (terms := terms) (exponent := exponent) hAmbient support hPrimes
  have hUniform := shiftedPairEulerMomentMainProduct_le_bound
    terms exponent support hPrimes
  have hNonzeroBound :
      (∑ value ∈ Ioc 0 (ambient - 1),
          shiftedPairNaturalEulerProduct terms support value ^ exponent) ≤
        (ambient : ℝ) * shiftedPairEulerMomentBound terms exponent :=
    hNonzero.trans
      (mul_le_mul_of_nonneg_left hUniform (by positivity))
  calc
    (shiftedPairNaturalEulerProduct terms support 0 ^ exponent +
        ∑ value ∈ Ioc 0 (ambient - 1),
          shiftedPairNaturalEulerProduct terms support value ^ exponent) /
        (ambient : ℝ) ≤
      (shiftedPairNaturalEulerProduct terms support 0 ^ exponent +
        (ambient : ℝ) * shiftedPairEulerMomentBound terms exponent) /
          (ambient : ℝ) := by
      exact div_le_div_of_nonneg_right
        (by linarith [hNonzeroBound]) (by positivity)
    _ = shiftedPairNaturalEulerProduct terms support 0 ^ exponent /
          (ambient : ℝ) +
        shiftedPairEulerMomentBound terms exponent := by
      field_simp

end Submission.SieveShiftedEulerZModMoment
