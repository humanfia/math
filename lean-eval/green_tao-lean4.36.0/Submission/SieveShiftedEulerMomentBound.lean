import Mathlib.Analysis.PSeries
import Submission.SieveShiftedEulerNonzeroMoment

open scoped BigOperators

namespace Submission.SieveShiftedEulerMomentBound

open Finset
open Submission.SieveAllocationPrimeDecay
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerNonzeroMoment

noncomputable def shiftedPairEulerMomentDecayConstant
    (terms exponent : ℕ) : ℝ :=
  (exponent : ℝ) *
    (1 + normalizedAllocationLocalWeightConstant terms) ^ exponent *
      normalizedAllocationLocalWeightConstant terms

lemma shiftedPairEulerMomentDecayConstant_nonnegative
    (terms exponent : ℕ) :
    0 ≤ shiftedPairEulerMomentDecayConstant terms exponent := by
  unfold shiftedPairEulerMomentDecayConstant
  exact mul_nonneg
    (mul_nonneg (by positivity)
      (pow_nonneg (add_nonneg (by norm_num)
        (normalizedAllocationLocalWeightConstant_nonnegative terms)) _))
    (normalizedAllocationLocalWeightConstant_nonnegative terms)

theorem shiftedPairEulerLocalMomentExcess_le
    (terms exponent : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    shiftedPairEulerLocalMomentExcess terms exponent prime ≤
      shiftedPairEulerMomentDecayConstant terms exponent /
        (prime : ℝ) := by
  let constant := normalizedAllocationLocalWeightConstant terms
  let localFactor := 1 + constant * ((1 : ℝ) / prime)
  let bound := 1 + constant
  have hConstant : 0 ≤ constant :=
    normalizedAllocationLocalWeightConstant_nonnegative terms
  have hPrimeOne : (1 : ℝ) ≤ prime := by
    exact_mod_cast hPrime.one_le
  have hReciprocal : (1 : ℝ) / prime ≤ 1 := by
    exact (div_le_one (by positivity)).mpr hPrimeOne
  have hLocalNonnegative : 0 ≤ localFactor := by
    dsimp only [localFactor]
    positivity
  have hLocalBound : localFactor ≤ bound := by
    dsimp only [localFactor, bound]
    simpa [mul_one, add_comm] using add_le_add_left
      (mul_le_mul_of_nonneg_left hReciprocal hConstant) 1
  have hBoundOne : 1 ≤ bound := by
    dsimp only [bound]
    exact le_add_of_nonneg_right hConstant
  have hPowerBound : ∀ index ∈ Finset.range exponent,
      localFactor ^ index ≤ bound ^ exponent := by
    intro index hIndex
    exact (pow_le_pow_left₀ hLocalNonnegative hLocalBound index).trans
      (pow_le_pow_right₀ hBoundOne (Nat.le_of_lt (Finset.mem_range.mp hIndex)))
  have hGeomBound :
      (∑ index ∈ Finset.range exponent, localFactor ^ index) ≤
        (exponent : ℝ) * bound ^ exponent := by
    calc
      (∑ index ∈ Finset.range exponent, localFactor ^ index) ≤
          ∑ _index ∈ Finset.range exponent, bound ^ exponent :=
        Finset.sum_le_sum hPowerBound
      _ = (exponent : ℝ) * bound ^ exponent := by simp
  unfold shiftedPairEulerLocalMomentExcess
    shiftedPairEulerMomentDecayConstant
  change localFactor ^ exponent - 1 ≤
    ((exponent : ℝ) * bound ^ exponent * constant) / (prime : ℝ)
  calc
    localFactor ^ exponent - 1 =
        (∑ index ∈ Finset.range exponent, localFactor ^ index) *
          (localFactor - 1) := (geom_sum_mul localFactor exponent).symm
    _ =
        (∑ index ∈ Finset.range exponent, localFactor ^ index) *
          (constant * ((1 : ℝ) / prime)) := by
      dsimp only [localFactor]
      ring
    _ ≤ ((exponent : ℝ) * bound ^ exponent) *
        (constant * ((1 : ℝ) / prime)) := by
      exact mul_le_mul_of_nonneg_right hGeomBound
        (mul_nonneg hConstant (by positivity))
    _ = ((exponent : ℝ) * bound ^ exponent * constant) /
        (prime : ℝ) := by ring

theorem shiftedPairEulerLocalMomentExcess_div_le_inv_sq
    (terms exponent : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    shiftedPairEulerLocalMomentExcess terms exponent prime /
        (prime : ℝ) ≤
      shiftedPairEulerMomentDecayConstant terms exponent *
        ((1 : ℝ) / prime) ^ 2 := by
  have hPrimeNonnegative : (0 : ℝ) ≤ prime := by positivity
  calc
    shiftedPairEulerLocalMomentExcess terms exponent prime /
        (prime : ℝ) ≤
      (shiftedPairEulerMomentDecayConstant terms exponent / (prime : ℝ)) /
        (prime : ℝ) := by
      exact div_le_div_of_nonneg_right
        (shiftedPairEulerLocalMomentExcess_le terms exponent hPrime)
        hPrimeNonnegative
    _ = shiftedPairEulerMomentDecayConstant terms exponent *
        ((1 : ℝ) / prime) ^ 2 := by ring

noncomputable def shiftedPairEulerMomentBound
    (terms exponent : ℕ) : ℝ :=
  Real.exp (∑' value : ℕ,
    shiftedPairEulerMomentDecayConstant terms exponent *
      ((1 : ℝ) / value) ^ 2)

lemma summable_shiftedPairEulerMomentDecay
    (terms exponent : ℕ) :
    Summable fun value : ℕ =>
      shiftedPairEulerMomentDecayConstant terms exponent *
        ((1 : ℝ) / value) ^ 2 := by
  have hSeries : Summable fun value : ℕ => ((value : ℝ) ^ 2)⁻¹ :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  simpa only [one_div, inv_pow] using
    hSeries.mul_left (shiftedPairEulerMomentDecayConstant terms exponent)

lemma shiftedPairEulerMomentBound_positive (terms exponent : ℕ) :
    0 < shiftedPairEulerMomentBound terms exponent := by
  unfold shiftedPairEulerMomentBound
  exact Real.exp_pos _

theorem shiftedPairEulerMomentMainProduct_le_bound
    (terms exponent : ℕ) (support : Finset ℕ)
    (hPrimes : ∀ prime ∈ support, prime.Prime) :
    shiftedPairEulerMomentMainProduct terms exponent support ≤
      shiftedPairEulerMomentBound terms exponent := by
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
      simpa [add_comm] using add_le_add_left
        (shiftedPairEulerLocalMomentExcess_div_le_inv_sq
          terms exponent (hPrimes prime hPrime)) 1
  have hProduct := Real.prod_one_add_le_exp_sum support
    (f := fun prime =>
      shiftedPairEulerMomentDecayConstant terms exponent *
        ((1 : ℝ) / prime) ^ 2)
    (fun prime => mul_nonneg
      (shiftedPairEulerMomentDecayConstant_nonnegative terms exponent)
      (sq_nonneg _))
  have hSum := (summable_shiftedPairEulerMomentDecay terms exponent).sum_le_tsum
    support (fun value hValue => mul_nonneg
      (shiftedPairEulerMomentDecayConstant_nonnegative terms exponent)
      (sq_nonneg _))
  exact hLocalProduct.trans <| hProduct.trans <| by
    unfold shiftedPairEulerMomentBound
    exact Real.exp_le_exp.mpr hSum

end Submission.SieveShiftedEulerMomentBound
