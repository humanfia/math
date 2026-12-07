import Mathlib.Data.Nat.Factorization.Basic
import Submission.SieveShiftedEulerMomentExpansion

open scoped BigOperators

namespace Submission.SieveShiftedEulerNonzeroMoment

open Finset
open Submission.SieveShiftedEulerMomentExpansion

noncomputable def shiftedPairEulerMomentMainProduct
    (terms exponent : ℕ) (support : Finset ℕ) : ℝ :=
  ∏ prime ∈ support,
    (1 + shiftedPairEulerLocalMomentExcess terms exponent prime /
      (prime : ℝ))

lemma shiftedPairEulerMomentMainProduct_nonnegative
    (terms exponent : ℕ) (support : Finset ℕ) :
    0 ≤ shiftedPairEulerMomentMainProduct terms exponent support := by
  unfold shiftedPairEulerMomentMainProduct
  exact Finset.prod_nonneg fun prime hPrime =>
    add_nonneg (by norm_num)
      (div_nonneg
        (shiftedPairEulerLocalMomentExcess_nonnegative terms exponent prime)
        (by positivity))

lemma shiftedPairEulerMomentSubsetCoefficient_div_prod
    (terms exponent : ℕ) (subset : Finset ℕ) :
    shiftedPairEulerMomentSubsetCoefficient terms exponent subset /
        (subset.prod id : ℕ) =
      ∏ prime ∈ subset,
        shiftedPairEulerLocalMomentExcess terms exponent prime /
          (prime : ℝ) := by
  unfold shiftedPairEulerMomentSubsetCoefficient
  rw [Nat.cast_prod]
  exact (Finset.prod_div_distrib
    (fun prime => shiftedPairEulerLocalMomentExcess terms exponent prime)
    (fun prime => (prime : ℝ))).symm

theorem sum_subsetCoefficient_div_prod_eq_mainProduct
    (terms exponent : ℕ) (support : Finset ℕ) :
    (∑ subset ∈ support.powerset,
        shiftedPairEulerMomentSubsetCoefficient terms exponent subset /
          (subset.prod id : ℕ)) =
      shiftedPairEulerMomentMainProduct terms exponent support := by
  unfold shiftedPairEulerMomentMainProduct
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro subset hSubset
  exact shiftedPairEulerMomentSubsetCoefficient_div_prod
    terms exponent subset

lemma primeFinset_prod_positive
    (support : Finset ℕ) (hPrimes : ∀ prime ∈ support, prime.Prime) :
    0 < support.prod id := by
  exact Finset.prod_pos fun prime hPrime => (hPrimes prime hPrime).pos

theorem sum_Ioc_shiftedPairNaturalEulerProduct_pow_le
    {ambient terms exponent : ℕ} (hAmbient : 0 < ambient)
    (support : Finset ℕ) (hPrimes : ∀ prime ∈ support, prime.Prime) :
    (∑ value ∈ Ioc 0 (ambient - 1),
        shiftedPairNaturalEulerProduct terms support value ^ exponent) ≤
      (ambient : ℝ) *
        shiftedPairEulerMomentMainProduct terms exponent support := by
  calc
    (∑ value ∈ Ioc 0 (ambient - 1),
        shiftedPairNaturalEulerProduct terms support value ^ exponent) =
      ∑ value ∈ Ioc 0 (ambient - 1),
        ∑ subset ∈ support.powerset,
          shiftedPairEulerMomentSubsetCoefficient terms exponent subset *
            (if subset.prod id ∣ value then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro value hValue
      exact shiftedPairNaturalEulerProduct_pow_eq_subsetSum
        terms exponent support hPrimes value
    _ = ∑ subset ∈ support.powerset,
        shiftedPairEulerMomentSubsetCoefficient terms exponent subset *
          (((ambient - 1) / subset.prod id : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro subset hSubset
      rw [← Finset.mul_sum]
      rw [Finset.sum_boole]
      rw [Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ subset ∈ support.powerset,
        (ambient : ℝ) *
          (shiftedPairEulerMomentSubsetCoefficient terms exponent subset /
            (subset.prod id : ℕ)) := by
      apply Finset.sum_le_sum
      intro subset hSubset
      have hSubsetPrimes : ∀ prime ∈ subset, prime.Prime := by
        intro prime hPrime
        exact hPrimes prime (Finset.mem_powerset.mp hSubset hPrime)
      have hProductPositive : 0 < subset.prod id :=
        primeFinset_prod_positive subset hSubsetPrimes
      have hFloor :
          ((((ambient - 1) / subset.prod id : ℕ) : ℝ)) ≤
            (ambient : ℝ) / (subset.prod id : ℕ) := by
        calc
          ((((ambient - 1) / subset.prod id : ℕ) : ℝ)) ≤
              ((ambient - 1 : ℕ) : ℝ) / (subset.prod id : ℕ) :=
            Nat.cast_div_le
          _ ≤ (ambient : ℝ) / (subset.prod id : ℕ) := by
            apply div_le_div_of_nonneg_right
            · exact_mod_cast Nat.sub_le ambient 1
            · exact_mod_cast hProductPositive.le
      have hCoefficient :=
        shiftedPairEulerMomentSubsetCoefficient_nonnegative
          terms exponent subset
      calc
        shiftedPairEulerMomentSubsetCoefficient terms exponent subset *
            (((ambient - 1) / subset.prod id : ℕ) : ℝ) ≤
          shiftedPairEulerMomentSubsetCoefficient terms exponent subset *
            ((ambient : ℝ) / (subset.prod id : ℕ)) :=
          mul_le_mul_of_nonneg_left hFloor hCoefficient
        _ = (ambient : ℝ) *
            (shiftedPairEulerMomentSubsetCoefficient terms exponent subset /
              (subset.prod id : ℕ)) := by ring
    _ = (ambient : ℝ) *
        shiftedPairEulerMomentMainProduct terms exponent support := by
      rw [← Finset.mul_sum,
        sum_subsetCoefficient_div_prod_eq_mainProduct]

end Submission.SieveShiftedEulerNonzeroMoment
