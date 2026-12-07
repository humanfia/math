import Submission.SieveShiftedEulerDivisorEnvelope

open scoped BigOperators

namespace Submission.SieveShiftedEulerMomentExpansion

open Finset
open Submission.SieveAllocationPrimeDecay

theorem primeFinset_prod_dvd_iff
    (support : Finset ℕ) (hPrimes : ∀ prime ∈ support, prime.Prime)
    (value : ℕ) :
    support.prod id ∣ value ↔ ∀ prime ∈ support, prime ∣ value := by
  classical
  induction support using Finset.induction_on with
  | empty => simp
  | @insert prime support hPrimeSupport ih =>
      have hPrime : prime.Prime := hPrimes prime (by simp)
      have hSupportPrimes : ∀ other ∈ support, other.Prime := by
        intro other hOther
        exact hPrimes other (by simp [hOther])
      have hCoprime : prime.Coprime (support.prod id) := by
        rw [hPrime.coprime_iff_not_dvd]
        intro hDivides
        obtain ⟨other, hOther, hPrimeOther⟩ :=
          (Prime.dvd_finsetProd_iff hPrime.prime id).mp hDivides
        have hOtherPrime := hSupportPrimes other hOther
        have hEqual : prime = other := by
          rcases (Nat.dvd_prime hOtherPrime).mp hPrimeOther with hOne | hEqual
          · exact (hPrime.ne_one hOne).elim
          · exact hEqual
        exact hPrimeSupport (hEqual ▸ hOther)
      rw [Finset.prod_insert hPrimeSupport]
      constructor
      · intro hProduct
        have hPrimeDivides : prime ∣ value :=
          (dvd_mul_right prime (support.prod id)).trans hProduct
        have hSupportDivides : support.prod id ∣ value :=
          (dvd_mul_left (support.prod id) prime).trans hProduct
        intro other hOther
        rw [Finset.mem_insert] at hOther
        rcases hOther with rfl | hOther
        · exact hPrimeDivides
        · exact (ih hSupportPrimes).mp hSupportDivides other hOther
      · intro hAll
        apply hCoprime.mul_dvd_of_dvd_of_dvd
        · exact hAll prime (by simp)
        · apply (ih hSupportPrimes).mpr
          intro other hOther
          exact hAll other (by simp [hOther])

lemma prod_divisibilityIndicators_eq
    (support : Finset ℕ) (hPrimes : ∀ prime ∈ support, prime.Prime)
    (value : ℕ) :
    (∏ prime ∈ support, if prime ∣ value then (1 : ℝ) else 0) =
      if support.prod id ∣ value then 1 else 0 := by
  by_cases hProduct : support.prod id ∣ value
  · rw [if_pos hProduct]
    have hEach := (primeFinset_prod_dvd_iff support hPrimes value).mp hProduct
    apply Finset.prod_eq_one
    intro prime hPrime
    rw [if_pos (hEach prime hPrime)]
  · rw [if_neg hProduct]
    have hNotEach : ¬∀ prime ∈ support, prime ∣ value := by
      intro hEach
      exact hProduct
        ((primeFinset_prod_dvd_iff support hPrimes value).mpr hEach)
    push Not at hNotEach
    obtain ⟨prime, hPrime, hNotDivides⟩ := hNotEach
    exact Finset.prod_eq_zero hPrime (if_neg hNotDivides)

noncomputable def shiftedPairEulerLocalMomentExcess
    (terms exponent prime : ℕ) : ℝ :=
  (1 + normalizedAllocationLocalWeightConstant terms *
    ((1 : ℝ) / prime)) ^ exponent - 1

lemma shiftedPairEulerLocalMomentExcess_nonnegative
    (terms exponent prime : ℕ) :
    0 ≤ shiftedPairEulerLocalMomentExcess terms exponent prime := by
  unfold shiftedPairEulerLocalMomentExcess
  have hBase : 1 ≤ 1 + normalizedAllocationLocalWeightConstant terms *
      ((1 : ℝ) / prime) := by
    exact le_add_of_nonneg_right
      (mul_nonneg (normalizedAllocationLocalWeightConstant_nonnegative terms)
        (by positivity))
  exact sub_nonneg.mpr (one_le_pow₀ hBase)

noncomputable def shiftedPairEulerMomentSubsetCoefficient
    (terms exponent : ℕ) (subset : Finset ℕ) : ℝ :=
  ∏ prime ∈ subset,
    shiftedPairEulerLocalMomentExcess terms exponent prime

lemma shiftedPairEulerMomentSubsetCoefficient_nonnegative
    (terms exponent : ℕ) (subset : Finset ℕ) :
    0 ≤ shiftedPairEulerMomentSubsetCoefficient terms exponent subset := by
  unfold shiftedPairEulerMomentSubsetCoefficient
  exact Finset.prod_nonneg fun prime hPrime =>
    shiftedPairEulerLocalMomentExcess_nonnegative terms exponent prime

noncomputable def shiftedPairNaturalEulerProduct
    (terms : ℕ) (support : Finset ℕ) (value : ℕ) : ℝ :=
  ∏ prime ∈ support,
    (1 + normalizedAllocationLocalWeightConstant terms *
      if prime ∣ value then (1 : ℝ) / prime else 0)

lemma shiftedPairNaturalEulerProduct_nonnegative
    (terms : ℕ) (support : Finset ℕ) (value : ℕ) :
    0 ≤ shiftedPairNaturalEulerProduct terms support value := by
  unfold shiftedPairNaturalEulerProduct
  exact Finset.prod_nonneg fun prime hPrime =>
    add_nonneg (by norm_num)
      (mul_nonneg (normalizedAllocationLocalWeightConstant_nonnegative terms)
        (by split_ifs <;> positivity))

theorem shiftedPairNaturalEulerProduct_pow_eq_subsetSum
    (terms exponent : ℕ) (support : Finset ℕ)
    (hPrimes : ∀ prime ∈ support, prime.Prime) (value : ℕ) :
    shiftedPairNaturalEulerProduct terms support value ^ exponent =
      ∑ subset ∈ support.powerset,
        shiftedPairEulerMomentSubsetCoefficient terms exponent subset *
          (if subset.prod id ∣ value then 1 else 0) := by
  unfold shiftedPairNaturalEulerProduct
  rw [← Finset.prod_pow]
  calc
    (∏ prime ∈ support,
        (1 + normalizedAllocationLocalWeightConstant terms *
          (if prime ∣ value then (1 : ℝ) / prime else 0)) ^ exponent) =
      ∏ prime ∈ support,
        (1 + shiftedPairEulerLocalMomentExcess terms exponent prime *
          (if prime ∣ value then (1 : ℝ) else 0)) := by
      apply Finset.prod_congr rfl
      intro prime hPrime
      by_cases hDivides : prime ∣ value
      · rw [if_pos hDivides, if_pos hDivides]
        unfold shiftedPairEulerLocalMomentExcess
        ring
      · rw [if_neg hDivides, if_neg hDivides]
        simp
    _ = ∑ subset ∈ support.powerset,
        ∏ prime ∈ subset,
          (shiftedPairEulerLocalMomentExcess terms exponent prime *
            (if prime ∣ value then (1 : ℝ) else 0)) :=
      Finset.prod_one_add support
    _ = _ := by
      apply Finset.sum_congr rfl
      intro subset hSubset
      rw [Finset.prod_mul_distrib]
      unfold shiftedPairEulerMomentSubsetCoefficient
      rw [prod_divisibilityIndicators_eq subset
        (fun prime hPrime => hPrimes prime
          (Finset.mem_powerset.mp hSubset hPrime)) value]

end Submission.SieveShiftedEulerMomentExpansion
