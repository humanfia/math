import Submission.SieveShiftedPairChoiceFiber

open scoped BigOperators

namespace Submission.SieveShiftedPairFiberEnvelope

open Finset
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPairChoiceExpansion
open Submission.SieveShiftedPairChoiceFiber
open Submission.SieveShiftedSqrtPairChoice
open Submission.SieveShiftedSqrtPairEnvelope

noncomputable def shiftedSqrtFiberDivisorProduct
    {subset : Finset ℕ} (fiber : Finset {prime // prime ∈ subset})
    (difference : ℕ) : ℝ :=
  ∏ prime ∈ fiber,
    if (prime : ℕ) ∣ difference then
      shiftedPrimeCollisionSqrtDecay (prime : ℕ)
    else 0

noncomputable def shiftedSqrtDivisorEnvelope (difference : ℕ) : ℝ :=
  ∏ prime ∈ difference.primeFactors,
    (1 + shiftedPrimeCollisionSqrtDecay prime)

lemma shiftedPrimeCollisionSqrtDecay_le_one
    {prime : ℕ} (hPrime : prime.Prime) :
    shiftedPrimeCollisionSqrtDecay prime ≤ 1 := by
  unfold shiftedPrimeCollisionSqrtDecay
  apply inv_le_one_of_one_le₀
  rw [Real.one_le_sqrt]
  exact_mod_cast hPrime.one_le

lemma shiftedSqrtFiberDivisorProduct_nonnegative
    {subset : Finset ℕ} (fiber : Finset {prime // prime ∈ subset})
    (difference : ℕ) :
    0 ≤ shiftedSqrtFiberDivisorProduct fiber difference := by
  unfold shiftedSqrtFiberDivisorProduct
  exact Finset.prod_nonneg fun prime hPrime => by
    split_ifs
    · exact shiftedPrimeCollisionSqrtDecay_nonnegative prime
    · exact le_rfl

lemma shiftedSqrtDivisorEnvelope_nonnegative (difference : ℕ) :
    0 ≤ shiftedSqrtDivisorEnvelope difference := by
  unfold shiftedSqrtDivisorEnvelope
  exact Finset.prod_nonneg fun prime hPrime =>
    add_nonneg (by norm_num) (shiftedPrimeCollisionSqrtDecay_nonnegative prime)

lemma one_le_shiftedSqrtDivisorEnvelope (difference : ℕ) :
    1 ≤ shiftedSqrtDivisorEnvelope difference := by
  unfold shiftedSqrtDivisorEnvelope
  exact Finset.one_le_prod₀ fun prime hPrime =>
    le_add_of_nonneg_right (shiftedPrimeCollisionSqrtDecay_nonnegative prime)

theorem shiftedSqrtPairChoiceFiberWeight_eq_divisorProduct
    {ambient terms : ℕ} (subset : Finset ℕ)
    (choice : ShiftedPairChoice subset terms) (pair : Fin terms × Fin terms)
    (shifts : Fin terms → ZMod ambient) :
    shiftedSqrtPairChoiceFiberWeight subset choice pair shifts =
      shiftedSqrtFiberDivisorProduct (shiftedPairChoiceFiber choice pair)
        (shiftRepresentativeDifference (shifts pair.1) (shifts pair.2)) := by
  unfold shiftedSqrtPairChoiceFiberWeight shiftedSqrtFiberDivisorProduct
    shiftedPrimeSqrtPairDivisorWeight
  rfl

theorem shiftedSqrtPairChoiceFiberWeight_le_divisorEnvelope
    {ambient terms : ℕ} {subset : Finset ℕ}
    (hPrimes : ∀ prime ∈ subset, prime.Prime)
    (choice : ShiftedPairChoice subset terms) (pair : Fin terms × Fin terms)
    (shifts : Fin terms → ZMod ambient) :
    shiftedSqrtPairChoiceFiberWeight subset choice pair shifts ≤
      shiftedSqrtDivisorEnvelope
        (shiftRepresentativeDifference (shifts pair.1) (shifts pair.2)) := by
  let difference := shiftRepresentativeDifference (shifts pair.1) (shifts pair.2)
  let fiber := shiftedPairChoiceFiber choice pair
  rw [shiftedSqrtPairChoiceFiberWeight_eq_divisorProduct]
  change shiftedSqrtFiberDivisorProduct fiber difference ≤
    shiftedSqrtDivisorEnvelope difference
  by_cases hDifference : difference = 0
  · dsimp only [difference] at hDifference ⊢
    unfold shiftedSqrtFiberDivisorProduct shiftedSqrtDivisorEnvelope
    simp only [hDifference, Nat.primeFactors_zero, Finset.prod_empty, Nat.dvd_zero,
      ↓reduceIte]
    apply Finset.prod_le_one₀
    · intro prime hPrime
      exact shiftedPrimeCollisionSqrtDecay_nonnegative prime
    · intro prime hPrime
      exact shiftedPrimeCollisionSqrtDecay_le_one
        (hPrimes prime prime.property)
  · by_cases hDivides : ∀ prime ∈ fiber, (prime : ℕ) ∣ difference
    · let fiberNat : Finset ℕ :=
        fiber.map (Function.Embedding.subtype fun prime => prime ∈ subset)
      have hFiberNatSubset : fiberNat ⊆ difference.primeFactors := by
        intro prime hPrime
        simp only [fiberNat, Finset.mem_map] at hPrime
        obtain ⟨prime, hPrimeFiber, rfl⟩ := hPrime
        exact (hPrimes prime prime.property).mem_primeFactors
          (hDivides prime hPrimeFiber) hDifference
      calc
        shiftedSqrtFiberDivisorProduct fiber difference =
            ∏ prime ∈ fiber,
              shiftedPrimeCollisionSqrtDecay (prime : ℕ) := by
          unfold shiftedSqrtFiberDivisorProduct
          apply Finset.prod_congr rfl
          intro prime hPrime
          rw [if_pos (hDivides prime hPrime)]
        _ ≤ ∏ prime ∈ fiber,
              (1 + shiftedPrimeCollisionSqrtDecay (prime : ℕ)) := by
          apply Finset.prod_le_prod₀
          · intro prime hPrime
            exact shiftedPrimeCollisionSqrtDecay_nonnegative prime
          · intro prime hPrime
            exact le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
        _ = ∏ prime ∈ fiberNat,
              (1 + shiftedPrimeCollisionSqrtDecay prime) := by
          exact (Finset.prod_map fiber
            (Function.Embedding.subtype fun prime => prime ∈ subset)
            (fun prime => 1 + shiftedPrimeCollisionSqrtDecay prime)).symm
        _ ≤ ∏ prime ∈ difference.primeFactors,
              (1 + shiftedPrimeCollisionSqrtDecay prime) := by
          apply Finset.prod_le_prod_of_subset_of_one_le₀ hFiberNatSubset
          · intro prime hPrime
            exact add_nonneg (by norm_num)
              (shiftedPrimeCollisionSqrtDecay_nonnegative prime)
          · intro prime hPrime hPrimeFiber
            exact le_add_of_nonneg_right
              (shiftedPrimeCollisionSqrtDecay_nonnegative prime)
        _ = shiftedSqrtDivisorEnvelope difference := by
          rfl
    · push Not at hDivides
      obtain ⟨prime, hPrime, hNotDivides⟩ := hDivides
      have hZero : shiftedSqrtFiberDivisorProduct fiber difference = 0 := by
        unfold shiftedSqrtFiberDivisorProduct
        exact Finset.prod_eq_zero hPrime (if_neg hNotDivides)
      rw [hZero]
      exact shiftedSqrtDivisorEnvelope_nonnegative difference

end Submission.SieveShiftedPairFiberEnvelope
