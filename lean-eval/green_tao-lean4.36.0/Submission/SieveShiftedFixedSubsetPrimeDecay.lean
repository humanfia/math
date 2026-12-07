import Submission.SieveAllocationPrimeDecay
import Submission.SieveShiftedFixedSubsetNormalized

open scoped BigOperators

namespace Submission.SieveShiftedFixedSubsetPrimeDecay

open Finset
open Submission.SieveAllocationNormalizedBound
open Submission.SieveAllocationPrimeDecay
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveExpansion
open Submission.SieveFixedSubsetDecay
open Submission.SieveSelectionPattern
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedFixedSubsetNormalized
open Submission.SieveShiftedPairCollisionBonus
open Submission.SieveShiftedSelectionPairEnvelope
open Submission.SieveSignedSubsetExpansion

noncomputable def normalizedShiftedAllocationLocalSubsetWeight
    {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  (2 : ℝ) ^ terms * shiftedPatternPrimeEnvelope prime shifts *
    (4 * normalizedAllocationLocalPrimeKernel prime) ^ terms

lemma normalizedShiftedAllocationLocalSubsetWeight_nonnegative
    {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ normalizedShiftedAllocationLocalSubsetWeight prime shifts := by
  unfold normalizedShiftedAllocationLocalSubsetWeight
  exact mul_nonneg
    (mul_nonneg (pow_nonneg (by norm_num) _)
      (shiftedPatternPrimeEnvelope_nonnegative shifts))
    (pow_nonneg (mul_nonneg (by norm_num)
      (normalizedAllocationLocalPrimeKernel_nonnegative prime)) _)

theorem normalizedShiftedAllocationLocalSubsetWeight_le
    {ambient terms prime : ℕ} (hPrime : prime.Prime)
    (shifts : Fin terms → ZMod ambient) :
    normalizedShiftedAllocationLocalSubsetWeight prime shifts ≤
      normalizedAllocationLocalWeightConstant terms *
        (((1 : ℝ) / prime) ^ 2 +
          shiftedPrimePairCollisionEnvelope prime shifts) := by
  unfold normalizedShiftedAllocationLocalSubsetWeight
    shiftedPatternPrimeEnvelope normalizedAllocationLocalWeightConstant
  have hKernelNonnegative := normalizedAllocationLocalPrimeKernel_nonnegative prime
  have hKernelBound := normalizedAllocationLocalPrimeKernel_le_sixteen hPrime
  have hLocalNonnegative :
      0 ≤ 2 * ((1 : ℝ) / prime) ^ 2 +
        2 * shiftedPrimePairCollisionEnvelope prime shifts :=
    add_nonneg (by positivity)
      (mul_nonneg (by norm_num)
        (shiftedPrimePairCollisionEnvelope_nonnegative prime shifts))
  calc
    (2 : ℝ) ^ terms *
        (2 * ((1 : ℝ) / prime) ^ 2 +
          2 * shiftedPrimePairCollisionEnvelope prime shifts) *
        (4 * normalizedAllocationLocalPrimeKernel prime) ^ terms ≤
      (2 : ℝ) ^ terms *
        (2 * ((1 : ℝ) / prime) ^ 2 +
          2 * shiftedPrimePairCollisionEnvelope prime shifts) *
        (4 * 16) ^ terms := by
      gcongr
    _ = 2 * (128 : ℝ) ^ terms *
        (((1 : ℝ) / prime) ^ 2 +
          shiftedPrimePairCollisionEnvelope prime shifts) := by
      rw [show (4 : ℝ) * 16 = 64 by norm_num]
      calc
        (2 : ℝ) ^ terms *
            (2 * ((1 : ℝ) / prime) ^ 2 +
              2 * shiftedPrimePairCollisionEnvelope prime shifts) *
            64 ^ terms =
          2 * ((2 : ℝ) ^ terms * 64 ^ terms) *
            (((1 : ℝ) / prime) ^ 2 +
              shiftedPrimePairCollisionEnvelope prime shifts) := by ring
        _ = 2 * (128 : ℝ) ^ terms *
            (((1 : ℝ) / prime) ^ 2 +
              shiftedPrimePairCollisionEnvelope prime shifts) := by
          rw [← mul_pow]
          norm_num

theorem normalized_shifted_fixedSubsetSignedInteraction_abs_le_localProduct
    {ambient terms level wModulus residue : ℕ}
    (shifts : Fin terms → ZMod ambient) {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level terms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        majorantNormalizer wModulus level) ^ terms) *
      |fixedSubsetSignedInteraction level wModulus residue
        (shiftedFamily shifts) subset| ≤
      normalizedAllocationFixedKernel wModulus constant ^ terms *
        ∏ prime : {prime // prime ∈ subset},
          normalizedShiftedAllocationLocalSubsetWeight
            (prime : ℕ) shifts := by
  have hBound :=
    normalized_shifted_fixedSubsetSignedInteraction_abs_le_allocationEulerKernel
      (residue := residue) shifts hLevel hSubsetRange hSubsetCoprime
        hW hConstant hEnvelope
  rw [normalizedAllocationEulerKernelBound_eq_fixed_mul_local
    hSubsetRange hSubsetCoprime hW] at hBound
  refine hBound.trans_eq ?_
  have hPatternCount : (((2 : ℝ) ^ terms) ^ subset.card) =
      ∏ _prime : {prime // prime ∈ subset}, (2 : ℝ) ^ terms := by simp
  have hAllocationCount : (4 : ℝ) ^ subset.card =
      ∏ _prime : {prime // prime ∈ subset}, (4 : ℝ) := by simp
  rw [hPatternCount, hAllocationCount]
  rw [← Finset.prod_mul_distrib]
  have hInside :
      (∏ _prime : {prime // prime ∈ subset}, (4 : ℝ)) *
          (normalizedAllocationFixedKernel wModulus constant *
            ∏ prime : {prime // prime ∈ subset},
              normalizedAllocationLocalPrimeKernel prime) =
        normalizedAllocationFixedKernel wModulus constant *
          ∏ prime : {prime // prime ∈ subset},
            4 * normalizedAllocationLocalPrimeKernel prime := by
    rw [Finset.prod_mul_distrib]
    ring
  rw [hInside, mul_pow, ← Finset.prod_pow]
  have hWeightProduct :
      (∏ prime : {prime // prime ∈ subset},
          normalizedShiftedAllocationLocalSubsetWeight
            (prime : ℕ) shifts) =
        (∏ prime : {prime // prime ∈ subset},
          (2 : ℝ) ^ terms *
            shiftedPatternPrimeEnvelope (prime : ℕ) shifts) *
        ∏ prime : {prime // prime ∈ subset},
          (4 * normalizedAllocationLocalPrimeKernel prime) ^ terms := by
    unfold normalizedShiftedAllocationLocalSubsetWeight
    rw [Finset.prod_mul_distrib]
  rw [hWeightProduct]
  ring

theorem normalized_shifted_fixedSubsetSignedInteraction_abs_le_primeDecayProduct
    {ambient terms level wModulus residue : ℕ}
    (shifts : Fin terms → ZMod ambient) {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level terms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        majorantNormalizer wModulus level) ^ terms) *
      |fixedSubsetSignedInteraction level wModulus residue
        (shiftedFamily shifts) subset| ≤
      normalizedAllocationFixedKernel wModulus constant ^ terms *
        ∏ prime : {prime // prime ∈ subset},
          normalizedAllocationLocalWeightConstant terms *
            (((1 : ℝ) / (prime : ℕ)) ^ 2 +
              shiftedPrimePairCollisionEnvelope (prime : ℕ) shifts) := by
  refine (normalized_shifted_fixedSubsetSignedInteraction_abs_le_localProduct
    (residue := residue) shifts hLevel hSubsetRange hSubsetCoprime
      hW hConstant hEnvelope).trans ?_
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod₀
    · intro prime hPrime
      exact normalizedShiftedAllocationLocalSubsetWeight_nonnegative
        (prime : ℕ) shifts
    · intro prime hPrime
      exact normalizedShiftedAllocationLocalSubsetWeight_le
        (prime_of_mem_assignmentPrimeSubsetRange
          hSubsetRange prime.property) shifts
  · exact pow_nonneg
      (normalizedAllocationFixedKernel_nonnegative wModulus constant) terms

end Submission.SieveShiftedFixedSubsetPrimeDecay
