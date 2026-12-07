import Submission.SieveAllocationPrimewiseBound

open scoped BigOperators

namespace Submission.SieveAllocationPrimeDecay

open Finset
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSignedSubsetExpansion

noncomputable def normalizedAllocationLocalWeightConstant (forms : ℕ) : ℝ :=
  2 * (128 : ℝ) ^ forms

lemma normalizedAllocationLocalWeightConstant_nonnegative (forms : ℕ) :
    0 ≤ normalizedAllocationLocalWeightConstant forms := by
  unfold normalizedAllocationLocalWeightConstant
  positivity

lemma prime_cast_div_pred_le_two {prime : ℕ} (hPrime : prime.Prime) :
    (prime : ℝ) / ((prime - 1 : ℕ) : ℝ) ≤ 2 := by
  have hPrimeTwo : 2 ≤ prime := hPrime.two_le
  have hCastSub : ((prime - 1 : ℕ) : ℝ) = (prime : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ prime)]
    norm_num
  have hDenom : (0 : ℝ) < ((prime - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < prime - 1 by omega)
  apply (div_le_iff₀ hDenom).mpr
  rw [hCastSub]
  have hPrimeCast : (2 : ℝ) ≤ prime := by exact_mod_cast hPrimeTwo
  nlinarith

lemma one_add_prime_inv_le_two {prime : ℕ} (hPrime : prime.Prime) :
    1 + (prime : ℝ)⁻¹ ≤ 2 := by
  have hOne : (1 : ℝ) ≤ prime := by exact_mod_cast hPrime.one_le
  have hInv : (prime : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hOne
  linarith

theorem normalizedAllocationLocalPrimeKernel_le_sixteen
    {prime : ℕ} (hPrime : prime.Prime) :
    normalizedAllocationLocalPrimeKernel prime ≤ 16 := by
  unfold normalizedAllocationLocalPrimeKernel
  have hRatioNonnegative :
      0 ≤ (prime : ℝ) / ((prime - 1 : ℕ) : ℝ) := by positivity
  have hPlusNonnegative : 0 ≤ 1 + (prime : ℝ)⁻¹ := by positivity
  calc
    2 * ((prime : ℝ) / ((prime - 1 : ℕ) : ℝ)) ^ 2 *
        (1 + (prime : ℝ)⁻¹) ≤
      2 * (2 : ℝ) ^ 2 * 2 := by
        gcongr
        exact prime_cast_div_pred_le_two hPrime
        exact one_add_prime_inv_le_two hPrime
    _ = 16 := by norm_num

theorem normalizedAllocationLocalSubsetWeight_le
    (forms : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    normalizedAllocationLocalSubsetWeight forms prime ≤
      normalizedAllocationLocalWeightConstant forms *
        ((1 : ℝ) / prime) ^ 2 := by
  unfold normalizedAllocationLocalSubsetWeight
    normalizedAllocationLocalWeightConstant
  have hKernelNonnegative := normalizedAllocationLocalPrimeKernel_nonnegative prime
  have hKernelBound := normalizedAllocationLocalPrimeKernel_le_sixteen hPrime
  have hReciprocalSquare : 0 ≤ ((1 : ℝ) / prime) ^ 2 := sq_nonneg _
  calc
    (2 : ℝ) ^ forms * (2 * ((1 : ℝ) / prime) ^ 2) *
        (4 * normalizedAllocationLocalPrimeKernel prime) ^ forms ≤
      (2 : ℝ) ^ forms * (2 * ((1 : ℝ) / prime) ^ 2) *
        (4 * 16) ^ forms := by
      gcongr
    _ = 2 * (128 : ℝ) ^ forms * ((1 : ℝ) / prime) ^ 2 := by
      rw [show (4 : ℝ) * 16 = 64 by norm_num]
      calc
        (2 : ℝ) ^ forms * (2 * ((1 : ℝ) / prime) ^ 2) * 64 ^ forms =
            2 * ((2 : ℝ) ^ forms * 64 ^ forms) *
              ((1 : ℝ) / prime) ^ 2 := by ring
        _ = 2 * (128 : ℝ) ^ forms * ((1 : ℝ) / prime) ^ 2 := by
          rw [← mul_pow]
          norm_num

theorem normalizedFixedSubsetSignedInteraction_abs_le_primeDecayProduct
    {arity level forms wModulus residue : ℕ}
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hFamily : ∀ prime ∈ subset,
      Submission.LinearForms.AffineForm.AdmissibleFamilyMod (N := prime) family)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
      |Submission.SieveSelectionPattern.fixedSubsetSignedInteraction
        level wModulus residue family subset| ≤
      normalizedAllocationFixedKernel wModulus constant ^ forms *
        ∏ prime : {prime // prime ∈ subset},
          normalizedAllocationLocalWeightConstant forms *
            ((1 : ℝ) / (prime : ℕ)) ^ 2 := by
  refine (normalizedFixedSubsetSignedInteraction_abs_le_localProduct
    (residue := residue) family hLevel hSubsetRange hSubsetCoprime hFamily
      hW hConstant hEnvelope).trans ?_
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod₀
    · intro prime hPrime
      exact normalizedAllocationLocalSubsetWeight_nonnegative forms prime
    · intro prime hPrime
      exact normalizedAllocationLocalSubsetWeight_le forms
        (Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
          hSubsetRange prime.property)
  · exact pow_nonneg (normalizedAllocationFixedKernel_nonnegative
      wModulus constant) forms

end Submission.SieveAllocationPrimeDecay
