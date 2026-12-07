import Submission.SieveAllocationNormalizedBound
import Submission.SievePatternTotientRatio

open scoped BigOperators

namespace Submission.SieveAllocationPrimewiseBound

open Finset
open Submission.SieveAllocationNormalizedBound
open Submission.SieveAllocationTransformBound
open Submission.SievePatternTotientRatio
open Submission.SieveSelbergEulerProductBound
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSignedSubsetExpansion

noncomputable def normalizedAllocationFixedKernel
    (wModulus : ℕ) (constant : ℝ) : ℝ :=
  2 * (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
    ((wModulus : ℝ) / Nat.totient wModulus) *
    reciprocalEulerGlobalNormBound wModulus

noncomputable def normalizedAllocationLocalPrimeKernel (prime : ℕ) : ℝ :=
  2 * ((prime : ℝ) / ((prime - 1 : ℕ) : ℝ)) ^ 2 *
    (1 + (prime : ℝ)⁻¹)

noncomputable def normalizedAllocationLocalSubsetWeight
    (forms prime : ℕ) : ℝ :=
  (2 : ℝ) ^ forms * (2 * ((1 : ℝ) / prime) ^ 2) *
    (4 * normalizedAllocationLocalPrimeKernel prime) ^ forms

lemma normalizedAllocationFixedKernel_nonnegative
    (wModulus : ℕ) (constant : ℝ) :
    0 ≤ normalizedAllocationFixedKernel wModulus constant := by
  unfold normalizedAllocationFixedKernel
  exact mul_nonneg (by positivity)
    (reciprocalEulerGlobalNormBound_nonnegative _)

lemma normalizedAllocationLocalPrimeKernel_nonnegative (prime : ℕ) :
    0 ≤ normalizedAllocationLocalPrimeKernel prime := by
  unfold normalizedAllocationLocalPrimeKernel
  positivity

lemma normalizedAllocationLocalSubsetWeight_nonnegative (forms prime : ℕ) :
    0 ≤ normalizedAllocationLocalSubsetWeight forms prime := by
  unfold normalizedAllocationLocalSubsetWeight
  exact mul_nonneg
    (mul_nonneg (pow_nonneg (by norm_num) _)
      (mul_nonneg (by norm_num) (sq_nonneg _)))
    (pow_nonneg (mul_nonneg (by norm_num)
      (normalizedAllocationLocalPrimeKernel_nonnegative prime)) _)

theorem assignmentSubsetPrimeProduct_div_totient
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms) :
    ((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
        Nat.totient (assignmentSubsetPrimeProduct subset) =
      ∏ prime : {prime // prime ∈ subset},
        ((prime : ℕ) : ℝ) / ((((prime : ℕ) - 1 : ℕ) : ℝ)) := by
  rw [real_div_totient_eq_primeFactorsProduct_of_squarefree
    (Submission.SieveAllocationTransformBound.assignmentSubsetPrimeProduct_pos
      hSubsetRange)
    (Submission.SieveAllocationTransformBound.assignmentSubsetPrimeProduct_squarefree
      hSubsetRange),
    Submission.SieveAllocationResidualKernel.assignmentSubsetPrimeProduct_primeFactors
      hSubsetRange]
  rw [← Finset.prod_coe_sort subset]

theorem normalizedAllocationEulerKernelBound_eq_fixed_mul_local
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) (constant : ℝ) :
    normalizedAllocationEulerKernelBound wModulus subset constant =
      normalizedAllocationFixedKernel wModulus constant *
        ∏ prime : {prime // prime ∈ subset},
          normalizedAllocationLocalPrimeKernel prime := by
  rw [normalizedAllocationEulerKernelBound_eq_primeProduct
    hSubsetRange hSubsetCoprime hW,
    assignmentSubsetPrimeProduct_div_totient hSubsetRange]
  unfold normalizedAllocationFixedKernel normalizedAllocationLocalPrimeKernel
  have hTwo : (2 : ℝ) ^ subset.card =
      ∏ _prime : {prime // prime ∈ subset}, (2 : ℝ) := by simp
  rw [hTwo, ← Finset.prod_pow]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

theorem normalizedFixedSubsetSignedInteraction_abs_le_localProduct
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
          normalizedAllocationLocalSubsetWeight forms prime := by
  have hBound :=
    normalizedFixedSubsetSignedInteraction_abs_le_allocationEulerKernel
      (residue := residue) family hLevel hSubsetRange hSubsetCoprime hFamily
        hW hConstant hEnvelope
  rw [normalizedAllocationEulerKernelBound_eq_fixed_mul_local
    hSubsetRange hSubsetCoprime hW] at hBound
  refine hBound.trans_eq ?_
  have hPatternCount : (((2 : ℝ) ^ forms) ^ subset.card) =
      ∏ _prime : {prime // prime ∈ subset}, (2 : ℝ) ^ forms := by simp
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
          normalizedAllocationLocalSubsetWeight forms prime) =
        (∏ prime : {prime // prime ∈ subset},
          (2 : ℝ) ^ forms * (2 * ((1 : ℝ) / (prime : ℕ)) ^ 2)) *
        ∏ prime : {prime // prime ∈ subset},
          (4 * normalizedAllocationLocalPrimeKernel prime) ^ forms := by
    unfold normalizedAllocationLocalSubsetWeight
    rw [Finset.prod_mul_distrib]
  rw [hWeightProduct]
  ring

end Submission.SieveAllocationPrimewiseBound
