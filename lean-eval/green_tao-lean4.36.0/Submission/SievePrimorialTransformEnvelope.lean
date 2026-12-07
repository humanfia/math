import Submission.SievePrimorialFactorGrowth

open scoped BigOperators

namespace Submission.SievePrimorialTransformEnvelope

open Submission.SieveAllocationPrimewiseBound
open Submission.SieveSelbergEulerProductBound
open Submission.SieveSelbergNormalization
open Submission.SieveSelbergSmoothMass
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSelbergUniformVaryingModulus

noncomputable def baseTransformEnvelopeConstant : ℝ :=
  Classical.choose (exists_fixedModulusTransformErrorEnvelope_bound 1)

lemma baseTransformEnvelopeConstant_nonnegative :
    0 ≤ baseTransformEnvelopeConstant :=
  (Classical.choose_spec
    (exists_fixedModulusTransformErrorEnvelope_bound 1)).1

lemma fixedModulusTransformErrorEnvelope_one_le (bound : ℕ) :
    fixedModulusTransformErrorEnvelope 1 bound ≤
      baseTransformEnvelopeConstant :=
  (Classical.choose_spec
    (exists_fixedModulusTransformErrorEnvelope_bound 1)).2 bound

noncomputable def primorialTotientRatio (cutoff : ℕ) : ℝ :=
  ((primorial cutoff : ℕ) : ℝ) / Nat.totient (primorial cutoff)

lemma one_le_primorialTotientRatio (cutoff : ℕ) :
    1 ≤ primorialTotientRatio cutoff := by
  unfold primorialTotientRatio
  have hTotient : (0 : ℝ) < Nat.totient (primorial cutoff) := by
    exact_mod_cast Nat.totient_pos.mpr (primorial_pos cutoff)
  rw [le_div_iff₀ hTotient]
  simpa using (show ((Nat.totient (primorial cutoff) : ℕ) : ℝ) ≤
    (primorial cutoff : ℝ) by
      exact_mod_cast Nat.totient_le (primorial cutoff))

lemma primorialTotientRatio_nonnegative (cutoff : ℕ) :
    0 ≤ primorialTotientRatio cutoff :=
  (zero_le_one.trans (one_le_primorialTotientRatio cutoff))

theorem abs_coprimeMoebiusLogTransform_primorial_le
    (cutoff bound : ℕ) :
    |coprimeMoebiusLogTransform (bound : ℝ) bound (primorial cutoff)| ≤
      (baseTransformEnvelopeConstant + 1) *
        primorialTotientRatio cutoff := by
  have hBound := abs_floorScaledTransform_mul_squarefree_le_factoredMass
    (level := bound) (wModulus := 1) (divisor := 1)
    (factorsProduct := primorial cutoff)
    Nat.zero_lt_one Nat.zero_lt_one (by simp) (squarefree_primorial cutoff)
    baseTransformEnvelopeConstant_nonnegative
    fixedModulusTransformErrorEnvelope_one_le
  rw [factoredReciprocalMass_primeFactors (primorial_pos cutoff)] at hBound
  simpa [primorialTotientRatio] using hBound

noncomputable def primorialTransformEnvelopeConstant (cutoff : ℕ) : ℝ :=
  (baseTransformEnvelopeConstant + 3) * primorialTotientRatio cutoff

lemma primorialTransformEnvelopeConstant_nonnegative (cutoff : ℕ) :
    0 ≤ primorialTransformEnvelopeConstant cutoff := by
  unfold primorialTransformEnvelopeConstant
  exact mul_nonneg (by linarith [baseTransformEnvelopeConstant_nonnegative])
    (primorialTotientRatio_nonnegative cutoff)

theorem fixedModulusTransformErrorEnvelope_primorial_le
    (cutoff bound : ℕ) :
    fixedModulusTransformErrorEnvelope (primorial cutoff) bound ≤
      primorialTransformEnvelopeConstant cutoff := by
  let ratio := primorialTotientRatio cutoff
  have hRatioOne : 1 ≤ ratio := one_le_primorialTotientRatio cutoff
  have hRatioNonnegative : 0 ≤ ratio := hRatioOne.trans' zero_le_one
  by_cases hBoundZero : bound = 0
  · subst bound
    unfold fixedModulusTransformErrorEnvelope
    rw [coprimeMoebiusLogTransform_zero]
    norm_num
    change |ratio| ≤ (baseTransformEnvelopeConstant + 3) * ratio
    rw [abs_of_nonneg hRatioNonnegative]
    nlinarith [baseTransformEnvelopeConstant_nonnegative]
  · have hBoundPositive : 0 < bound := Nat.pos_of_ne_zero hBoundZero
    have hTransform :=
      abs_coprimeMoebiusLogTransform_primorial_le cutoff bound
    have hDifference :
        |coprimeMoebiusLogTransform (bound : ℝ) bound (primorial cutoff) -
            ratio| ≤
          (baseTransformEnvelopeConstant + 2) * ratio := by
      calc
        |coprimeMoebiusLogTransform (bound : ℝ) bound (primorial cutoff) -
            ratio| ≤
            |coprimeMoebiusLogTransform
              (bound : ℝ) bound (primorial cutoff)| + |ratio| :=
          abs_sub _ _
        _ ≤ (baseTransformEnvelopeConstant + 1) * ratio + ratio := by
          rw [abs_of_nonneg hRatioNonnegative]
          exact add_le_add hTransform le_rfl
        _ = (baseTransformEnvelopeConstant + 2) * ratio := by ring
    have hFloor := one_add_log_div_le_one hBoundPositive
    unfold fixedModulusTransformErrorEnvelope
    change |coprimeMoebiusLogTransform
        (bound : ℝ) bound (primorial cutoff) - ratio| +
      (bound : ℝ)⁻¹ * (1 + Real.log bound) ≤ _
    calc
      _ ≤ (baseTransformEnvelopeConstant + 2) * ratio + 1 :=
        add_le_add hDifference hFloor
      _ ≤ primorialTransformEnvelopeConstant cutoff := by
        unfold primorialTransformEnvelopeConstant
        dsimp only [ratio] at hRatioOne ⊢
        nlinarith

noncomputable def primorialAllocationKernelCoefficient : ℝ :=
  2 * (baseTransformEnvelopeConstant + 4) ^ 2 *
    Real.exp reciprocalEulerPSeriesNorm

lemma primorialAllocationKernelCoefficient_nonnegative :
    0 ≤ primorialAllocationKernelCoefficient := by
  unfold primorialAllocationKernelCoefficient
  positivity

theorem normalizedAllocationFixedKernel_primorial_eq (cutoff : ℕ) :
    normalizedAllocationFixedKernel (primorial cutoff)
        (primorialTransformEnvelopeConstant cutoff) =
      primorialAllocationKernelCoefficient *
        primorialTotientRatio cutoff ^ 3 *
        reciprocalEulerExceptionalNorm (primorial cutoff) := by
  unfold normalizedAllocationFixedKernel primorialTransformEnvelopeConstant
    primorialAllocationKernelCoefficient primorialTotientRatio
    reciprocalEulerGlobalNormBound
  ring

end Submission.SievePrimorialTransformEnvelope
