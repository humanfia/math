import Submission.SieveAllocationEulerTailRate
import Submission.SievePrimorialFixedKernelGrowth

open scoped BigOperators Topology

namespace Submission.SievePrimorialInteractionDecay

open Filter Finset
open Submission.LinearForms
open Submission.SieveAllocationCoprimeOuter
open Submission.SieveAllocationEulerTailRate
open Submission.SieveAllocationPrimeDecay
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveIndependentMain
open Submission.SievePrimorialFixedKernelGrowth
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveSignedPrimeOuter

noncomputable def primorialAllocationInteractionEnvelope
    (level forms cutoff : ℕ) : ℝ :=
  normalizedAllocationFixedKernel (primorial cutoff)
      (primorialTransformEnvelopeConstant cutoff) ^ forms *
    ((∏ prime ∈ assignmentPrimeRange level forms,
      (1 + coprimeAllocationPrimeDecayWeight
        (primorial cutoff) forms prime)) - 1)

lemma coprimeAllocationEulerProduct_sub_one_nonnegative
    (level forms cutoff : ℕ) :
    0 ≤ (∏ prime ∈ assignmentPrimeRange level forms,
      (1 + coprimeAllocationPrimeDecayWeight
        (primorial cutoff) forms prime)) - 1 := by
  apply sub_nonneg.mpr
  apply Finset.one_le_prod₀
  intro prime hPrime
  exact le_add_of_nonneg_right
    (coprimeAllocationPrimeDecayWeight_nonnegative
      (primorial cutoff) forms prime)

lemma primorialAllocationInteractionEnvelope_nonnegative
    (level forms cutoff : ℕ) :
    0 ≤ primorialAllocationInteractionEnvelope level forms cutoff := by
  unfold primorialAllocationInteractionEnvelope
  exact mul_nonneg
    (pow_nonneg (normalizedAllocationFixedKernel_nonnegative
      (primorial cutoff) (primorialTransformEnvelopeConstant cutoff)) forms)
    (coprimeAllocationEulerProduct_sub_one_nonnegative level forms cutoff)

theorem eventually_primorialAllocationInteractionEnvelope_le_rpow
    (forms : ℕ) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ level : ℕ,
        primorialAllocationInteractionEnvelope level forms cutoff ≤
          (2 * normalizedAllocationLocalWeightConstant forms) *
            (cutoff : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let kernelExponent : ℝ := 1 / (2 * ((forms : ℝ) + 1))
  have hKernelExponent : 0 < kernelExponent := by
    dsimp [kernelExponent]
    positivity
  have hKernel : ∀ᶠ cutoff : ℕ in atTop,
      normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ≤
        (cutoff : ℝ) ^ kernelExponent :=
    eventually_normalizedAllocationFixedKernel_primorial_le_rpow
      hKernelExponent
  have hLocalConstant : ∀ᶠ cutoff : ℕ in atTop,
      normalizedAllocationLocalWeightConstant forms ≤ (cutoff : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (normalizedAllocationLocalWeightConstant forms)
  filter_upwards [hKernel, hLocalConstant, eventually_ge_atTop 1] with
    cutoff hKernel hLocalConstant hCutoff
  intro level
  have hCutoffPositive : 0 < cutoff := by omega
  have hCutoffRealPositive : (0 : ℝ) < cutoff := by
    exact_mod_cast hCutoffPositive
  have hCutoffRealOne : (1 : ℝ) ≤ cutoff := by exact_mod_cast hCutoff
  have hKernelPow :
      normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ^ forms ≤
        ((cutoff : ℝ) ^ kernelExponent) ^ forms :=
    pow_le_pow_left₀
      (normalizedAllocationFixedKernel_nonnegative
        (primorial cutoff) (primorialTransformEnvelopeConstant cutoff))
      hKernel forms
  have hExponentHalf : kernelExponent * (forms : ℝ) ≤ 1 / 2 := by
    have hDenominator : 0 < 2 * ((forms : ℝ) + 1) := by positivity
    dsimp [kernelExponent]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hDenominator).2
    nlinarith [show (0 : ℝ) ≤ forms by positivity]
  have hKernelPowHalf : ((cutoff : ℝ) ^ kernelExponent) ^ forms ≤
      (cutoff : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hCutoffRealPositive.le]
    exact Real.rpow_le_rpow_of_exponent_le hCutoffRealOne hExponentHalf
  have hEuler := coprimeAllocationEulerProduct_sub_one_le_inv
    level forms hCutoffPositive hLocalConstant
  have hEulerNonnegative :=
    coprimeAllocationEulerProduct_sub_one_nonnegative level forms cutoff
  unfold primorialAllocationInteractionEnvelope
  calc
    normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ^ forms *
        ((∏ prime ∈ assignmentPrimeRange level forms,
          (1 + coprimeAllocationPrimeDecayWeight
            (primorial cutoff) forms prime)) - 1) ≤
      ((cutoff : ℝ) ^ kernelExponent) ^ forms *
        ((∏ prime ∈ assignmentPrimeRange level forms,
          (1 + coprimeAllocationPrimeDecayWeight
            (primorial cutoff) forms prime)) - 1) :=
      mul_le_mul_of_nonneg_right hKernelPow hEulerNonnegative
    _ ≤ ((cutoff : ℝ) ^ kernelExponent) ^ forms *
        (2 * normalizedAllocationLocalWeightConstant forms *
          (cutoff : ℝ)⁻¹) := by
      apply mul_le_mul_of_nonneg_left hEuler
      positivity
    _ ≤ (cutoff : ℝ) ^ (1 / 2 : ℝ) *
        (2 * normalizedAllocationLocalWeightConstant forms *
          (cutoff : ℝ)⁻¹) := by
      apply mul_le_mul_of_nonneg_right hKernelPowHalf
      exact mul_nonneg
        (mul_nonneg (by norm_num)
          (normalizedAllocationLocalWeightConstant_nonnegative forms))
        (inv_nonneg.mpr hCutoffRealPositive.le)
    _ = (2 * normalizedAllocationLocalWeightConstant forms) *
        (cutoff : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc
        (cutoff : ℝ) ^ (1 / 2 : ℝ) *
              (2 * normalizedAllocationLocalWeightConstant forms *
                (cutoff : ℝ)⁻¹) =
            (2 * normalizedAllocationLocalWeightConstant forms) *
              ((cutoff : ℝ) ^ (1 / 2 : ℝ) * (cutoff : ℝ)⁻¹) := by ring
        _ = (2 * normalizedAllocationLocalWeightConstant forms) *
              ((cutoff : ℝ) ^ (1 / 2 : ℝ) *
                (cutoff : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]
        _ = (2 * normalizedAllocationLocalWeightConstant forms) *
              (cutoff : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hCutoffRealPositive]
            congr 1
            ring_nf
lemma tendsto_primorialAllocationInteractionDecayBound_zero (forms : ℕ) :
    Tendsto (fun cutoff : ℕ =>
      (2 * normalizedAllocationLocalWeightConstant forms) *
        (cutoff : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  simpa using
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul
        (2 * normalizedAllocationLocalWeightConstant forms)

theorem tendsto_primorialAllocationInteractionEnvelope_zero
    (level forms : ℕ) :
    Tendsto (primorialAllocationInteractionEnvelope level forms)
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall
      (primorialAllocationInteractionEnvelope_nonnegative level forms)
  · filter_upwards [eventually_primorialAllocationInteractionEnvelope_le_rpow
      forms] with cutoff hCutoff
    exact hCutoff level
  · exact tendsto_primorialAllocationInteractionDecayBound_zero forms

theorem eventually_primorialAllocationInteractionEnvelope_lt
    (forms : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ level : ℕ,
        primorialAllocationInteractionEnvelope level forms cutoff < tolerance := by
  have hDecay : ∀ᶠ cutoff : ℕ in atTop,
      (2 * normalizedAllocationLocalWeightConstant forms) *
          (cutoff : ℝ) ^ (-(1 / 2 : ℝ)) < tolerance :=
    (tendsto_order.mp
      (tendsto_primorialAllocationInteractionDecayBound_zero forms)).2
        tolerance hTolerance
  filter_upwards [eventually_primorialAllocationInteractionEnvelope_le_rpow
      forms, hDecay] with cutoff hUpper hDecay
  intro level
  exact (hUpper level).trans_lt hDecay

theorem eventually_normalizedSignedAssignmentInteractionError_abs_lt
    (forms : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ {level arity residue : ℕ} (family : Fin forms → AffineForm arity),
        3 ≤ level →
        residue.Coprime (primorial cutoff) →
        (∀ prime ∈ assignmentPrimeRange level forms,
          (primorial cutoff).Coprime prime →
            AffineForm.AdmissibleFamilyMod (N := prime) family) →
        (((((primorial cutoff : ℕ) : ℝ) /
              Nat.totient (primorial cutoff)) ^ 2 *
            Submission.SieveExpansion.majorantNormalizer
              (primorial cutoff) level) ^ forms) *
          |signedAssignmentInteractionError level
            (primorial cutoff) residue family| < tolerance := by
  filter_upwards [eventually_primorialAllocationInteractionEnvelope_lt
      forms hTolerance] with cutoff hEnvelope
  intro level arity residue family hLevel hResidue hFamily
  exact (normalizedSignedAssignmentInteractionError_abs_le_coprimeEulerProduct
    family hLevel hResidue hFamily (primorial_pos cutoff)
      (primorialTransformEnvelopeConstant_nonnegative cutoff)
      (fixedModulusTransformErrorEnvelope_primorial_le cutoff)).trans_lt
        (hEnvelope level)

end Submission.SievePrimorialInteractionDecay
