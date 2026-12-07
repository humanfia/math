import Submission.SieveSelbergDiagonalComparison

open scoped BigOperators

namespace Submission.SieveSelbergUniformVaryingModulus

open Finset
open Submission.SieveExpansion
open Submission.SieveSelbergNormalization
open Submission.SieveSelbergSmoothMass
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSelbergTransformExpansion

lemma floorScaledTransform_mul_squarefree_error_le_smoothEnvelope
    {level wModulus divisor factorsProduct : ℕ}
    (hDivisorPositive : 0 < divisor)
    (hCoprime : wModulus.Coprime factorsProduct)
    (hSquarefree : Squarefree factorsProduct) :
    |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
          (level / divisor) (wModulus * factorsProduct) -
      ((wModulus : ℝ) / Nat.totient wModulus) *
        factoredReciprocalPartialSum (level / divisor)
          factorsProduct.primeFactors| ≤
      ∑ factor ∈ (Icc 1 (level / divisor)).filter
          (fun factor => factor ∈ Nat.factoredNumbers factorsProduct.primeFactors),
        (factor : ℝ)⁻¹ *
          fixedModulusTransformErrorEnvelope wModulus
            (level / (divisor * factor)) := by
  have hBase :=
    abs_coprimeMoebiusLogTransform_mul_squarefree_sub_smoothMain_le
      hCoprime hSquarefree ((level : ℝ) / divisor) (level / divisor)
  refine hBase.trans ?_
  apply Finset.sum_le_sum
  intro factor hFactor
  have hFactorInterval := Finset.mem_Icc.mp (Finset.mem_filter.mp hFactor).1
  have hProductPositive := Nat.mul_pos hDivisorPositive hFactorInterval.1
  have hProductLevel : divisor * factor ≤ level := by
    have hFactorBound :=
      (Nat.le_div_iff_mul_le hDivisorPositive).mp hFactorInterval.2
    simpa [Nat.mul_comm] using hFactorBound
  have hEnvelope := abs_floorScaledTransform_sub_limit_le_envelope
    (modulus := wModulus) hProductPositive hProductLevel
  have hScale :
      ((level : ℝ) / divisor) / factor =
        (level : ℝ) / (divisor * factor) := by
    simpa only [Nat.cast_mul] using
      (real_div_nat_mul (level : ℝ) divisor factor).symm
  have hBound : (level / divisor) / factor =
      level / (divisor * factor) := Nat.div_div_eq_div_mul level divisor factor
  rw [hScale, hBound]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Nat.cast_mul] using hEnvelope)
    (inv_nonneg.mpr (Nat.cast_nonneg factor))

theorem abs_floorScaledTransform_mul_squarefree_le_factoredMass
    {level wModulus divisor factorsProduct : ℕ} {constant : ℝ}
    (hW : 0 < wModulus) (hDivisorPositive : 0 < divisor)
    (hCoprime : wModulus.Coprime factorsProduct)
    (hSquarefree : Squarefree factorsProduct)
    (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
        (level / divisor) (wModulus * factorsProduct)| ≤
      (constant + (wModulus : ℝ) / Nat.totient wModulus) *
        factoredReciprocalMass factorsProduct.primeFactors := by
  let partialMass :=
    factoredReciprocalPartialSum (level / divisor) factorsProduct.primeFactors
  let fullMass := factoredReciprocalMass factorsProduct.primeFactors
  let coefficient := (wModulus : ℝ) / Nat.totient wModulus
  have hCoefficient : 0 ≤ coefficient := by
    unfold coefficient
    positivity
  have hPartial : 0 ≤ partialMass := by
    exact factoredReciprocalPartialSum_nonnegative _ _
  have hPartialFull : partialMass ≤ fullMass := by
    exact factoredReciprocalPartialSum_le_mass _ _
  have hError := floorScaledTransform_mul_squarefree_error_le_smoothEnvelope
    (level := level) hDivisorPositive hCoprime hSquarefree
  have hErrorBound :
      |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) (wModulus * factorsProduct) -
          coefficient * partialMass| ≤ constant * partialMass := by
    refine hError.trans ?_
    calc
      (∑ factor ∈ (Icc 1 (level / divisor)).filter
            (fun factor => factor ∈
              Nat.factoredNumbers factorsProduct.primeFactors),
          (factor : ℝ)⁻¹ *
            fixedModulusTransformErrorEnvelope wModulus
              (level / (divisor * factor))) ≤
          ∑ factor ∈ (Icc 1 (level / divisor)).filter
            (fun factor => factor ∈
              Nat.factoredNumbers factorsProduct.primeFactors),
            (factor : ℝ)⁻¹ * constant := by
        apply Finset.sum_le_sum
        intro factor hFactor
        exact mul_le_mul_of_nonneg_left (hEnvelope _)
          (inv_nonneg.mpr (Nat.cast_nonneg factor))
      _ = constant * partialMass := by
        unfold partialMass factoredReciprocalPartialSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro factor hFactor
        ring
  calc
    |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
        (level / divisor) (wModulus * factorsProduct)| =
        |(coprimeMoebiusLogTransform ((level : ℝ) / divisor)
              (level / divisor) (wModulus * factorsProduct) -
            coefficient * partialMass) + coefficient * partialMass| := by
      congr 1
      ring
    _ ≤ |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) (wModulus * factorsProduct) -
          coefficient * partialMass| +
        |coefficient * partialMass| := abs_add_le _ _
    _ ≤ constant * partialMass + coefficient * partialMass := by
      rw [abs_mul, abs_of_nonneg hCoefficient, abs_of_nonneg hPartial]
      exact add_le_add hErrorBound le_rfl
    _ = (constant + coefficient) * partialMass := by ring
    _ ≤ (constant + coefficient) * fullMass :=
      mul_le_mul_of_nonneg_left hPartialFull
        (add_nonneg hConstant hCoefficient)
    _ = _ := by rfl

end Submission.SieveSelbergUniformVaryingModulus
