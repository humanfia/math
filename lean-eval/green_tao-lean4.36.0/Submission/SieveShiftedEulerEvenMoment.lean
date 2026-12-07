import Submission.SieveShiftedEulerEvenEnvelope
import Submission.SieveShiftedEulerZeroDecay

open scoped BigOperators Topology

namespace Submission.SieveShiftedEulerEvenMoment

open Filter Finset
open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SievePrimorialBudgetAdmissibility
open Submission.SieveShiftedEulerEvenEnvelope
open Submission.SieveShiftedEulerMomentBound
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerZModMoment
open Submission.SieveShiftedEulerZeroDecay
open Submission.SieveSignedPrimeOuter

noncomputable def shiftedPairEvenEulerMomentBound
    (terms exponent : ℕ) : ℝ :=
  (2 : ℝ) ^ exponent * shiftedPairEulerMomentBound terms exponent

lemma shiftedPairEvenEulerMomentBound_nonnegative
    (terms exponent : ℕ) :
    0 ≤ shiftedPairEvenEulerMomentBound terms exponent := by
  unfold shiftedPairEvenEulerMomentBound
  exact mul_nonneg (by positivity)
    (shiftedPairEulerMomentBound_positive terms exponent).le

theorem zmodAverage_shiftedPairEvenNaturalEulerEnvelope_pow_le
    {ambient terms exponent : ℕ} (hAmbient : 0 < ambient)
    (hExponent : 1 ≤ exponent) (support : Finset ℕ)
    (hPrimes : ∀ prime ∈ support, prime.Prime) :
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedPairEvenNaturalEulerEnvelope terms support difference ^ exponent) ≤
      shiftedPairEvenNaturalEulerEnvelope terms support (0 : ZMod ambient) ^ exponent /
          (ambient : ℝ) +
        shiftedPairEvenEulerMomentBound terms exponent := by
  have hNegativeAverage :
      zmodAverage hAmbient (fun difference : ZMod ambient =>
          shiftedPairNaturalEulerProduct terms support (-difference).val ^ exponent) =
        zmodAverage hAmbient (fun difference : ZMod ambient =>
          shiftedPairNaturalEulerProduct terms support difference.val ^ exponent) := by
    simpa only [Equiv.neg_apply] using
      (zmodAverage_equiv hAmbient (Equiv.neg (ZMod ambient))
        (fun difference : ZMod ambient =>
          shiftedPairNaturalEulerProduct terms support difference.val ^ exponent))
  have hNaturalMoment := zmodAverage_shiftedPairNaturalEulerProduct_pow_le
    (terms := terms) (exponent := exponent) hAmbient support hPrimes
  calc
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedPairEvenNaturalEulerEnvelope terms support difference ^ exponent) ≤
      zmodAverage hAmbient (fun difference : ZMod ambient =>
        (2 : ℝ) ^ (exponent - 1) *
          (shiftedPairNaturalEulerProduct terms support difference.val ^ exponent +
            shiftedPairNaturalEulerProduct terms support
              (-difference).val ^ exponent)) := by
        apply zmodAverage_mono hAmbient
        intro difference
        unfold shiftedPairEvenNaturalEulerEnvelope
        exact add_pow_le
          (shiftedPairNaturalEulerProduct_nonnegative terms support difference.val)
          (shiftedPairNaturalEulerProduct_nonnegative terms support (-difference).val)
          exponent
    _ = (2 : ℝ) ^ (exponent - 1) *
        (zmodAverage hAmbient (fun difference : ZMod ambient =>
            shiftedPairNaturalEulerProduct terms support difference.val ^ exponent) +
          zmodAverage hAmbient (fun difference : ZMod ambient =>
            shiftedPairNaturalEulerProduct terms support
              (-difference).val ^ exponent)) := by
      rw [zmodAverage_smul, zmodAverage_add]
    _ = (2 : ℝ) ^ exponent *
        zmodAverage hAmbient (fun difference : ZMod ambient =>
          shiftedPairNaturalEulerProduct terms support difference.val ^ exponent) := by
      rw [hNegativeAverage, ← two_mul, ← mul_assoc, ← pow_succ]
      rw [Nat.sub_add_cancel hExponent]
    _ ≤ (2 : ℝ) ^ exponent *
        (shiftedPairNaturalEulerProduct terms support 0 ^ exponent /
            (ambient : ℝ) +
          shiftedPairEulerMomentBound terms exponent) :=
      mul_le_mul_of_nonneg_left hNaturalMoment (by positivity)
    _ = shiftedPairEvenNaturalEulerEnvelope terms support 0 ^ exponent /
          (ambient : ℝ) +
        shiftedPairEvenEulerMomentBound terms exponent := by
      rw [shiftedPairEvenNaturalEulerEnvelope_zero]
      unfold shiftedPairEvenEulerMomentBound
      rw [mul_pow]
      ring

theorem tendsto_shiftedPairEvenEuler_zeroMoment_div_ambient
    (terms moment : ℕ) {exponent : ℝ}
    (hExponent : 0 < exponent)
    (hSmall : exponent *
      (shiftedPairEulerZeroMomentExponent terms moment : ℕ) < 1) :
    Tendsto (fun ambient : ℕ =>
      shiftedPairEvenNaturalEulerEnvelope terms
          (assignmentPrimeRange (sieveLevel exponent ambient) terms)
          (0 : ZMod ambient) ^ moment /
        ambient) atTop (𝓝 0) := by
  have hBase := tendsto_shiftedPairEuler_zeroMoment_div_ambient
    terms moment hExponent hSmall
  have hFunction : (fun ambient : ℕ =>
      shiftedPairEvenNaturalEulerEnvelope terms
          (assignmentPrimeRange (sieveLevel exponent ambient) terms)
          (0 : ZMod ambient) ^ moment /
        ambient) =
      fun ambient : ℕ => (2 : ℝ) ^ moment *
        (shiftedPairNaturalEulerProduct terms
            (assignmentPrimeRange (sieveLevel exponent ambient) terms) 0 ^ moment /
          ambient) := by
    funext ambient
    rw [shiftedPairEvenNaturalEulerEnvelope_zero, mul_pow]
    ring
  rw [hFunction]
  simpa using hBase.const_mul ((2 : ℝ) ^ moment)

theorem tendsto_shiftedPairEvenEuler_zeroMoment_div_ambient_sieveExponent
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {terms moment : ℕ}
    (hTerms : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount)
    (hMoment : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder) :
    Tendsto (fun ambient : ℕ =>
      shiftedPairEvenNaturalEulerEnvelope terms
          (assignmentPrimeRange
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient)
            terms)
          (0 : ZMod ambient) ^ moment /
        ambient) atTop (𝓝 0) := by
  exact tendsto_shiftedPairEvenEuler_zeroMoment_div_ambient terms moment
    (sieveExponent_pos length hLength density hDensity hDensityUpper)
    (sieveExponent_mul_shiftedPairEulerZeroMomentExponent_lt_one
      length hLength density hDensity hDensityUpper hTerms hMoment)

end Submission.SieveShiftedEulerEvenMoment
