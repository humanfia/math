import Submission.SieveShiftedEulerEvenMoment
import Submission.SieveShiftedEulerPairProduct
import Submission.SieveShiftedEulerPoweredSmallness

open scoped BigOperators Topology

namespace Submission.SieveShiftedEulerPoweredMoment

open Filter
open Submission.FiniteAverage
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SievePrimorialBudgetAdmissibility
open Submission.SieveShiftedEulerEvenMoment
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedEulerPoweredSmallness
open Submission.SieveSignedPrimeOuter

noncomputable def shiftedPairPoweredEulerMomentBound
    (terms moment : ℕ) : ℝ :=
  1 + shiftedPairEvenEulerMomentBound terms
    (shiftedOrderedDistinctPairCount terms * moment)

lemma shiftedPairPoweredEulerMomentBound_pos
    (terms moment : ℕ) :
    0 < shiftedPairPoweredEulerMomentBound terms moment := by
  unfold shiftedPairPoweredEulerMomentBound
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (shiftedPairEvenEulerMomentBound_nonnegative terms _)

theorem zmodAverage_shiftedPairPoweredEulerEnvelope_pow_le
    {ambient terms moment : ℕ} (hAmbient : 0 < ambient)
    (hTerms : 2 ≤ terms) (hMoment : 1 ≤ moment) (level : ℕ) :
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedPairPoweredEulerEnvelope level terms difference ^ moment) ≤
      shiftedPairPoweredEulerEnvelope level terms (0 : ZMod ambient) ^ moment /
          (ambient : ℝ) +
        shiftedPairEvenEulerMomentBound terms
          (shiftedOrderedDistinctPairCount terms * moment) := by
  have hEffectiveMoment :
      1 ≤ shiftedOrderedDistinctPairCount terms * moment := by
    exact Nat.mul_pos (shiftedOrderedDistinctPairCount_pos hTerms) hMoment
  simpa only [shiftedPairPoweredEulerEnvelope, pow_mul] using
    (zmodAverage_shiftedPairEvenNaturalEulerEnvelope_pow_le
      hAmbient hEffectiveMoment (assignmentPrimeRange level terms)
      (fun _prime hPrime => prime_of_mem_assignmentPrimeRange hPrime))

theorem tendsto_shiftedPairPoweredEuler_zeroMoment_div_ambient_sieveExponent
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {terms moment : ℕ}
    (hTermsBudget : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount)
    (hMoment : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder) :
    Tendsto (fun ambient : ℕ =>
      shiftedPairPoweredEulerEnvelope
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          terms (0 : ZMod ambient) ^ moment /
        ambient) atTop (𝓝 0) := by
  have hSmall :=
    sieveExponent_mul_shiftedPairEulerPoweredZeroMomentExponent_lt_one
      length hLength density hDensity hDensityUpper hTermsBudget hMoment
  simpa only [shiftedPairPoweredEulerEnvelope, pow_mul] using
    (tendsto_shiftedPairEvenEuler_zeroMoment_div_ambient terms
      (shiftedOrderedDistinctPairCount terms * moment)
      (sieveExponent_pos length hLength density hDensity hDensityUpper) hSmall)

theorem eventually_zmodAverage_shiftedPairPoweredEulerEnvelope_pow_le
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {terms moment : ℕ}
    (hTerms : 2 ≤ terms)
    (hTermsBudget : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount)
    (hMomentPositive : 1 ≤ moment)
    (hMomentBudget : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder) :
    ∀ᶠ ambient : ℕ in atTop, ∀ hAmbient : 0 < ambient,
      zmodAverage hAmbient (fun difference : ZMod ambient =>
          shiftedPairPoweredEulerEnvelope
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient)
            terms difference ^ moment) ≤
        shiftedPairPoweredEulerMomentBound terms moment := by
  have hZero :=
    tendsto_shiftedPairPoweredEuler_zeroMoment_div_ambient_sieveExponent
      length hLength density hDensity hDensityUpper hTermsBudget hMomentBudget
  have hZeroSmall : ∀ᶠ ambient : ℕ in atTop,
      shiftedPairPoweredEulerEnvelope
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          terms (0 : ZMod ambient) ^ moment /
        ambient < 1 :=
    (tendsto_order.1 hZero).2 1 zero_lt_one
  filter_upwards [eventually_ge_atTop 1, hZeroSmall] with ambient hAmbient hZeroSmall
  intro hAmbientPositive
  have hAverage := zmodAverage_shiftedPairPoweredEulerEnvelope_pow_le
    hAmbientPositive hTerms hMomentPositive
    (sieveLevel
      (sieveExponent length hLength density hDensity hDensityUpper) ambient)
  unfold shiftedPairPoweredEulerMomentBound
  exact hAverage.trans (by linarith)

end Submission.SieveShiftedEulerPoweredMoment
