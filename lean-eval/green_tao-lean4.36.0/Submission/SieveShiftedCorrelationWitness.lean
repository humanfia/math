import Submission.SieveShiftedMajorantCorrelation

open scoped BigOperators Topology

namespace Submission.SieveShiftedCorrelationWitness

open Filter Finset
open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.RelativeSzemeredi
open Submission.SieveExpansion
open Submission.SieveMajorant
open Submission.SieveShiftedCoprimeCorrelationLocal
open Submission.SieveShiftedCoprimeCorrelationMoment
open Submission.SieveShiftedCoprimeCorrelationZero
open Submission.SieveShiftedMajorantCorrelation

theorem eventually_eventually_all_shiftedCoprimeCorrelationWitness_moments_le
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ ambient : ℕ in atTop,
        ∀ exponent ∈ Icc 1
          (relativeBudget length hLength density hDensity hDensityUpper).momentOrder,
          ∀ hAmbient : 0 < ambient,
            zmodAverage hAmbient (fun difference : ZMod ambient =>
              shiftedCoprimeCorrelationWitness cutoff
                  (sieveLevel
                    (sieveExponent length hLength density hDensity hDensityUpper)
                    ambient)
                  (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
                  (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
                  difference ^ exponent) ≤
              (relativeBudget length hLength density hDensity hDensityUpper).momentValueBound := by
  let support := Icc 1
    (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
  have hCutoff : ∀ᶠ cutoff : ℕ in atTop,
      ∀ exponent ∈ support,
        ∀ᶠ ambient : ℕ in atTop,
          ∀ hAmbient : 0 < ambient,
            zmodAverage hAmbient (fun difference : ZMod ambient =>
              shiftedCoprimeCorrelationWitness cutoff
                  (sieveLevel
                    (sieveExponent length hLength density hDensity hDensityUpper)
                    ambient)
                  (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
                  (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
                  difference ^ exponent) ≤
              (relativeBudget length hLength density hDensity hDensityUpper).momentValueBound := by
    apply (Finset.eventually_all support).2
    intro exponent hExponent
    have hBounds := Finset.mem_Icc.mp hExponent
    exact eventually_eventually_zmodAverage_shiftedCoprimeCorrelationWitness_pow_le_budget
      length hLength density hDensity hDensityUpper hBounds.1 hBounds.2
  filter_upwards [hCutoff] with cutoff hCutoff
  simpa only [support] using (Finset.eventually_all support).2 hCutoff

theorem eventually_primorialEnvelopingMajorant_correlationWitnessWithin
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ ambient : ℕ in atTop,
        ∀ {residue : ℕ} (hAmbient : 0 < ambient),
          0 < residue →
          residue.Coprime (primorial cutoff) →
          CorrelationConditionWithin
            (relativeBudget length hLength density hDensity hDensityUpper)
            ambient hAmbient
            (envelopingMajorant (primorial cutoff) residue
              (sieveLevel
                (sieveExponent length hLength density hDensity hDensityUpper)
                ambient)) := by
  let budget := relativeBudget length hLength density hDensity hDensityUpper
  let exponent := sieveExponent length hLength density hDensity hDensityUpper
  have hMoments :=
    eventually_eventually_all_shiftedCoprimeCorrelationWitness_moments_le
      length hLength density hDensity hDensityUpper
  have hCorrelations := eventually_shiftedEnvelopingMajorant_correlation_le
    length hLength density hDensity hDensityUpper
  filter_upwards [hMoments, hCorrelations] with cutoff hMoments hCorrelations
  have hZero := eventually_shiftedCoprimeCorrelationWitness_zero_le_sqrt
    length hLength density hDensity hDensityUpper cutoff
  filter_upwards [hMoments, hCorrelations, hZero] with ambient hMoments hCorrelations hZero
  intro residue hAmbient hResiduePositive hResidueCoprime
  refine ⟨{
    witness := shiftedCoprimeCorrelationWitness cutoff
      (sieveLevel exponent ambient) budget.correlationTermCount budget.momentOrder
    witness_nonnegative := ?_
    witness_zero_le := ?_
    moment_le := ?_
    correlation_le := ?_ }⟩
  · intro difference
    exact shiftedCoprimeCorrelationWitness_nonnegative cutoff
      (sieveLevel exponent ambient) budget.correlationTermCount budget.momentOrder
      difference
  · simpa only [budget, exponent] using hZero
  · intro moment hMomentPositive hMomentBound
    exact hMoments moment
      (Finset.mem_Icc.mpr ⟨hMomentPositive, by simpa only [budget] using hMomentBound⟩)
      hAmbient
  · intro terms hTermsPositive hTermsBound shifts
    exact hCorrelations terms
      (Finset.mem_Icc.mpr ⟨hTermsPositive, by simpa only [budget] using hTermsBound⟩)
      shifts hAmbient hResiduePositive hResidueCoprime

end Submission.SieveShiftedCorrelationWitness
