import Submission.SieveShiftedCorrelationLocal
import Submission.SievePrimorialLocalTerm
import Submission.SievePrimorialLatticeDiagonal

open scoped Topology

namespace Submission.SieveShiftedCorrelationIndependent

open Filter Finset
open Submission.RelativeSzemeredi
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveMajorant
open Submission.SievePrimorialLatticeDiagonal
open Submission.SievePrimorialLocalTerm

theorem eventually_primorialIndependentMainTerm_normalized_le_two
    (cutoff terms : ℕ) :
    ∀ᶠ level : ℕ in atTop,
      majorantNormalizer (primorial cutoff) level ^ terms *
        independentSignedMainTerm level terms (primorial cutoff) ≤ 2 := by
  have hLimit := tendsto_primorialIndependentMainTerm_normalized cutoff terms
  exact ((tendsto_order.1 hLimit).2 2 (by norm_num)).mono fun _level hLevel => hLevel.le

theorem eventually_sieveLevel_primorialIndependentMainTerm_le_two
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    (cutoff : ℕ) :
    ∀ᶠ ambient : ℕ in atTop,
      ∀ terms ∈ Icc 2
        (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount,
        majorantNormalizer (primorial cutoff)
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient) ^ terms *
          independentSignedMainTerm
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient)
            terms (primorial cutoff) ≤ 2 := by
  let support := Icc 2
    (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
  rw [Finset.eventually_all]
  intro terms hTerms
  have hLevel := eventually_primorialIndependentMainTerm_normalized_le_two cutoff terms
  exact (tendsto_sieveLevel_atTop
    (sieveExponent_pos length hLength density hDensity hDensityUpper)).eventually hLevel

end Submission.SieveShiftedCorrelationIndependent
