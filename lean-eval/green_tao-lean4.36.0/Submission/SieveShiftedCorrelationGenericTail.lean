import Submission.SievePrimorialInteractionDecay
import Submission.SieveShiftedCoprimeEulerSeparation
import Submission.SieveShiftedCorrelationScaling

open scoped BigOperators Topology

namespace Submission.SieveShiftedCorrelationGenericTail

open Filter Finset
open Submission.SieveAllocationCoprimeOuter
open Submission.SieveAllocationPrimewiseBound
open Submission.SievePrimorialInteractionDecay
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveShiftedCoprimeEulerSeparation
open Submission.SieveShiftedCorrelationScaling
open Submission.SieveShiftedEulerSeparation
open Submission.SieveSignedPrimeOuter

theorem coprimeShiftedPairCollisionProduct_le_unfiltered
    {ambient terms : ℕ} (cutoff level : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    (∏ pair ∈ Submission.SieveCollisionPairBound.distinctFormPairs terms,
        coprimeShiftedPairCollisionEulerProduct
          (primorial cutoff) level terms (shifts pair.1) (shifts pair.2)) ≤
      ∏ pair ∈ Submission.SieveCollisionPairBound.distinctFormPairs terms,
        shiftedPairCollisionEulerProduct
          level terms (shifts pair.1) (shifts pair.2) := by
  apply Finset.prod_le_prod₀
  · intro pair hPair
    exact zero_le_one.trans
      (one_le_coprimeShiftedPairCollisionEulerProduct
        (primorial cutoff) level terms (shifts pair.1) (shifts pair.2))
  · intro pair hPair
    exact coprimeShiftedPairCollisionEulerProduct_le
      (primorial cutoff) level terms (shifts pair.1) (shifts pair.2)

theorem eventually_primorialGenericTail_mul_coprimeShiftedPairProducts_le
    (termBound momentBound : ℕ) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ terms ∈ Icc 2 termBound,
        ∀ {ambient : ℕ} (level : ℕ)
          (shifts : Fin terms → ZMod ambient),
          normalizedAllocationFixedKernel (primorial cutoff)
                (primorialTransformEnvelopeConstant cutoff) ^ terms *
              ((∏ prime ∈ assignmentPrimeRange level terms,
                (1 + coprimeAllocationPrimeDecayWeight
                  (primorial cutoff) terms prime)) - 1) *
              (∏ pair ∈
                  Submission.SieveCollisionPairBound.distinctFormPairs terms,
                coprimeShiftedPairCollisionEulerProduct
                  (primorial cutoff) level terms
                    (shifts pair.1) (shifts pair.2)) ≤
            (shiftedCorrelationEulerScale termBound momentBound / 4) *
              ∏ pair ∈
                  Submission.SieveCollisionPairBound.distinctFormPairs terms,
                shiftedPairCollisionEulerProduct
                  level terms (shifts pair.1) (shifts pair.2) := by
  let tolerance := shiftedCorrelationEulerScale termBound momentBound / 4
  have hTolerance : 0 < tolerance := by
    dsimp [tolerance]
    exact div_pos (shiftedCorrelationEulerScale_pos termBound momentBound)
      (by norm_num)
  have hUniform : ∀ᶠ cutoff : ℕ in atTop,
      ∀ terms ∈ Icc 2 termBound,
        ∀ level : ℕ,
          primorialAllocationInteractionEnvelope level terms cutoff < tolerance := by
    rw [Finset.eventually_all]
    intro terms hTerms
    exact eventually_primorialAllocationInteractionEnvelope_lt
      terms hTolerance
  filter_upwards [hUniform] with cutoff hCutoff
  intro terms hTerms ambient level shifts
  have hCoefficient :
      normalizedAllocationFixedKernel (primorial cutoff)
              (primorialTransformEnvelopeConstant cutoff) ^ terms *
            ((∏ prime ∈ assignmentPrimeRange level terms,
              (1 + coprimeAllocationPrimeDecayWeight
                (primorial cutoff) terms prime)) - 1) ≤ tolerance := by
    exact (hCutoff terms hTerms level).le
  have hFilteredNonnegative :
      0 ≤ ∏ pair ∈
          Submission.SieveCollisionPairBound.distinctFormPairs terms,
        coprimeShiftedPairCollisionEulerProduct
          (primorial cutoff) level terms (shifts pair.1) (shifts pair.2) := by
    exact Finset.prod_nonneg fun pair hPair => zero_le_one.trans
      (one_le_coprimeShiftedPairCollisionEulerProduct
        (primorial cutoff) level terms (shifts pair.1) (shifts pair.2))
  have hScaleNonnegative : 0 ≤ tolerance := hTolerance.le
  calc
    normalizedAllocationFixedKernel (primorial cutoff)
            (primorialTransformEnvelopeConstant cutoff) ^ terms *
          ((∏ prime ∈ assignmentPrimeRange level terms,
            (1 + coprimeAllocationPrimeDecayWeight
              (primorial cutoff) terms prime)) - 1) *
          (∏ pair ∈
              Submission.SieveCollisionPairBound.distinctFormPairs terms,
            coprimeShiftedPairCollisionEulerProduct
              (primorial cutoff) level terms
                (shifts pair.1) (shifts pair.2)) ≤
        tolerance *
          (∏ pair ∈
              Submission.SieveCollisionPairBound.distinctFormPairs terms,
            coprimeShiftedPairCollisionEulerProduct
              (primorial cutoff) level terms
                (shifts pair.1) (shifts pair.2)) :=
      mul_le_mul_of_nonneg_right hCoefficient hFilteredNonnegative
    _ ≤ tolerance *
          ∏ pair ∈
              Submission.SieveCollisionPairBound.distinctFormPairs terms,
            shiftedPairCollisionEulerProduct
              level terms (shifts pair.1) (shifts pair.2) :=
      mul_le_mul_of_nonneg_left
        (coprimeShiftedPairCollisionProduct_le_unfiltered cutoff level shifts)
        hScaleNonnegative
    _ = _ := by rfl

end Submission.SieveShiftedCorrelationGenericTail
