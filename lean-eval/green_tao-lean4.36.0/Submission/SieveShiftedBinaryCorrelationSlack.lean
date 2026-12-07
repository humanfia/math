import Submission.SieveShiftedBinaryMainCorrelation

open scoped BigOperators Topology

namespace Submission.SieveShiftedBinaryCorrelationSlack

open Filter Finset
open Submission.Pseudorandom
open Submission.RelativeSzemeredi
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveCollisionPairBound
open Submission.SieveExpansion
open Submission.SieveFixedPatternLocal
open Submission.SieveIndependentMain
open Submission.SieveMajorant
open Submission.SievePrimorialLatticeDiagonal
open Submission.SievePrimorialLocalTerm
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveShiftedBinaryAssembly
open Submission.SieveShiftedBinaryMainCorrelation
open Submission.SieveShiftedBinaryPatterns
open Submission.SieveShiftedCoprimeCenteredAggregate
open Submission.SieveShiftedCoprimeCorrelationLocal
open Submission.SieveShiftedCoprimeEulerSeparation
open Submission.SieveShiftedCorrelationInteractionDecomposition
open Submission.SieveShiftedCorrelationScaling
open Submission.SieveShiftedEulerSeparation
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPatternCorrelation
open Submission.SieveShiftedPatternTranslation
open Submission.SieveSignedPattern
open Submission.SieveWrapCells

theorem eventually_primorialIndependentMainTerm_normalized_le_three_halves
    (cutoff terms : ℕ) :
    ∀ᶠ level : ℕ in atTop,
      majorantNormalizer (primorial cutoff) level ^ terms *
        independentSignedMainTerm level terms (primorial cutoff) ≤ (3 : ℝ) / 2 := by
  have hLimit := tendsto_primorialIndependentMainTerm_normalized cutoff terms
  exact ((tendsto_order.1 hLimit).2 (3 / 2) (by norm_num)).mono
    fun _level hLevel => hLevel.le

theorem eventually_sieveLevel_primorialIndependentMainTerm_le_three_halves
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
            terms (primorial cutoff) ≤ (3 : ℝ) / 2 := by
  rw [Finset.eventually_all]
  intro terms hTerms
  exact (tendsto_sieveLevel_atTop
    (sieveExponent_pos length hLength density hDensity hDensityUpper)).eventually
      (eventually_primorialIndependentMainTerm_normalized_le_three_halves cutoff terms)

theorem normalized_shiftedAssignmentLocalTerm_add_half_le_correlationSum
    {ambient terms level termBound momentBound cutoff residue : ℕ}
    (hAmbient : 0 < ambient) (hTerms : 2 ≤ terms)
    (hTermsBound : terms ≤ termBound) (shifts : Fin terms → ZMod ambient)
    (hIndependent : majorantNormalizer (primorial cutoff) level ^ terms *
        independentSignedMainTerm level terms (primorial cutoff) ≤ (3 : ℝ) / 2)
    (hInteraction : |majorantNormalizer (primorial cutoff) level ^ terms *
        signedAssignmentInteractionError level (primorial cutoff) residue
          (shiftedFamily shifts)| ≤
      (shiftedCorrelationEulerScale termBound momentBound / 4) *
          (∏ pair ∈ distinctFormPairs terms,
            shiftedPairCollisionEulerProduct level terms
              (shifts pair.1) (shifts pair.2)) +
        normalizedAllocationFixedKernel (primorial cutoff)
            (primorialTransformEnvelopeConstant cutoff) ^ terms *
          ((∏ pair ∈ distinctFormPairs terms,
            coprimeShiftedPairCollisionEulerProduct
              (primorial cutoff) level terms
                (shifts pair.1) (shifts pair.2)) - 1)) :
    majorantNormalizer (primorial cutoff) level ^ terms *
          signedAssignmentLocalTerm level (primorial cutoff) residue
            (shiftedFamily shifts) + (1 : ℝ) / 2 ≤
      PairCorrelationSum
        (shiftedCoprimeCorrelationWitness
          cutoff level termBound momentBound) shifts := by
  have hGeneric := shiftedCorrelationQuarter_mul_pairCollisionProduct_le_genericWitness
    (level := level) (momentBound := momentBound)
    hAmbient hTerms hTermsBound shifts
  have hCollision :=
    normalized_coprimeShiftedCollisionProduct_sub_one_le_envelope
      hAmbient hTerms hTermsBound cutoff level shifts
  have hComponents := two_add_component_pairCorrelationSums_le_witness
    hTerms cutoff level termBound momentBound shifts
  rw [signedAssignmentLocalTerm_eq_independent_add_error, mul_add]
  calc
    (majorantNormalizer (primorial cutoff) level ^ terms *
          independentSignedMainTerm level terms (primorial cutoff) +
        majorantNormalizer (primorial cutoff) level ^ terms *
          signedAssignmentInteractionError level (primorial cutoff) residue
            (shiftedFamily shifts)) + (1 : ℝ) / 2 ≤
      2 + |majorantNormalizer (primorial cutoff) level ^ terms *
          signedAssignmentInteractionError level (primorial cutoff) residue
            (shiftedFamily shifts)| := by
        have hError := le_abs_self
          (majorantNormalizer (primorial cutoff) level ^ terms *
            signedAssignmentInteractionError level (primorial cutoff) residue
              (shiftedFamily shifts))
        linarith
    _ ≤ 2 +
        ((shiftedCorrelationEulerScale termBound momentBound / 4) *
            (∏ pair ∈ distinctFormPairs terms,
              shiftedPairCollisionEulerProduct level terms
                (shifts pair.1) (shifts pair.2)) +
          normalizedAllocationFixedKernel (primorial cutoff)
              (primorialTransformEnvelopeConstant cutoff) ^ terms *
            ((∏ pair ∈ distinctFormPairs terms,
              coprimeShiftedPairCollisionEulerProduct
                (primorial cutoff) level terms
                  (shifts pair.1) (shifts pair.2)) - 1)) := by
      linarith
    _ ≤ 2 + PairCorrelationSum
          (shiftedCoprimeCorrelationGenericWitness level termBound momentBound) shifts +
        PairCorrelationSum
          (normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound) shifts := by
      linarith
    _ ≤ PairCorrelationSum
        (shiftedCoprimeCorrelationWitness
          cutoff level termBound momentBound) shifts := hComponents

theorem eventually_normalized_shiftedAssignmentLocalTerm_add_half_le_correlationSum
    (termBound momentBound : ℕ) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ terms ∈ Icc 2 termBound,
        ∀ {ambient level residue : ℕ} (shifts : Fin terms → ZMod ambient),
          0 < ambient → 3 ≤ level → residue.Coprime (primorial cutoff) →
          majorantNormalizer (primorial cutoff) level ^ terms *
              independentSignedMainTerm level terms (primorial cutoff) ≤ (3 : ℝ) / 2 →
          majorantNormalizer (primorial cutoff) level ^ terms *
                signedAssignmentLocalTerm level (primorial cutoff) residue
                  (shiftedFamily shifts) + (1 : ℝ) / 2 ≤
            PairCorrelationSum
              (shiftedCoprimeCorrelationWitness
                cutoff level termBound momentBound) shifts := by
  filter_upwards
      [eventually_normalized_shiftedInteraction_le_genericQuarter_add_collision
        termBound momentBound] with cutoff hInteraction
  intro terms hTerms ambient level residue shifts hAmbient hLevel hResidue hIndependent
  have hTermsBounds : 2 ≤ terms ∧ terms ≤ termBound := by
    simpa only [Finset.mem_Icc] using hTerms
  exact normalized_shiftedAssignmentLocalTerm_add_half_le_correlationSum
    hAmbient hTermsBounds.1 hTermsBounds.2 shifts hIndependent
      (hInteraction terms hTerms shifts hLevel hResidue)

theorem eventually_normalized_shiftedBinaryMainTerm_add_half_le_correlationSum
    (termBound momentBound : ℕ) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ terms ∈ Icc 2 termBound,
        ∀ {ambient level residue : ℕ} (shifts : Fin terms → ZMod ambient)
          (hAmbient : 0 < ambient),
          3 ≤ level → residue.Coprime (primorial cutoff) →
          majorantNormalizer (primorial cutoff) level ^ terms *
              independentSignedMainTerm level terms (primorial cutoff) ≤ (3 : ℝ) / 2 →
          majorantNormalizer (primorial cutoff) level ^ terms *
              shiftedSignedFixedPatternMainTerm level ambient (primorial cutoff)
                residue hAmbient shifts + (1 : ℝ) / 2 ≤
            PairCorrelationSum
              (shiftedCoprimeCorrelationWitness
                cutoff level termBound momentBound) shifts := by
  filter_upwards
      [eventually_normalized_shiftedAssignmentLocalTerm_add_half_le_correlationSum
        termBound momentBound] with cutoff hLocal
  intro terms hTerms ambient level residue shifts hAmbient hLevel hResidue hIndependent
  let witness : ZMod ambient → ℝ :=
    shiftedCoprimeCorrelationWitness cutoff level termBound momentBound
  have hPatternLocal : ∀ pattern ∈ shiftedWrapPatternSupport terms,
      fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
          (majorantNormalizer (primorial cutoff) level ^ terms *
              signedFixedPatternLocalTerm level (primorial cutoff) residue ambient
                (shiftedFamily shifts) pattern + (1 : ℝ) / 2) ≤
        fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
          PairCorrelationSum witness shifts := by
    intro pattern hPattern
    by_cases hCell :
        (affineWrapCell hAmbient (shiftedFamily shifts) pattern).Nonempty
    · obtain ⟨cellPoint, hCellPoint⟩ := hCell
      have hPatternPoint :
          affineWrapPattern (shiftedFamily shifts) cellPoint = pattern :=
        (mem_affineWrapCell hAmbient (shiftedFamily shifts) pattern cellPoint).mp
          hCellPoint
      let translatedShifts : Fin terms → ZMod ambient :=
        fun index => cellPoint 0 + shifts index
      have hTranslatedLocal :
          majorantNormalizer (primorial cutoff) level ^ terms *
                signedFixedPatternLocalTerm level (primorial cutoff) residue ambient
                  (shiftedFamily shifts) pattern + (1 : ℝ) / 2 ≤
            PairCorrelationSum witness translatedShifts := by
        rw [signedFixedPatternLocalTerm_eq_shiftedFamily,
          signedAssignmentLocalTerm_shiftedPatternFamily_eq_translatedShifts
            hAmbient (primorial cutoff) residue shifts pattern cellPoint hPatternPoint]
        exact hLocal terms hTerms translatedShifts hAmbient hLevel hResidue hIndependent
      rw [pairCorrelationSum_translatedShifts witness (cellPoint 0) shifts]
        at hTranslatedLocal
      exact mul_le_mul_of_nonneg_left hTranslatedLocal
        (fixedPatternWeight_nonnegative hAmbient (shiftedFamily shifts) pattern)
    · have hCellEmpty : affineWrapCell hAmbient (shiftedFamily shifts) pattern = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hCell
      have hWeight : fixedPatternWeight hAmbient (shiftedFamily shifts) pattern = 0 := by
        unfold fixedPatternWeight
        rw [hCellEmpty]
        simp
      simp [hWeight]
  have hHalf : (1 : ℝ) / 2 =
      ∑ pattern ∈ shiftedWrapPatternSupport terms,
        fixedPatternWeight hAmbient (shiftedFamily shifts) pattern * ((1 : ℝ) / 2) := by
    rw [← Finset.sum_mul, shiftedFixedPatternWeight_sum hAmbient shifts, one_mul]
  rw [shiftedSignedFixedPatternMainTerm_eq_patternSum hAmbient shifts,
    Finset.mul_sum, hHalf, ← Finset.sum_add_distrib]
  calc
    ∑ pattern ∈ shiftedWrapPatternSupport terms,
        (majorantNormalizer (primorial cutoff) level ^ terms *
            (fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
              signedFixedPatternLocalTerm level (primorial cutoff) residue ambient
                (shiftedFamily shifts) pattern) +
          fixedPatternWeight hAmbient (shiftedFamily shifts) pattern * ((1 : ℝ) / 2)) =
      ∑ pattern ∈ shiftedWrapPatternSupport terms,
        fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
          (majorantNormalizer (primorial cutoff) level ^ terms *
              signedFixedPatternLocalTerm level (primorial cutoff) residue ambient
                (shiftedFamily shifts) pattern + (1 : ℝ) / 2) := by
        apply Finset.sum_congr rfl
        intro pattern hPattern
        ring
    _ ≤ ∑ pattern ∈ shiftedWrapPatternSupport terms,
        fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
          PairCorrelationSum witness shifts := by
      exact Finset.sum_le_sum fun pattern hPattern => hPatternLocal pattern hPattern
    _ = PairCorrelationSum witness shifts := by
      rw [← Finset.sum_mul, shiftedFixedPatternWeight_sum hAmbient shifts, one_mul]

end Submission.SieveShiftedBinaryCorrelationSlack
