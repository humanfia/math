import Submission.SieveShiftedPatternTranslation

open scoped BigOperators Topology

namespace Submission.SieveShiftedPatternCorrelation

open Filter Finset
open Submission.LinearForms
open Submission.Pseudorandom
open Submission.SieveCellAssembly
open Submission.SieveExpansion
open Submission.SieveFixedPatternLocal
open Submission.SieveIndependentMain
open Submission.SieveMajorant
open Submission.SieveShiftedCoprimeCorrelationLocal
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPatternTranslation
open Submission.SieveSignedPattern
open Submission.SieveWrapCells

lemma pairCorrelationSum_translatedShifts
    {ambient terms : ℕ} (witness : ZMod ambient → ℝ)
    (base : ZMod ambient) (shifts : Fin terms → ZMod ambient) :
    PairCorrelationSum witness (fun index => base + shifts index) =
      PairCorrelationSum witness shifts := by
  unfold PairCorrelationSum
  apply Finset.sum_congr rfl
  intro first hFirst
  apply Finset.sum_congr rfl
  intro second hSecond
  rw [translatedShifts_sub]

theorem eventually_normalized_shiftedFixedPatternMainTerm_le_correlationSum
    (termBound momentBound : ℕ) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ terms ∈ Icc 2 termBound,
        ∀ {ambient level residue coefficientBound : ℕ}
          (shifts : Fin terms → ZMod ambient) (hAmbient : 0 < ambient),
          AffineForm.FamilyCoefficientsBounded coefficientBound
              (shiftedFamily shifts) →
          3 ≤ level →
          residue.Coprime (primorial cutoff) →
          majorantNormalizer (primorial cutoff) level ^ terms *
              independentSignedMainTerm level terms (primorial cutoff) ≤ 2 →
          majorantNormalizer (primorial cutoff) level ^ terms *
              signedFixedPatternMainTerm level ambient coefficientBound
                (primorial cutoff) residue hAmbient (shiftedFamily shifts) ≤
            PairCorrelationSum
              (shiftedCoprimeCorrelationWitness
                cutoff level termBound momentBound) shifts := by
  filter_upwards
      [eventually_normalized_shiftedAssignmentLocalTerm_le_coprimePairCorrelationSum
        termBound momentBound] with cutoff hLocal
  intro terms hTerms ambient level residue coefficientBound shifts hAmbient hBounded
    hLevel hResidue hIndependent
  let witness : ZMod ambient → ℝ :=
    shiftedCoprimeCorrelationWitness cutoff level termBound momentBound
  have hPatternLocal : ∀ pattern ∈ affineWrapPatternSupport 1 terms coefficientBound,
      majorantNormalizer (primorial cutoff) level ^ terms *
          (fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
            signedFixedPatternLocalTerm level (primorial cutoff) residue ambient
              (shiftedFamily shifts) pattern) ≤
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
                (shiftedFamily shifts) pattern ≤
            PairCorrelationSum witness translatedShifts := by
        rw [signedFixedPatternLocalTerm_eq_shiftedFamily,
          signedAssignmentLocalTerm_shiftedPatternFamily_eq_translatedShifts
            hAmbient (primorial cutoff) residue shifts pattern cellPoint hPatternPoint]
        exact hLocal terms hTerms translatedShifts hAmbient hLevel hResidue hIndependent
      have hPairSum : PairCorrelationSum witness translatedShifts =
          PairCorrelationSum witness shifts :=
        pairCorrelationSum_translatedShifts witness (cellPoint 0) shifts
      rw [hPairSum] at hTranslatedLocal
      rw [show majorantNormalizer (primorial cutoff) level ^ terms *
              (fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
                signedFixedPatternLocalTerm level (primorial cutoff) residue ambient
                  (shiftedFamily shifts) pattern) =
            fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
              (majorantNormalizer (primorial cutoff) level ^ terms *
                signedFixedPatternLocalTerm level (primorial cutoff) residue ambient
                  (shiftedFamily shifts) pattern) by ring]
      exact mul_le_mul_of_nonneg_left hTranslatedLocal
        (fixedPatternWeight_nonnegative hAmbient (shiftedFamily shifts) pattern)
    · have hCellEmpty : affineWrapCell hAmbient (shiftedFamily shifts) pattern = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hCell
      have hWeight : fixedPatternWeight hAmbient (shiftedFamily shifts) pattern = 0 := by
        unfold fixedPatternWeight
        rw [hCellEmpty]
        simp
      simp [hWeight]
  rw [signedFixedPatternMainTerm_eq_patternSum hAmbient (shiftedFamily shifts),
    Finset.mul_sum]
  calc
    ∑ pattern ∈ affineWrapPatternSupport 1 terms coefficientBound,
        majorantNormalizer (primorial cutoff) level ^ terms *
          (fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
            signedFixedPatternLocalTerm level (primorial cutoff) residue ambient
              (shiftedFamily shifts) pattern) ≤
      ∑ pattern ∈ affineWrapPatternSupport 1 terms coefficientBound,
        fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
          PairCorrelationSum witness shifts := by
        exact Finset.sum_le_sum fun pattern hPattern => hPatternLocal pattern hPattern
    _ = PairCorrelationSum witness shifts := by
      rw [← Finset.sum_mul,
        fixedPatternWeight_sum hAmbient (shiftedFamily shifts) hBounded, one_mul]

end Submission.SieveShiftedPatternCorrelation
