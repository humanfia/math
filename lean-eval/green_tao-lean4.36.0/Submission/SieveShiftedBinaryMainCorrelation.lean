import Submission.SieveShiftedBinaryLatticeDecay

open scoped BigOperators Topology

namespace Submission.SieveShiftedBinaryMainCorrelation

open Filter Finset
open Submission.Pseudorandom
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveFixedPatternLocal
open Submission.SieveIndependentMain
open Submission.SieveMajorant
open Submission.SieveShiftedBinaryAssembly
open Submission.SieveShiftedBinaryMixture
open Submission.SieveShiftedBinaryPatterns
open Submission.SieveShiftedCoprimeCorrelationLocal
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPatternCorrelation
open Submission.SieveShiftedPatternTranslation
open Submission.SieveSignedPattern
open Submission.SieveWrapCells
open Submission.SieveWrapDecomposition

theorem shiftedSignedFixedPatternMainTerm_eq_patternSum
    {terms level ambient wModulus residue : ℕ} (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) :
    shiftedSignedFixedPatternMainTerm level ambient wModulus residue hAmbient shifts =
      ∑ pattern ∈ shiftedWrapPatternSupport terms,
        fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
          signedFixedPatternLocalTerm level wModulus residue ambient
            (shiftedFamily shifts) pattern := by
  unfold shiftedSignedFixedPatternMainTerm signedFixedPatternLocalTerm
  calc
    (∑ assignment ∈ squarefreeDivisorAssignments level terms,
        assignmentCoefficient level assignment *
          shiftedFixedPatternMixtureDensity level ambient wModulus residue
            hAmbient shifts assignment) =
      ∑ assignment ∈ squarefreeDivisorAssignments level terms,
        ∑ pattern ∈ shiftedWrapPatternSupport terms,
          assignmentCoefficient level assignment *
            (fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
              totalFixedPatternLocalDensity level wModulus residue ambient
                (shiftedFamily shifts) pattern assignment) := by
      apply Finset.sum_congr rfl
      intro assignment hAssignment
      have hDivisorAssignment :=
        (mem_squarefreeDivisorAssignments.mp hAssignment).1
      rw [shiftedFixedPatternMixtureDensity_eq hAmbient shifts assignment
        hDivisorAssignment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro pattern hPattern
      rw [totalFixedPatternLocalDensity_eq (shiftedFamily shifts) pattern assignment
        hDivisorAssignment]
      unfold fixedPatternWeight
      simp only [pow_one]
    _ = ∑ pattern ∈ shiftedWrapPatternSupport terms,
        ∑ assignment ∈ squarefreeDivisorAssignments level terms,
          assignmentCoefficient level assignment *
            (fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
              totalFixedPatternLocalDensity level wModulus residue ambient
                (shiftedFamily shifts) pattern assignment) := by
      rw [Finset.sum_comm]
    _ = ∑ pattern ∈ shiftedWrapPatternSupport terms,
        fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
          ∑ assignment ∈ squarefreeDivisorAssignments level terms,
            assignmentCoefficient level assignment *
              totalFixedPatternLocalDensity level wModulus residue ambient
                (shiftedFamily shifts) pattern assignment := by
      apply Finset.sum_congr rfl
      intro pattern hPattern
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro assignment hAssignment
      ring

theorem shiftedFixedPatternWeight_sum
    {terms ambient : ℕ} (hAmbient : 0 < ambient)
    (shifts : Fin terms → ZMod ambient) :
    ∑ pattern ∈ shiftedWrapPatternSupport terms,
      fixedPatternWeight hAmbient (shiftedFamily shifts) pattern = 1 := by
  have hPartition := sum_eq_sum_shiftedWrapCells hAmbient shifts (fun _ => (1 : ℝ))
  have hCardSum :
      ∑ pattern ∈ shiftedWrapPatternSupport terms,
          (affineWrapCell hAmbient (shiftedFamily shifts) pattern).card = ambient := by
    norm_num [ambientConfigurations] at hPartition
    exact_mod_cast hPartition.symm
  unfold fixedPatternWeight
  rw [← Finset.sum_div]
  rw [show (∑ pattern ∈ shiftedWrapPatternSupport terms,
      ((affineWrapCell hAmbient (shiftedFamily shifts) pattern).card : ℝ)) = ambient by
        exact_mod_cast hCardSum]
  simpa only [pow_one] using div_self (show (ambient : ℝ) ≠ 0 by positivity)

theorem eventually_normalized_shiftedBinaryMainTerm_le_correlationSum
    (termBound momentBound : ℕ) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ terms ∈ Icc 2 termBound,
        ∀ {ambient level residue : ℕ} (shifts : Fin terms → ZMod ambient)
          (hAmbient : 0 < ambient),
          3 ≤ level →
          residue.Coprime (primorial cutoff) →
          majorantNormalizer (primorial cutoff) level ^ terms *
              independentSignedMainTerm level terms (primorial cutoff) ≤ 2 →
          majorantNormalizer (primorial cutoff) level ^ terms *
              shiftedSignedFixedPatternMainTerm level ambient (primorial cutoff)
                residue hAmbient shifts ≤
            PairCorrelationSum
              (shiftedCoprimeCorrelationWitness
                cutoff level termBound momentBound) shifts := by
  filter_upwards
      [eventually_normalized_shiftedAssignmentLocalTerm_le_coprimePairCorrelationSum
        termBound momentBound] with cutoff hLocal
  intro terms hTerms ambient level residue shifts hAmbient hLevel hResidue hIndependent
  let witness : ZMod ambient → ℝ :=
    shiftedCoprimeCorrelationWitness cutoff level termBound momentBound
  have hPatternLocal : ∀ pattern ∈ shiftedWrapPatternSupport terms,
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
      rw [pairCorrelationSum_translatedShifts witness (cellPoint 0) shifts]
        at hTranslatedLocal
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
  rw [shiftedSignedFixedPatternMainTerm_eq_patternSum hAmbient shifts,
    Finset.mul_sum]
  calc
    ∑ pattern ∈ shiftedWrapPatternSupport terms,
        majorantNormalizer (primorial cutoff) level ^ terms *
          (fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
            signedFixedPatternLocalTerm level (primorial cutoff) residue ambient
              (shiftedFamily shifts) pattern) ≤
      ∑ pattern ∈ shiftedWrapPatternSupport terms,
        fixedPatternWeight hAmbient (shiftedFamily shifts) pattern *
          PairCorrelationSum witness shifts := by
        exact Finset.sum_le_sum fun pattern hPattern => hPatternLocal pattern hPattern
    _ = PairCorrelationSum witness shifts := by
      rw [← Finset.sum_mul, shiftedFixedPatternWeight_sum hAmbient shifts, one_mul]

end Submission.SieveShiftedBinaryMainCorrelation
