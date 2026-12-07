import Submission.SieveShiftedBinaryCorrelationSlack

open scoped BigOperators Topology

namespace Submission.SieveShiftedMajorantCorrelation

open Filter Finset
open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.RelativeSzemeredi
open Submission.SieveExpansion
open Submission.SieveMajorant
open Submission.SievePrimorialLatticeDiagonal
open Submission.SieveShiftedBinaryAssembly
open Submission.SieveShiftedBinaryCorrelationSlack
open Submission.SieveShiftedBinaryLatticeDecay
open Submission.SieveShiftedCoprimeCorrelationLocal
open Submission.SieveShiftedFamilyLocal

theorem eventually_all_shiftedNormalizedConfigurationLatticeErrorBound_le_half
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    (cutoff : ℕ) :
    ∀ᶠ ambient : ℕ in atTop,
      ∀ terms ∈ Icc 2
        (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount,
        shiftedNormalizedConfigurationLatticeErrorBound cutoff
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient)
            terms ambient ≤ (1 : ℝ) / 2 := by
  rw [Finset.eventually_all]
  intro terms hTerms
  have hTermsBound : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount :=
    (Finset.mem_Icc.mp hTerms).2
  have hLimit := tendsto_shiftedNormalizedConfigurationLatticeErrorBound_sieveLevel_zero
    cutoff terms
    (sieveExponent_pos length hLength density hDensity hDensityUpper)
    (sieveExponent_mul_six_correlationTerms_lt_one
      length hLength density hDensity hDensityUpper hTermsBound)
  exact ((tendsto_order.1 hLimit).2 (1 / 2) (by norm_num)).mono
    fun ambient hAmbient => hAmbient.le

theorem configurationAverage_shiftedFamily_eq_zmodAverage
    {ambient terms : ℕ} (hAmbient : 0 < ambient)
    (function : ZMod ambient → ℝ) (shifts : Fin terms → ZMod ambient) :
    configurationAverage hAmbient
        (fun point : Fin 1 → ZMod ambient =>
          ∏ index, function ((shiftedFamily shifts index).evalMod point)) =
      zmodAverage hAmbient
        (fun value => ∏ index, function (value + shifts index)) := by
  change configurationAverage (arity := 0 + 1) hAmbient
      (fun point => ∏ index, function ((shiftedFamily shifts index).evalMod point)) = _
  rw [configurationAverage_succ_fubini]
  apply congrArg (zmodAverage hAmbient)
  funext value
  have hConstant :
      (fun remaining : Fin 0 → ZMod ambient =>
        ∏ index, function
          ((shiftedFamily shifts index).evalMod (Fin.cons value remaining))) =
        fun _ => ∏ index, function (value + shifts index) := by
    funext remaining
    apply Finset.prod_congr rfl
    intro index hIndex
    change function ((shiftedForm (shifts index)).evalMod
      (Fin.cons value remaining)) = _
    rw [shiftedForm_evalMod_ambient hAmbient]
    rfl
  rw [hConstant, configurationAverage_const]

theorem eventually_shiftedEnvelopingMajorant_correlation_le
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ ambient : ℕ in atTop,
        ∀ terms ∈ Icc 2
          (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount,
          ∀ {residue : ℕ} (shifts : Fin terms → ZMod ambient)
            (hAmbient : 0 < ambient),
            0 < residue →
            residue.Coprime (primorial cutoff) →
            zmodAverage hAmbient (fun value =>
                ∏ index, envelopingMajorant (primorial cutoff) residue
                  (sieveLevel
                    (sieveExponent length hLength density hDensity hDensityUpper)
                    ambient) (value + shifts index)) ≤
              PairCorrelationSum
                (shiftedCoprimeCorrelationWitness cutoff
                  (sieveLevel
                    (sieveExponent length hLength density hDensity hDensityUpper)
                    ambient)
                  (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
                  (relativeBudget length hLength density hDensity hDensityUpper).momentOrder)
                shifts := by
  let termBound :=
    (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
  let momentBound :=
    (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
  have hMainCutoff :=
    eventually_normalized_shiftedBinaryMainTerm_add_half_le_correlationSum
      termBound momentBound
  filter_upwards [hMainCutoff] with cutoff hMain
  have hIndependent :=
    eventually_sieveLevel_primorialIndependentMainTerm_le_three_halves
      length hLength density hDensity hDensityUpper cutoff
  have hLattice :=
    eventually_all_shiftedNormalizedConfigurationLatticeErrorBound_le_half
      length hLength density hDensity hDensityUpper cutoff
  have hLevel : ∀ᶠ ambient : ℕ in atTop,
      3 ≤ sieveLevel
        (sieveExponent length hLength density hDensity hDensityUpper) ambient :=
    (tendsto_sieveLevel_atTop
      (sieveExponent_pos length hLength density hDensity hDensityUpper)).eventually_ge_atTop 3
  filter_upwards [hIndependent, hLattice, hLevel] with ambient hIndependent hLattice hLevel
  intro terms hTerms residue shifts hAmbient hResiduePositive hResidueCoprime
  let level := sieveLevel
    (sieveExponent length hLength density hDensity hDensityUpper) ambient
  let mainTerm := majorantNormalizer (primorial cutoff) level ^ terms *
    shiftedSignedFixedPatternMainTerm level ambient (primorial cutoff) residue
      hAmbient shifts
  let average := configurationAverage hAmbient
    (fun point : Fin 1 → ZMod ambient =>
      ∏ index, envelopingMajorant (primorial cutoff) residue level
        ((shiftedFamily shifts index).evalMod point))
  have hMainBound : mainTerm + (1 : ℝ) / 2 ≤
      PairCorrelationSum
        (shiftedCoprimeCorrelationWitness cutoff level termBound momentBound) shifts := by
    dsimp only [mainTerm]
    exact hMain terms (by simpa only [termBound] using hTerms) shifts hAmbient
      (by simpa only [level] using hLevel) hResidueCoprime
      (by simpa only [level, termBound] using hIndependent terms hTerms)
  have hApproximation : |average - mainTerm| ≤
      shiftedNormalizedConfigurationLatticeErrorBound cutoff level terms ambient := by
    dsimp only [average, mainTerm]
    exact normalized_shiftedEnvelopingMajorant_configurationAverage_sub_main_le
      (by simpa only [level] using hLevel) hAmbient hResiduePositive shifts
  have hError : shiftedNormalizedConfigurationLatticeErrorBound
      cutoff level terms ambient ≤ (1 : ℝ) / 2 := by
    simpa only [level] using hLattice terms hTerms
  have hAverage : average ≤ mainTerm + (1 : ℝ) / 2 := by
    have hDifference := (abs_sub_le_iff.mp hApproximation).1
    linarith
  rw [← configurationAverage_shiftedFamily_eq_zmodAverage hAmbient
    (envelopingMajorant (primorial cutoff) residue level) shifts]
  change average ≤ _
  exact hAverage.trans hMainBound

end Submission.SieveShiftedMajorantCorrelation
