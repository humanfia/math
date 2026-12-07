import Submission.SieveSelbergEulerHarmonic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open scoped BigOperators Topology

namespace Submission.SieveSelbergEulerAsymptotic

open Filter Finset Metric
open Submission.SieveMoebiusFloorScale

lemma tendsto_harmonic_natDiv_div_log
    {divisor : ℕ} (hDivisor : 0 < divisor) :
    Tendsto
      (fun level : ℕ =>
        (harmonic (level / divisor) : ℝ) / Real.log level)
      atTop (𝓝 1) := by
  have hFloorAtTop : Tendsto (fun level : ℕ => level / divisor) atTop atTop :=
    Nat.tendsto_div_const_atTop hDivisor.ne'
  have hFloorCastAtTop :
      Tendsto (fun level : ℕ => ((level / divisor : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hFloorAtTop
  have hLogLevelAtTop :
      Tendsto (fun level : ℕ => Real.log (level : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hHarmonicDifference :
      Tendsto
        (fun level : ℕ =>
          (harmonic (level / divisor) : ℝ) -
            Real.log (level / divisor : ℕ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp hFloorAtTop
  have hDifferenceRatio :
      Tendsto
        (fun level : ℕ =>
          ((harmonic (level / divisor) : ℝ) -
            Real.log (level / divisor : ℕ)) / Real.log level)
        atTop (𝓝 0) :=
    hHarmonicDifference.div_atTop hLogLevelAtTop
  have hFloorRatioLog :
      Tendsto
        (fun level : ℕ =>
          Real.log
            (((level : ℝ) / divisor) / (level / divisor : ℕ)))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero'
    · exact Eventually.of_forall fun _ => abs_nonneg _
    · filter_upwards [hFloorAtTop.eventually (eventually_ge_atTop 1)] with level hFloor
      exact abs_log_real_div_floor_ratio_le hDivisor hFloor
    · exact tendsto_inv_atTop_zero.comp hFloorCastAtTop
  have hLogRatio :
      Tendsto
        (fun level : ℕ =>
          Real.log (level / divisor : ℕ) / Real.log level)
        atTop (𝓝 1) := by
    have hSmall :
        Tendsto
          (fun level : ℕ =>
            (Real.log divisor +
                Real.log
                  (((level : ℝ) / divisor) /
                    (level / divisor : ℕ))) /
              Real.log level)
          atTop (𝓝 0) :=
      (tendsto_const_nhds.add hFloorRatioLog).div_atTop hLogLevelAtTop
    have hOneSub :
        Tendsto
          (fun level : ℕ =>
            (1 : ℝ) -
              (Real.log divisor +
                  Real.log
                    (((level : ℝ) / divisor) /
                      (level / divisor : ℕ))) /
                Real.log level)
          atTop (𝓝 1) := by
      simpa using
        (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from
          tendsto_const_nhds).sub hSmall
    apply hOneSub.congr'
    filter_upwards
        [hFloorAtTop.eventually (eventually_ge_atTop 1),
          eventually_ge_atTop 3] with level hFloor hLevel
    have hLevelPositive : 0 < level := by omega
    have hLogLevel : Real.log (level : ℝ) ≠ 0 := by
      exact ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < level by omega)))
    have hLevelReal : (level : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hLevelPositive.ne'
    have hDivisorReal : (divisor : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hDivisor.ne'
    have hFloorReal : ((level / divisor : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hFloor)
    rw [Real.log_div (div_ne_zero hLevelReal hDivisorReal) hFloorReal,
      Real.log_div hLevelReal hDivisorReal]
    field_simp
    ring
  have hCombined :
      Tendsto
        (fun level : ℕ =>
          ((harmonic (level / divisor) : ℝ) -
              Real.log (level / divisor : ℕ)) / Real.log level +
            Real.log (level / divisor : ℕ) / Real.log level)
        atTop (𝓝 1) := by
    simpa using hDifferenceRatio.add hLogRatio
  apply hCombined.congr'
  filter_upwards [eventually_ge_atTop 3] with level hLevel
  have hLogLevel : Real.log (level : ℝ) ≠ 0 := by
    exact ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < level by omega)))
  field_simp
  ring


end Submission.SieveSelbergEulerAsymptotic

namespace Submission.SieveSelbergEulerAsymptotic

open Filter Finset Metric
open Submission.SieveSelbergEulerConvolution
open Submission.SieveSelbergEulerMass
open Submission.SieveSelbergEulerHarmonic
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergEulerSummable

noncomputable def normalizedCorrectionHarmonicTerm
    (level wModulus divisor : ℕ) : ℝ :=
  if divisor ∈ Icc 1 level then
    reciprocalEulerCorrection wModulus divisor *
      (harmonic (level / divisor) : ℝ) / Real.log level
  else 0

lemma abs_normalizedHarmonicKernel_le_two
    {level divisor : ℕ} (hLevel : 3 ≤ level)
    (hDivisor : divisor ∈ Icc 1 level) :
    |(harmonic (level / divisor) : ℝ) / Real.log level| ≤ 2 := by
  have hDivisorData := mem_Icc.mp hDivisor
  have hFloor : 0 < level / divisor :=
    Nat.div_pos hDivisorData.2 hDivisorData.1
  have hHarmonicPositive : 0 < (harmonic (level / divisor) : ℝ) := by
    exact_mod_cast harmonic_pos hFloor.ne'
  have hLevelPositive : 0 < (level : ℝ) := by positivity
  have hOneLog : (1 : ℝ) ≤ Real.log level := by
    rw [Real.le_log_iff_exp_le hLevelPositive]
    exact (Real.exp_one_lt_three.le).trans (by exact_mod_cast hLevel)
  have hLogPositive : 0 < Real.log level := zero_lt_one.trans_le hOneLog
  have hFloorLe : level / divisor ≤ level := Nat.div_le_self _ _
  have hLogFloorLe : Real.log (level / divisor : ℕ) ≤ Real.log level := by
    exact Real.strictMonoOn_log.monotoneOn
      (by
        show (0 : ℝ) < (level / divisor : ℕ)
        exact_mod_cast hFloor) hLevelPositive (by exact_mod_cast hFloorLe)
  rw [abs_of_pos (div_pos hHarmonicPositive hLogPositive)]
  calc
    (harmonic (level / divisor) : ℝ) / Real.log level ≤
        (1 + Real.log (level / divisor : ℕ)) / Real.log level :=
      div_le_div_of_nonneg_right (by exact_mod_cast harmonic_le_one_add_log (level / divisor))
        hLogPositive.le
    _ ≤ (1 + Real.log level) / Real.log level :=
      div_le_div_of_nonneg_right (by simpa [add_comm] using add_le_add_left hLogFloorLe 1)
        hLogPositive.le
    _ ≤ 2 := by
      rw [div_le_iff₀ hLogPositive]
      linarith

lemma summable_normalizedCorrectionBound
    {wModulus : ℕ} (hW : 0 < wModulus) :
    Summable fun divisor : ℕ =>
      2 * |reciprocalEulerCorrection wModulus divisor| :=
  (summable_abs_reciprocalEulerCorrection hW).mul_left 2

lemma tendsto_normalizedCorrectionHarmonicTerm
    (wModulus divisor : ℕ) :
    Tendsto
      (fun level : ℕ =>
        normalizedCorrectionHarmonicTerm level wModulus divisor)
      atTop (𝓝 (reciprocalEulerCorrection wModulus divisor)) := by
  by_cases hDivisor : divisor = 0
  · subst divisor
    simp [normalizedCorrectionHarmonicTerm]
  have hDivisorPositive : 0 < divisor := Nat.pos_of_ne_zero hDivisor
  have hKernel := tendsto_harmonic_natDiv_div_log hDivisorPositive
  have hProduct :
      Tendsto
        (fun level : ℕ =>
          reciprocalEulerCorrection wModulus divisor *
            ((harmonic (level / divisor) : ℝ) / Real.log level))
        atTop (𝓝 (reciprocalEulerCorrection wModulus divisor)) := by
    simpa using (tendsto_const_nhds.mul hKernel)
  apply hProduct.congr'
  filter_upwards [eventually_ge_atTop divisor] with level hLevel
  rw [normalizedCorrectionHarmonicTerm,
    if_pos (mem_Icc.mpr ⟨hDivisorPositive, hLevel⟩)]
  ring

lemma eventually_normalizedCorrectionHarmonicTerm_le
    (wModulus : ℕ) :
    ∀ᶠ level : ℕ in atTop, ∀ divisor : ℕ,
      ‖normalizedCorrectionHarmonicTerm level wModulus divisor‖ ≤
        2 * |reciprocalEulerCorrection wModulus divisor| := by
  filter_upwards [eventually_ge_atTop 3] with level hLevel
  intro divisor
  by_cases hDivisor : divisor ∈ Icc 1 level
  · rw [normalizedCorrectionHarmonicTerm, if_pos hDivisor, Real.norm_eq_abs,
      abs_div, abs_mul]
    calc
      |reciprocalEulerCorrection wModulus divisor| *
          |(harmonic (level / divisor) : ℝ)| / |Real.log level| =
        |reciprocalEulerCorrection wModulus divisor| *
          |(harmonic (level / divisor) : ℝ) / Real.log level| := by
            rw [abs_div, mul_div_assoc]
      _ ≤ |reciprocalEulerCorrection wModulus divisor| * 2 :=
        mul_le_mul_of_nonneg_left
          (abs_normalizedHarmonicKernel_le_two hLevel hDivisor)
          (abs_nonneg _)
      _ = 2 * |reciprocalEulerCorrection wModulus divisor| := by ring
  · simp [normalizedCorrectionHarmonicTerm, hDivisor]

lemma tsum_normalizedCorrectionHarmonicTerm
    (level wModulus : ℕ) :
    (∑' divisor : ℕ,
        normalizedCorrectionHarmonicTerm level wModulus divisor) =
      reciprocalEulerCorrectionHarmonicSum level wModulus /
        Real.log level := by
  rw [tsum_eq_sum (s := Icc 1 level)]
  · rw [reciprocalEulerCorrectionHarmonicSum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro divisor hDivisor
    simp [normalizedCorrectionHarmonicTerm, hDivisor, mul_div_assoc]
  · intro divisor hDivisor
    simp [normalizedCorrectionHarmonicTerm, hDivisor]

theorem tendsto_reciprocalEulerCorrectionHarmonicSum_div_log
    {wModulus : ℕ} (hW : 0 < wModulus) :
    Tendsto
      (fun level : ℕ =>
        reciprocalEulerCorrectionHarmonicSum level wModulus /
          Real.log level)
      atTop (𝓝 ((Nat.totient wModulus : ℝ) / wModulus)) := by
  have hTannery := tendsto_tsum_of_dominated_convergence
    (summable_normalizedCorrectionBound hW)
    (tendsto_normalizedCorrectionHarmonicTerm wModulus)
    (eventually_normalizedCorrectionHarmonicTerm_le wModulus)
  rw [tsum_reciprocalEulerCorrection_eq_totientRatio hW] at hTannery
  apply hTannery.congr'
  exact Eventually.of_forall fun level =>
    tsum_normalizedCorrectionHarmonicTerm level wModulus

theorem tendsto_coprimeSquarefreeTotientReciprocalSum_div_log
    {wModulus : ℕ} (hW : 0 < wModulus) :
    Tendsto
      (fun level : ℕ =>
        coprimeSquarefreeTotientReciprocalSum level wModulus /
          Real.log level)
      atTop (𝓝 ((Nat.totient wModulus : ℝ) / wModulus)) := by
  apply (tendsto_reciprocalEulerCorrectionHarmonicSum_div_log hW).congr'
  exact Eventually.of_forall fun level => by
    change reciprocalEulerCorrectionHarmonicSum level wModulus /
      Real.log level =
        coprimeSquarefreeTotientReciprocalSum level wModulus / Real.log level
    rw [coprimeSquarefreeTotientReciprocalSum_eq_harmonicSum]

theorem tendsto_majorantNormalizer_mul_oneFormSelbergEulerModel
    {wModulus : ℕ} (hW : 0 < wModulus) :
    Tendsto
      (fun level : ℕ =>
        Submission.SieveExpansion.majorantNormalizer wModulus level *
          oneFormSelbergEulerModel level wModulus)
      atTop (𝓝 1) := by
  have hScaled :=
    (tendsto_coprimeSquarefreeTotientReciprocalSum_div_log hW).const_mul
      ((wModulus : ℝ) / Nat.totient wModulus)
  have hTotientPositive : 0 < Nat.totient wModulus :=
    Nat.totient_pos.mpr hW
  have hLimit :
      ((wModulus : ℝ) / Nat.totient wModulus) *
          ((Nat.totient wModulus : ℝ) / wModulus) = 1 := by
    field_simp
  rw [hLimit] at hScaled
  apply hScaled.congr'
  exact Eventually.of_forall fun level => by
    simpa using (majorantNormalizer_mul_eulerModel
      (level := level) hW).symm

end Submission.SieveSelbergEulerAsymptotic
