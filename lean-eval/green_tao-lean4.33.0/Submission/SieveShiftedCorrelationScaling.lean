import Submission.SieveShiftedCorrelationEnvelope

open scoped BigOperators Topology

namespace Submission.SieveShiftedCorrelationScaling

open Filter Finset
open Submission.FiniteAverage
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SieveShiftedCorrelationEnvelope

noncomputable def shiftedCorrelationEulerScale
    (termBound momentBound : ℕ) : ℝ :=
  (1 + ∑ moment ∈ Icc 1 momentBound,
    shiftedCorrelationEulerMomentBound termBound moment)⁻¹

lemma shiftedCorrelationEulerScale_pos
    (termBound momentBound : ℕ) :
    0 < shiftedCorrelationEulerScale termBound momentBound := by
  unfold shiftedCorrelationEulerScale
  apply inv_pos.mpr
  exact add_pos_of_pos_of_nonneg zero_lt_one <|
    Finset.sum_nonneg fun moment _ =>
      shiftedCorrelationEulerMomentBound_nonnegative termBound moment

lemma shiftedCorrelationEulerScale_le_one
    (termBound momentBound : ℕ) :
    shiftedCorrelationEulerScale termBound momentBound ≤ 1 := by
  unfold shiftedCorrelationEulerScale
  apply inv_le_one_of_one_le₀
  exact le_add_of_nonneg_right <|
    Finset.sum_nonneg fun moment _ =>
      shiftedCorrelationEulerMomentBound_nonnegative termBound moment

lemma shiftedCorrelationEulerScale_mul_momentBound_le_one
    (termBound momentBound : ℕ) {moment : ℕ}
    (hMomentPositive : 1 ≤ moment) (hMomentBound : moment ≤ momentBound) :
    shiftedCorrelationEulerScale termBound momentBound *
        shiftedCorrelationEulerMomentBound termBound moment ≤ 1 := by
  let total := ∑ exponent ∈ Icc 1 momentBound,
    shiftedCorrelationEulerMomentBound termBound exponent
  have hTerm : shiftedCorrelationEulerMomentBound termBound moment ≤ total := by
    exact Finset.single_le_sum
      (fun exponent hExponent =>
        shiftedCorrelationEulerMomentBound_nonnegative termBound exponent)
      (by simpa only [Finset.mem_Icc] using And.intro hMomentPositive hMomentBound)
  have hScaleNonnegative : 0 ≤ shiftedCorrelationEulerScale termBound momentBound :=
    (shiftedCorrelationEulerScale_pos termBound momentBound).le
  have hTotalNonnegative : 0 ≤ total := by
    exact Finset.sum_nonneg fun exponent _ =>
      shiftedCorrelationEulerMomentBound_nonnegative termBound exponent
  calc
    shiftedCorrelationEulerScale termBound momentBound *
        shiftedCorrelationEulerMomentBound termBound moment ≤
      shiftedCorrelationEulerScale termBound momentBound * total :=
        mul_le_mul_of_nonneg_left hTerm hScaleNonnegative
    _ ≤ 1 := by
      unfold shiftedCorrelationEulerScale
      change (1 + total)⁻¹ * total ≤ 1
      exact (inv_mul_le_one₀ (by linarith)).2 (by linarith)

noncomputable def shiftedCorrelationWitness
    (level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) : ℝ :=
  2 + shiftedCorrelationEulerScale termBound momentBound *
    shiftedCorrelationEulerEnvelope level termBound difference

lemma shiftedCorrelationWitness_nonnegative
    (level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    0 ≤ shiftedCorrelationWitness level termBound momentBound difference := by
  unfold shiftedCorrelationWitness
  exact add_nonneg (by norm_num) <| mul_nonneg
    (shiftedCorrelationEulerScale_pos termBound momentBound).le
    (shiftedCorrelationEulerEnvelope_nonnegative level termBound difference)

lemma shiftedCorrelationWitness_neg
    (level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    shiftedCorrelationWitness level termBound momentBound (-difference) =
      shiftedCorrelationWitness level termBound momentBound difference := by
  unfold shiftedCorrelationWitness
  rw [shiftedCorrelationEulerEnvelope_neg]

theorem zmodAverage_shiftedCorrelationWitness_pow_le
    {ambient level termBound momentBound moment : ℕ} (hAmbient : 0 < ambient)
    (hMomentPositive : 1 ≤ moment) (hMomentBound : moment ≤ momentBound)
    (hRawMoment : zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCorrelationEulerEnvelope level termBound difference ^ moment) ≤
      shiftedCorrelationEulerMomentBound termBound moment) :
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCorrelationWitness level termBound momentBound difference ^ moment) ≤
      (2 : ℝ) ^ (2 * moment) := by
  let scale := shiftedCorrelationEulerScale termBound momentBound
  let raw : ZMod ambient → ℝ := fun difference =>
    shiftedCorrelationEulerEnvelope level termBound difference
  have hScaleNonnegative : 0 ≤ scale := by
    exact (shiftedCorrelationEulerScale_pos termBound momentBound).le
  have hScaleOne : scale ≤ 1 :=
    shiftedCorrelationEulerScale_le_one termBound momentBound
  have hScalePower : scale ^ moment ≤ scale := by
    calc
      scale ^ moment = scale * scale ^ (moment - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hMomentPositive, pow_succ']
      _ ≤ scale * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ hScaleNonnegative hScaleOne) hScaleNonnegative
      _ = scale := mul_one scale
  have hScaledMoment : zmodAverage hAmbient (fun difference : ZMod ambient =>
      (scale * raw difference) ^ moment) ≤ 1 := by
    rw [show (fun difference : ZMod ambient => (scale * raw difference) ^ moment) =
        fun difference => scale ^ moment * raw difference ^ moment by
      funext difference
      rw [mul_pow], zmodAverage_smul]
    calc
      scale ^ moment * zmodAverage hAmbient (fun difference : ZMod ambient =>
          raw difference ^ moment) ≤
        scale ^ moment * shiftedCorrelationEulerMomentBound termBound moment :=
          mul_le_mul_of_nonneg_left hRawMoment (pow_nonneg hScaleNonnegative moment)
      _ ≤ scale * shiftedCorrelationEulerMomentBound termBound moment :=
        mul_le_mul_of_nonneg_right hScalePower
          (shiftedCorrelationEulerMomentBound_nonnegative termBound moment)
      _ ≤ 1 := shiftedCorrelationEulerScale_mul_momentBound_le_one
        termBound momentBound hMomentPositive hMomentBound
  have hPointwise : ∀ difference : ZMod ambient,
      shiftedCorrelationWitness level termBound momentBound difference ^ moment ≤
        (2 : ℝ) ^ (moment - 1) *
          ((2 : ℝ) ^ moment + (scale * raw difference) ^ moment) := by
    intro difference
    unfold shiftedCorrelationWitness
    exact add_pow_le (by norm_num)
      (mul_nonneg hScaleNonnegative
        (shiftedCorrelationEulerEnvelope_nonnegative level termBound difference)) moment
  calc
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCorrelationWitness level termBound momentBound difference ^ moment) ≤
      zmodAverage hAmbient (fun difference : ZMod ambient =>
        (2 : ℝ) ^ (moment - 1) *
          ((2 : ℝ) ^ moment + (scale * raw difference) ^ moment)) :=
        zmodAverage_mono hAmbient hPointwise
    _ = (2 : ℝ) ^ (moment - 1) *
        ((2 : ℝ) ^ moment +
          zmodAverage hAmbient (fun difference : ZMod ambient =>
            (scale * raw difference) ^ moment)) := by
      rw [zmodAverage_smul, zmodAverage_add, zmodAverage_const]
    _ ≤ (2 : ℝ) ^ (moment - 1) * ((2 : ℝ) ^ moment + 1) := by
      gcongr
    _ ≤ (2 : ℝ) ^ (moment - 1) * (2 : ℝ) ^ (moment + 1) := by
      gcongr
      have hOne : (1 : ℝ) ≤ (2 : ℝ) ^ moment := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      nlinarith
    _ = (2 : ℝ) ^ (2 * moment) := by
      rw [← pow_add]
      congr 1
      omega

theorem eventually_zmodAverage_shiftedCorrelationWitness_pow_le_budget
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {moment : ℕ} (hMomentPositive : 1 ≤ moment)
    (hMomentBudget : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder) :
    ∀ᶠ ambient : ℕ in atTop, ∀ hAmbient : 0 < ambient,
      zmodAverage hAmbient (fun difference : ZMod ambient =>
          shiftedCorrelationWitness
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient)
            (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
            (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
            difference ^ moment) ≤
        (relativeBudget length hLength density hDensity hDensityUpper).momentValueBound := by
  have hRaw := eventually_zmodAverage_shiftedCorrelationEulerEnvelope_pow_le
    length hLength density hDensity hDensityUpper hMomentPositive hMomentBudget
  filter_upwards [hRaw] with ambient hRaw
  intro hAmbient
  have hWitness := zmodAverage_shiftedCorrelationWitness_pow_le hAmbient
    hMomentPositive hMomentBudget (hRaw hAmbient)
  have hExponent : 2 * moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder *
        length + 2 := by
    nlinarith
  have hPower : (2 : ℕ) ^ (2 * moment) ≤
      2 ^ ((relativeBudget length hLength density hDensity hDensityUpper).momentOrder *
        length + 2) :=
    Nat.pow_le_pow_right (by omega) hExponent
  calc
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCorrelationWitness
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
          (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
          difference ^ moment) ≤
      (2 : ℝ) ^ (2 * moment) := hWitness
    _ ≤ (relativeBudget length hLength density hDensity hDensityUpper).momentValueBound := by
      rw [show (relativeBudget length hLength density hDensity hDensityUpper).momentValueBound =
        2 ^ ((relativeBudget length hLength density hDensity hDensityUpper).momentOrder *
          length + 2) by rfl]
      exact_mod_cast hPower

end Submission.SieveShiftedCorrelationScaling
