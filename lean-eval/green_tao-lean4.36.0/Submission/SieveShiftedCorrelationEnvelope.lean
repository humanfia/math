import Submission.SieveShiftedEulerPoweredMoment

open scoped BigOperators Topology

namespace Submission.SieveShiftedCorrelationEnvelope

open Filter Finset
open Submission.FiniteAverage
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedEulerPoweredMoment

noncomputable def shiftedCorrelationEulerEnvelope
    (level termBound : ℕ) {ambient : ℕ} (difference : ZMod ambient) : ℝ :=
  ∑ terms ∈ Icc 2 termBound,
    shiftedPairPoweredEulerEnvelope level terms difference

lemma shiftedCorrelationEulerEnvelope_nonnegative
    (level termBound : ℕ) {ambient : ℕ} (difference : ZMod ambient) :
    0 ≤ shiftedCorrelationEulerEnvelope level termBound difference := by
  unfold shiftedCorrelationEulerEnvelope
  exact Finset.sum_nonneg fun terms _ =>
    shiftedPairPoweredEulerEnvelope_nonnegative level terms difference

lemma shiftedCorrelationEulerEnvelope_neg
    (level termBound : ℕ) {ambient : ℕ} (difference : ZMod ambient) :
    shiftedCorrelationEulerEnvelope level termBound (-difference) =
      shiftedCorrelationEulerEnvelope level termBound difference := by
  unfold shiftedCorrelationEulerEnvelope
  apply Finset.sum_congr rfl
  intro terms hTerms
  rw [shiftedPairPoweredEulerEnvelope_neg]

noncomputable def shiftedCorrelationEulerMomentBound
    (termBound moment : ℕ) : ℝ :=
  ((Icc 2 termBound).card : ℝ) ^ (moment - 1) *
    ∑ terms ∈ Icc 2 termBound,
      shiftedPairPoweredEulerMomentBound terms moment

lemma shiftedCorrelationEulerMomentBound_nonnegative
    (termBound moment : ℕ) :
    0 ≤ shiftedCorrelationEulerMomentBound termBound moment := by
  unfold shiftedCorrelationEulerMomentBound
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun terms _ =>
    (shiftedPairPoweredEulerMomentBound_pos terms moment).le

lemma zmodAverage_finset_sum
    {ambient : ℕ} (hAmbient : 0 < ambient) {ι : Type*}
    (support : Finset ι) (function : ι → ZMod ambient → ℝ) :
    zmodAverage hAmbient (fun value => ∑ index ∈ support, function index value) =
      ∑ index ∈ support, zmodAverage hAmbient (function index) := by
  classical
  induction support using Finset.induction_on with
  | empty => simp
  | @insert index support hIndex induction =>
      simp only [sum_insert hIndex]
      rw [zmodAverage_add, induction]

theorem zmodAverage_shiftedCorrelationEulerEnvelope_pow_le
    {ambient level termBound moment : ℕ} (hAmbient : 0 < ambient)
    (hMoment : 1 ≤ moment)
    (hEach : ∀ terms ∈ Icc 2 termBound,
      zmodAverage hAmbient (fun difference : ZMod ambient =>
          shiftedPairPoweredEulerEnvelope level terms difference ^ moment) ≤
        shiftedPairPoweredEulerMomentBound terms moment) :
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCorrelationEulerEnvelope level termBound difference ^ moment) ≤
      shiftedCorrelationEulerMomentBound termBound moment := by
  let support := Icc 2 termBound
  have hPointwise : ∀ difference : ZMod ambient,
      shiftedCorrelationEulerEnvelope level termBound difference ^ moment ≤
        (support.card : ℝ) ^ (moment - 1) *
          ∑ terms ∈ support,
            shiftedPairPoweredEulerEnvelope level terms difference ^ moment := by
    intro difference
    have hPower := pow_sum_le_card_mul_sum_pow
      (s := support)
      (f := fun terms => shiftedPairPoweredEulerEnvelope level terms difference)
      (fun terms hTerms =>
        shiftedPairPoweredEulerEnvelope_nonnegative level terms difference)
      (moment - 1)
    rw [Nat.sub_add_cancel hMoment] at hPower
    simpa only [shiftedCorrelationEulerEnvelope, support] using hPower
  calc
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCorrelationEulerEnvelope level termBound difference ^ moment) ≤
      zmodAverage hAmbient (fun difference : ZMod ambient =>
        (support.card : ℝ) ^ (moment - 1) *
          ∑ terms ∈ support,
            shiftedPairPoweredEulerEnvelope level terms difference ^ moment) :=
      zmodAverage_mono hAmbient hPointwise
    _ = (support.card : ℝ) ^ (moment - 1) *
        ∑ terms ∈ support,
          zmodAverage hAmbient (fun difference : ZMod ambient =>
            shiftedPairPoweredEulerEnvelope level terms difference ^ moment) := by
      rw [zmodAverage_smul, zmodAverage_finset_sum]
    _ ≤ (support.card : ℝ) ^ (moment - 1) *
        ∑ terms ∈ support,
          shiftedPairPoweredEulerMomentBound terms moment := by
      gcongr with terms hTerms
      exact hEach terms (by simpa only [support] using hTerms)
    _ = shiftedCorrelationEulerMomentBound termBound moment := by
      rfl

theorem eventually_zmodAverage_shiftedCorrelationEulerEnvelope_pow_le
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {moment : ℕ} (hMomentPositive : 1 ≤ moment)
    (hMomentBudget : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder) :
    ∀ᶠ ambient : ℕ in atTop, ∀ hAmbient : 0 < ambient,
      zmodAverage hAmbient (fun difference : ZMod ambient =>
          shiftedCorrelationEulerEnvelope
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient)
            (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
            difference ^ moment) ≤
        shiftedCorrelationEulerMomentBound
          (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
          moment := by
  let termBound :=
    (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
  let support := Icc 2 termBound
  have hEach : ∀ᶠ ambient : ℕ in atTop,
      ∀ terms ∈ support, ∀ hAmbient : 0 < ambient,
        zmodAverage hAmbient (fun difference : ZMod ambient =>
            shiftedPairPoweredEulerEnvelope
              (sieveLevel
                (sieveExponent length hLength density hDensity hDensityUpper) ambient)
              terms difference ^ moment) ≤
          shiftedPairPoweredEulerMomentBound terms moment := by
    rw [Finset.eventually_all]
    intro terms hTerms
    have hTermsBounds : 2 ≤ terms ∧ terms ≤ termBound := by
      simpa only [support, Finset.mem_Icc] using hTerms
    exact eventually_zmodAverage_shiftedPairPoweredEulerEnvelope_pow_le
      length hLength density hDensity hDensityUpper hTermsBounds.1
      (by simpa only [termBound] using hTermsBounds.2)
      hMomentPositive hMomentBudget
  filter_upwards [hEach] with ambient hEach
  intro hAmbient
  exact zmodAverage_shiftedCorrelationEulerEnvelope_pow_le hAmbient
    hMomentPositive fun terms hTerms => by
      apply hEach terms
      simpa only [support, termBound] using hTerms

end Submission.SieveShiftedCorrelationEnvelope
