import Submission.SieveShiftedCoprimeCenteredWitnessMoment
import Submission.SieveShiftedCorrelationEnvelope

open scoped BigOperators Topology

namespace Submission.SieveShiftedCoprimeCenteredAggregate

open Filter Finset
open Submission.FiniteAverage
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SieveShiftedCoprimeCenteredEnvelope
open Submission.SieveShiftedCoprimeCenteredProduct
open Submission.SieveShiftedCoprimeCenteredWitnessMoment
open Submission.SieveShiftedCorrelationEnvelope
open Submission.SieveSignedPrimeOuter

noncomputable def normalizedCoprimeShiftedCollisionEnvelope
    (cutoff level termBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) : ℝ :=
  ∑ terms ∈ Icc 2 termBound,
    normalizedCoprimeShiftedCollisionWitness cutoff level terms difference

lemma normalizedCoprimeShiftedCollisionWitness_neg
    (cutoff level terms : ℕ) {ambient : ℕ} (difference : ZMod ambient) :
    normalizedCoprimeShiftedCollisionWitness cutoff level terms (-difference) =
      normalizedCoprimeShiftedCollisionWitness cutoff level terms difference := by
  unfold normalizedCoprimeShiftedCollisionWitness
  rw [coprimeShiftedPairCenteredPoweredEnvelope_neg]

lemma normalizedCoprimeShiftedCollisionEnvelope_nonnegative
    (cutoff level termBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    0 ≤ normalizedCoprimeShiftedCollisionEnvelope
      cutoff level termBound difference := by
  unfold normalizedCoprimeShiftedCollisionEnvelope
  exact Finset.sum_nonneg fun terms _ =>
    normalizedCoprimeShiftedCollisionWitness_nonnegative
      cutoff level terms difference

lemma normalizedCoprimeShiftedCollisionEnvelope_neg
    (cutoff level termBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    normalizedCoprimeShiftedCollisionEnvelope
        cutoff level termBound (-difference) =
      normalizedCoprimeShiftedCollisionEnvelope
        cutoff level termBound difference := by
  unfold normalizedCoprimeShiftedCollisionEnvelope
  apply Finset.sum_congr rfl
  intro terms hTerms
  rw [normalizedCoprimeShiftedCollisionWitness_neg]

theorem zmodAverage_normalizedCoprimeShiftedCollisionEnvelope_pow_le
    {ambient cutoff level termBound moment : ℕ} (hAmbient : 0 < ambient)
    (hMoment : 1 ≤ moment) :
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        normalizedCoprimeShiftedCollisionEnvelope
          cutoff level termBound difference ^ moment) ≤
      ((Icc 2 termBound).card : ℝ) ^ (moment - 1) *
        ∑ terms ∈ Icc 2 termBound,
          zmodAverage hAmbient (fun difference : ZMod ambient =>
            normalizedCoprimeShiftedCollisionWitness
              cutoff level terms difference ^ moment) := by
  let support := Icc 2 termBound
  have hPointwise : ∀ difference : ZMod ambient,
      normalizedCoprimeShiftedCollisionEnvelope
          cutoff level termBound difference ^ moment ≤
        (support.card : ℝ) ^ (moment - 1) *
          ∑ terms ∈ support,
            normalizedCoprimeShiftedCollisionWitness
              cutoff level terms difference ^ moment := by
    intro difference
    have hPower := pow_sum_le_card_mul_sum_pow
      (s := support)
      (f := fun terms =>
        normalizedCoprimeShiftedCollisionWitness cutoff level terms difference)
      (fun terms hTerms =>
        normalizedCoprimeShiftedCollisionWitness_nonnegative
          cutoff level terms difference)
      (moment - 1)
    rw [Nat.sub_add_cancel hMoment] at hPower
    simpa only [normalizedCoprimeShiftedCollisionEnvelope, support] using hPower
  calc
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        normalizedCoprimeShiftedCollisionEnvelope
          cutoff level termBound difference ^ moment) ≤
      zmodAverage hAmbient (fun difference : ZMod ambient =>
        (support.card : ℝ) ^ (moment - 1) *
          ∑ terms ∈ support,
            normalizedCoprimeShiftedCollisionWitness
              cutoff level terms difference ^ moment) :=
      zmodAverage_mono hAmbient hPointwise
    _ = (support.card : ℝ) ^ (moment - 1) *
        ∑ terms ∈ support,
          zmodAverage hAmbient (fun difference : ZMod ambient =>
            normalizedCoprimeShiftedCollisionWitness
              cutoff level terms difference ^ moment) := by
      rw [zmodAverage_smul, zmodAverage_finset_sum]
    _ = _ := by rfl

theorem eventually_eventually_zmodAverage_normalizedCoprimeShiftedCollisionEnvelope_pow_lt
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {moment : ℕ} (hMomentPositive : 1 ≤ moment)
    (hMomentBudget : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder)
    {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop, ∀ᶠ ambient : ℕ in atTop,
      ∀ hAmbient : 0 < ambient,
        zmodAverage hAmbient (fun difference : ZMod ambient =>
          normalizedCoprimeShiftedCollisionEnvelope cutoff
              (sieveLevel
                (sieveExponent length hLength density hDensity hDensityUpper) ambient)
              (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
              difference ^ moment) < tolerance := by
  let termBound :=
    (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
  let support := Icc 2 termBound
  let cardinalMoment := (support.card : ℝ) ^ moment
  let componentTolerance := tolerance / (1 + cardinalMoment)
  have hComponentTolerancePositive : 0 < componentTolerance := by
    exact div_pos hTolerance (by positivity)
  have hEach : ∀ᶠ cutoff : ℕ in atTop,
      ∀ terms ∈ support, ∀ᶠ ambient : ℕ in atTop,
        ∀ hAmbient : 0 < ambient,
          zmodAverage hAmbient (fun difference : ZMod ambient =>
            normalizedCoprimeShiftedCollisionWitness cutoff
                (sieveLevel
                  (sieveExponent length hLength density hDensity hDensityUpper) ambient)
                terms difference ^ moment) < componentTolerance := by
    rw [Finset.eventually_all]
    intro terms hTerms
    have hTermsBounds : 2 ≤ terms ∧ terms ≤ termBound := by
      simpa only [support, Finset.mem_Icc] using hTerms
    exact
      eventually_eventually_zmodAverage_normalizedCoprimeShiftedCollisionWitness_pow_lt
        length hLength density hDensity hDensityUpper
        (by simpa only [termBound] using hTermsBounds.2)
        hMomentPositive hMomentBudget hComponentTolerancePositive
  filter_upwards [hEach] with cutoff hEach
  have hEachAmbient : ∀ᶠ ambient : ℕ in atTop,
      ∀ terms ∈ support, ∀ hAmbient : 0 < ambient,
        zmodAverage hAmbient (fun difference : ZMod ambient =>
          normalizedCoprimeShiftedCollisionWitness cutoff
              (sieveLevel
                (sieveExponent length hLength density hDensity hDensityUpper) ambient)
              terms difference ^ moment) < componentTolerance := by
    rw [Finset.eventually_all]
    intro terms hTerms
    exact hEach terms hTerms
  filter_upwards [hEachAmbient] with ambient hEachAmbient
  intro hAmbient
  let level := sieveLevel
    (sieveExponent length hLength density hDensity hDensityUpper) ambient
  have hAggregate :=
    zmodAverage_normalizedCoprimeShiftedCollisionEnvelope_pow_le
      (cutoff := cutoff) (level := level) (termBound := termBound)
      hAmbient hMomentPositive
  calc
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        normalizedCoprimeShiftedCollisionEnvelope
          cutoff level termBound difference ^ moment) ≤
      (support.card : ℝ) ^ (moment - 1) *
        ∑ terms ∈ support,
          zmodAverage hAmbient (fun difference : ZMod ambient =>
            normalizedCoprimeShiftedCollisionWitness
              cutoff level terms difference ^ moment) := by
      simpa only [support] using hAggregate
    _ ≤ (support.card : ℝ) ^ (moment - 1) *
        ∑ _terms ∈ support, componentTolerance := by
      gcongr with terms hTerms
      exact (hEachAmbient terms hTerms hAmbient).le
    _ = cardinalMoment * componentTolerance := by
      simp only [sum_const, nsmul_eq_mul]
      dsimp only [cardinalMoment]
      calc
        (support.card : ℝ) ^ (moment - 1) *
              ((support.card : ℝ) * componentTolerance) =
            ((support.card : ℝ) ^ (moment - 1) * support.card) *
              componentTolerance := by ring
        _ = (support.card : ℝ) ^ moment * componentTolerance := by
          rw [← pow_succ, Nat.sub_add_cancel hMomentPositive]
    _ = tolerance * cardinalMoment / (1 + cardinalMoment) := by
      dsimp only [componentTolerance]
      ring
    _ < tolerance := by
      rw [div_lt_iff₀ (by positivity : 0 < 1 + cardinalMoment)]
      have hCardinalMomentNonnegative : 0 ≤ cardinalMoment := by
        exact pow_nonneg (Nat.cast_nonneg support.card) moment
      nlinarith

end Submission.SieveShiftedCoprimeCenteredAggregate
