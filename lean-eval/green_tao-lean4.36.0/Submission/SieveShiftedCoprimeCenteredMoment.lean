import Submission.SieveShiftedCoprimeKernelMomentDecay
import Submission.SieveShiftedEulerZModMoment

open scoped BigOperators

namespace Submission.SieveShiftedCoprimeCenteredMoment

open Finset
open Submission.FiniteAverage
open Submission.SieveLattice
open Submission.SieveShiftedCoprimeCenteredEnvelope
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerNonzeroMoment

theorem zmodAverage_shiftedPairNaturalEulerProduct_pow_le_mainProduct
    {ambient terms exponent : ℕ} (hAmbient : 0 < ambient)
    (support : Finset ℕ) (hPrimes : ∀ prime ∈ support, prime.Prime) :
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedPairNaturalEulerProduct terms support difference.val ^ exponent) ≤
      shiftedPairNaturalEulerProduct terms support 0 ^ exponent /
          (ambient : ℝ) +
        shiftedPairEulerMomentMainProduct terms exponent support := by
  rw [zmodAverage_val_eq_natIntervalAverage hAmbient
    (fun value => shiftedPairNaturalEulerProduct
      terms support value ^ exponent)]
  unfold natIntervalAverage
  have hRange : Finset.range ambient =
      insert 0 (Ioc 0 (ambient - 1)) := by
    ext value
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hRange, Finset.sum_insert (by simp)]
  have hNonzero := sum_Ioc_shiftedPairNaturalEulerProduct_pow_le
    (terms := terms) (exponent := exponent) hAmbient support hPrimes
  calc
    (shiftedPairNaturalEulerProduct terms support 0 ^ exponent +
        ∑ value ∈ Ioc 0 (ambient - 1),
          shiftedPairNaturalEulerProduct terms support value ^ exponent) /
        (ambient : ℝ) ≤
      (shiftedPairNaturalEulerProduct terms support 0 ^ exponent +
        (ambient : ℝ) *
          shiftedPairEulerMomentMainProduct terms exponent support) /
          (ambient : ℝ) := by
      exact div_le_div_of_nonneg_right
        (by linarith [hNonzero]) (by positivity)
    _ = shiftedPairNaturalEulerProduct terms support 0 ^ exponent /
          (ambient : ℝ) +
        shiftedPairEulerMomentMainProduct terms exponent support := by
      field_simp

lemma sub_one_pow_le_pow_sub_one
    {value : ℝ} (hValue : 1 ≤ value) {exponent : ℕ}
    (hExponent : 1 ≤ exponent) :
    (value - 1) ^ exponent ≤ value ^ exponent - 1 := by
  have hAdd := pow_add_pow_le (sub_nonneg.mpr hValue) (by norm_num : (0 : ℝ) ≤ 1)
    (Nat.ne_of_gt hExponent)
  have hReassociated : value - 1 + 1 = value := by ring
  rw [hReassociated, one_pow] at hAdd
  linarith

lemma shiftedPairNaturalEulerProduct_pow_sub_one_pow_le
    (terms : ℕ) (support : Finset ℕ) (value power moment : ℕ)
    (hMoment : 1 ≤ moment) :
    (shiftedPairNaturalEulerProduct terms support value ^ power - 1) ^ moment ≤
      shiftedPairNaturalEulerProduct terms support value ^ (power * moment) - 1 := by
  have hBase : 1 ≤
      shiftedPairNaturalEulerProduct terms support value ^ power :=
    one_le_pow₀
      (Submission.SieveShiftedCoprimeCenteredEnvelope.one_le_shiftedPairNaturalEulerProduct
        terms support value)
  simpa only [pow_mul] using
    sub_one_pow_le_pow_sub_one hBase hMoment

theorem zmodAverage_coprimeShiftedPairCenteredPoweredEnvelope_pow_le
    {ambient terms moment : ℕ} (hAmbient : 0 < ambient)
    (hMoment : 1 ≤ moment) (cutoff level : ℕ) :
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        coprimeShiftedPairCenteredPoweredEnvelope
          cutoff level terms difference ^ moment) ≤
      (2 : ℝ) ^ moment *
        (shiftedPairNaturalEulerProduct terms
              (coprimeAssignmentPrimeRange cutoff level terms) 0 ^
                (Submission.SieveShiftedEulerPairProduct.shiftedOrderedDistinctPairCount
                  terms * moment) /
            (ambient : ℝ) +
          shiftedPairEulerMomentMainProduct terms
              (Submission.SieveShiftedEulerPairProduct.shiftedOrderedDistinctPairCount
                terms * moment)
              (coprimeAssignmentPrimeRange cutoff level terms) - 1) := by
  let support := coprimeAssignmentPrimeRange cutoff level terms
  let power :=
    Submission.SieveShiftedEulerPairProduct.shiftedOrderedDistinctPairCount terms
  let exponent := power * moment
  let natural := fun difference : ZMod ambient =>
    shiftedPairNaturalEulerProduct terms support difference.val
  let excess := fun difference : ZMod ambient => natural difference ^ exponent - 1
  have hPrimes : ∀ prime ∈ support, prime.Prime := by
    intro prime hPrime
    exact Submission.SieveShiftedCoprimeMomentTail.prime_of_mem_coprimeAssignmentPrimeRange
      hPrime
  have hPointwise : ∀ difference : ZMod ambient,
      coprimeShiftedPairCenteredPoweredEnvelope
          cutoff level terms difference ^ moment ≤
        (2 : ℝ) ^ (moment - 1) *
          (excess difference + excess (-difference)) := by
    intro difference
    let first := natural difference ^ power - 1
    let second := natural (-difference) ^ power - 1
    have hFirstNonnegative : 0 ≤ first := by
      dsimp only [first]
      exact sub_nonneg.mpr <| one_le_pow₀ <|
        Submission.SieveShiftedCoprimeCenteredEnvelope.one_le_shiftedPairNaturalEulerProduct
          terms support difference.val
    have hSecondNonnegative : 0 ≤ second := by
      dsimp only [second, natural]
      exact sub_nonneg.mpr <| one_le_pow₀ <|
        Submission.SieveShiftedCoprimeCenteredEnvelope.one_le_shiftedPairNaturalEulerProduct
          terms support (-difference).val
    calc
      coprimeShiftedPairCenteredPoweredEnvelope
          cutoff level terms difference ^ moment =
        (first + second) ^ moment := by
          rfl
      _ ≤ (2 : ℝ) ^ (moment - 1) *
          (first ^ moment + second ^ moment) :=
        add_pow_le hFirstNonnegative hSecondNonnegative moment
      _ ≤ (2 : ℝ) ^ (moment - 1) *
          (excess difference + excess (-difference)) := by
        gcongr
        · exact shiftedPairNaturalEulerProduct_pow_sub_one_pow_le
            terms support difference.val power moment hMoment
        · exact shiftedPairNaturalEulerProduct_pow_sub_one_pow_le
            terms support (-difference).val power moment hMoment
  have hNegativeAverage :
      zmodAverage hAmbient (fun difference : ZMod ambient => excess (-difference)) =
        zmodAverage hAmbient excess := by
    simpa only [Equiv.neg_apply] using
      (zmodAverage_equiv hAmbient (Equiv.neg (ZMod ambient)) excess)
  have hNatural := zmodAverage_shiftedPairNaturalEulerProduct_pow_le_mainProduct
    (terms := terms) (exponent := exponent) hAmbient support hPrimes
  have hExcessAverage :
      zmodAverage hAmbient excess ≤
        shiftedPairNaturalEulerProduct terms support 0 ^ exponent /
            (ambient : ℝ) +
          shiftedPairEulerMomentMainProduct terms exponent support - 1 := by
    calc
      zmodAverage hAmbient excess =
          zmodAverage hAmbient
              (fun difference : ZMod ambient => natural difference ^ exponent) - 1 := by
        rw [zmodAverage_sub, zmodAverage_const]
      _ ≤ shiftedPairNaturalEulerProduct terms support 0 ^ exponent /
            (ambient : ℝ) +
          shiftedPairEulerMomentMainProduct terms exponent support - 1 :=
        sub_le_sub_right hNatural 1
  calc
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        coprimeShiftedPairCenteredPoweredEnvelope
          cutoff level terms difference ^ moment) ≤
      zmodAverage hAmbient (fun difference : ZMod ambient =>
        (2 : ℝ) ^ (moment - 1) *
          (excess difference + excess (-difference))) :=
      zmodAverage_mono hAmbient hPointwise
    _ = (2 : ℝ) ^ (moment - 1) *
        (zmodAverage hAmbient excess +
          zmodAverage hAmbient (fun difference : ZMod ambient =>
            excess (-difference))) := by
      rw [zmodAverage_smul, zmodAverage_add]
    _ = (2 : ℝ) ^ moment * zmodAverage hAmbient excess := by
      rw [hNegativeAverage, ← two_mul, ← mul_assoc, ← pow_succ]
      rw [Nat.sub_add_cancel hMoment]
    _ ≤ (2 : ℝ) ^ moment *
        (shiftedPairNaturalEulerProduct terms support 0 ^ exponent /
            (ambient : ℝ) +
          shiftedPairEulerMomentMainProduct terms exponent support - 1) :=
      mul_le_mul_of_nonneg_left hExcessAverage (by positivity)
    _ = _ := by rfl

end Submission.SieveShiftedCoprimeCenteredMoment
