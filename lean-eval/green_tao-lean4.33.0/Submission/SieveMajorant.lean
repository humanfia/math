import Submission.WTrick
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open scoped BigOperators ArithmeticFunction.Moebius

namespace Submission.SieveMajorant

open Finset
open Submission.Pseudorandom
open Submission.RelativeSzemeredi
open Submission.WTrick

noncomputable def sieveComplexity
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) : ℕ :=
  let budget := relativeBudget length hLength density hDensity hDensityUpper
  1 + (budget.variableCount + budget.formCount + budget.coefficientBound +
    budget.correlationTermCount + budget.momentOrder + budget.momentValueBound)

lemma sieveComplexity_pos
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    0 < sieveComplexity length hLength density hDensity hDensityUpper := by
  simp only [sieveComplexity]
  omega

noncomputable def sieveExponent
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) : ℝ :=
  (((100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
    128 ^ sieveComplexity length hLength density hDensity hDensityUpper : ℕ) : ℝ))⁻¹

lemma sieveExponent_pos
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    0 < sieveExponent length hLength density hDensity hDensityUpper := by
  unfold sieveExponent
  apply inv_pos.mpr
  exact_mod_cast Nat.mul_pos
    (Nat.mul_pos (by norm_num)
      (pow_pos (sieveComplexity_pos length hLength density hDensity hDensityUpper) 5))
    (pow_pos (by norm_num) _)

lemma sieveExponent_lt_one
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    sieveExponent length hLength density hDensity hDensityUpper < 1 := by
  unfold sieveExponent
  have hDenominator : 0 <
      (((100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
        128 ^ sieveComplexity length hLength density hDensity hDensityUpper : ℕ) : ℝ)) := by
    exact_mod_cast Nat.mul_pos
      (Nat.mul_pos (by norm_num)
        (pow_pos (sieveComplexity_pos length hLength density hDensity hDensityUpper) 5))
      (pow_pos (by norm_num) _)
  apply (inv_lt_one₀ hDenominator).2
  have hComplexityOne : 1 ≤
      sieveComplexity length hLength density hDensity hDensityUpper :=
    sieveComplexity_pos length hLength density hDensity hDensityUpper
  have hComplexityPower : 1 ≤
      sieveComplexity length hLength density hDensity hDensityUpper ^ 5 :=
    Nat.one_le_pow 5
      (sieveComplexity length hLength density hDensity hDensityUpper)
      (sieveComplexity_pos length hLength density hDensity hDensityUpper)
  have hExponential : 1 ≤
      128 ^ sieveComplexity length hLength density hDensity hDensityUpper :=
    Nat.one_le_pow
      (sieveComplexity length hLength density hDensity hDensityUpper) 128 (by norm_num)
  have hHundred : 100 ≤
      100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
        128 ^ sieveComplexity length hLength density hDensity hDensityUpper := by
    calc
      100 = 100 * 1 * 1 := by norm_num
      _ ≤ 100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
          128 ^ sieveComplexity length hLength density hDensity hDensityUpper :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hComplexityPower) hExponential
  exact_mod_cast (show 1 <
    100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
      128 ^ sieveComplexity length hLength density hDensity hDensityUpper by omega)

noncomputable def sieveLevel (exponent : ℝ) (modulus : ℕ) : ℕ :=
  ⌊(modulus : ℝ) ^ exponent⌋₊

noncomputable def truncatedDivisorSum (level value : ℕ) : ℝ :=
  ∑ divisor ∈ value.divisors with divisor ≤ level,
    (ArithmeticFunction.moebius divisor : ℝ) *
      Real.log ((level : ℝ) / divisor)

lemma truncatedDivisorSum_prime {level value : ℕ}
    (hLevel : 1 ≤ level) (hPrime : value.Prime) (hLevelValue : level < value) :
    truncatedDivisorSum level value = Real.log level := by
  have hFiltered : value.divisors.filter (fun divisor => divisor ≤ level) = {1} := by
    rw [hPrime.divisors]
    ext divisor
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hDivisor⟩
      · rfl
      · omega
    · intro hDivisor
      subst divisor
      exact ⟨Or.inl rfl, hLevel⟩
  rw [truncatedDivisorSum, hFiltered]
  simp

noncomputable def normalizedPrimeLogWeight (modulus value : ℕ) : ℝ :=
  ((Nat.totient modulus : ℝ) / modulus) * primeLogWeight value

noncomputable def envelopingMajorantValue (modulus level value : ℕ) : ℝ :=
  (((Nat.totient modulus : ℝ) / modulus) / Real.log level) *
    truncatedDivisorSum level value ^ 2

lemma envelopingMajorantValue_nonnegative {modulus level value : ℕ}
    (hModulus : 0 < modulus) (hLevel : 2 ≤ level) :
    0 ≤ envelopingMajorantValue modulus level value := by
  unfold envelopingMajorantValue
  have hTotient : 0 ≤ (Nat.totient modulus : ℝ) := by positivity
  have hModulusReal : (0 : ℝ) < modulus := by positivity
  have hLog : 0 < Real.log level := Real.log_pos (by exact_mod_cast hLevel)
  positivity

theorem scaled_primeLogWeight_le_majorant {modulus level value : ℕ}
    (hModulus : 0 < modulus) (hLevel : 2 ≤ level)
    (hPrime : value.Prime) (hLevelValue : level < value)
    {scale : ℝ} (hScale : scale * Real.log value ≤ Real.log level) :
    scale * normalizedPrimeLogWeight modulus value ≤
      envelopingMajorantValue modulus level value := by
  have hDivisorSum := truncatedDivisorSum_prime (by omega : 1 ≤ level)
    hPrime hLevelValue
  have hTotient : 0 ≤ (Nat.totient modulus : ℝ) := by positivity
  have hModulusReal : (0 : ℝ) < modulus := by positivity
  have hLog : 0 < Real.log level := Real.log_pos (by exact_mod_cast hLevel)
  rw [normalizedPrimeLogWeight, primeLogWeight_eq_log hPrime,
    envelopingMajorantValue, hDivisorSum]
  have hScaleWeighted := mul_le_mul_of_nonneg_left hScale
    (div_nonneg hTotient hModulusReal.le)
  calc
    scale * ((Nat.totient modulus : ℝ) / modulus * Real.log value) =
        ((Nat.totient modulus : ℝ) / modulus) * (scale * Real.log value) := by ring
    _ ≤ ((Nat.totient modulus : ℝ) / modulus) * Real.log level := hScaleWeighted
    _ = ((Nat.totient modulus : ℝ) / modulus / Real.log level) *
        Real.log level ^ 2 := by field_simp

noncomputable def primeDominationThreshold (exponent : ℝ) (modulus residue : ℕ) : ℕ :=
  max 2 ⌈Real.exp
    (Real.log (modulus + residue + 1) + 2 * Real.log 2 / exponent)⌉₊

theorem wTrickedPrime_le_majorant
    {exponent : ℝ} (hExponent : 0 < exponent)
    {modulus residue count index : ℕ} (hModulus : 0 < modulus)
    (hThreshold : primeDominationThreshold exponent modulus residue ≤ count)
    (hIndex : index < count)
    (hPrime : (modulus * index + residue).Prime)
    (hLevelValue : sieveLevel exponent count < modulus * index + residue) :
    (exponent / 2) * normalizedPrimeLogWeight modulus (modulus * index + residue) ≤
      envelopingMajorantValue modulus (sieveLevel exponent count)
        (modulus * index + residue) := by
  let thresholdValue : ℝ :=
    Real.log (modulus + residue + 1) + 2 * Real.log 2 / exponent
  have hTwoCount : 2 ≤ count :=
    le_trans (le_max_left 2
      ⌈Real.exp thresholdValue⌉₊) hThreshold
  have hCeilCount : ⌈Real.exp thresholdValue⌉₊ ≤ count :=
    le_trans (le_max_right 2
      ⌈Real.exp thresholdValue⌉₊) hThreshold
  have hCountReal : (0 : ℝ) < count := by positivity
  have hExpThreshold : Real.exp thresholdValue ≤ (count : ℝ) := by
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hCeilCount)
  have hLogCount : thresholdValue ≤ Real.log count :=
    (Real.le_log_iff_exp_le hCountReal).2 hExpThreshold
  have hConstantOne : (1 : ℝ) ≤ modulus + residue + 1 := by
    exact_mod_cast (by omega : 1 ≤ modulus + residue + 1)
  have hLogConstant : 0 ≤ Real.log (modulus + residue + 1) :=
    Real.log_nonneg hConstantOne
  have hExponentLogCount : 2 * Real.log 2 ≤ exponent * Real.log count := by
    have hScaled := mul_le_mul_of_nonneg_left hLogCount hExponent.le
    have hCancel : exponent * (2 * Real.log 2 / exponent) =
        2 * Real.log 2 := by
      field_simp
    dsimp [thresholdValue] at hScaled
    rw [mul_add, hCancel] at hScaled
    nlinarith
  have hPowerFour : (4 : ℝ) ≤ (count : ℝ) ^ exponent := by
    rw [Real.rpow_def_of_pos hCountReal]
    have hLogOrder : 2 * Real.log 2 ≤ Real.log count * exponent := by
      nlinarith [hExponentLogCount]
    have hExpOrder := (Real.exp_le_exp).2 hLogOrder
    calc
      (4 : ℝ) = Real.exp (2 * Real.log 2) := by
        rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring,
          Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      _ ≤ Real.exp (Real.log count * exponent) := hExpOrder
  have hPowerPositive : 0 < (count : ℝ) ^ exponent :=
    Real.rpow_pos_of_pos hCountReal exponent
  have hFloorOne : 1 ≤ sieveLevel exponent count := by
    unfold sieveLevel
    have hOneFour : ((1 : ℕ) : ℝ) ≤ (4 : ℝ) := by norm_num
    exact Nat.le_floor (le_trans hOneFour hPowerFour)
  have hFloorOneReal : (1 : ℝ) ≤ sieveLevel exponent count := by
    exact_mod_cast hFloorOne
  have hPowerLtFloorSucc :
      (count : ℝ) ^ exponent < (sieveLevel exponent count : ℝ) + 1 := by
    simpa only [sieveLevel] using Nat.lt_floor_add_one ((count : ℝ) ^ exponent)
  have hHalfPowerLtFloor :
      (count : ℝ) ^ exponent / 2 < (sieveLevel exponent count : ℝ) := by
    nlinarith
  have hLevel : 2 ≤ sieveLevel exponent count := by
    have hTwoLt : (2 : ℝ) < sieveLevel exponent count := by
      nlinarith [hPowerFour, hHalfPowerLtFloor]
    exact_mod_cast (le_of_lt hTwoLt)
  have hHalfPowerPositive : 0 < (count : ℝ) ^ exponent / 2 := by positivity
  have hLogHalfPower :
      exponent * Real.log count - Real.log 2 ≤
        Real.log (sieveLevel exponent count) := by
    have hLogOrder := Real.log_le_log hHalfPowerPositive
      (le_of_lt hHalfPowerLtFloor)
    rw [Real.log_div (ne_of_gt hPowerPositive) (by norm_num),
      Real.log_rpow hCountReal exponent] at hLogOrder
    exact hLogOrder
  have hValueBoundNat :
      modulus * index + residue < (modulus + residue + 1) * count := by
    have hFirst : modulus * index + residue < modulus * count + residue := by
      exact Nat.add_lt_add_right ((Nat.mul_lt_mul_left hModulus).2 hIndex) residue
    have hResidue : residue ≤ (residue + 1) * count := by
      have hOneCount : 1 ≤ count := by omega
      simpa using Nat.mul_le_mul (Nat.le_succ residue) hOneCount
    calc
      modulus * index + residue < modulus * count + residue := hFirst
      _ ≤ modulus * count + (residue + 1) * count :=
        Nat.add_le_add_left hResidue _
      _ = (modulus + residue + 1) * count := by ring
  have hValuePositive : (0 : ℝ) < modulus * index + residue := by
    exact_mod_cast hPrime.pos
  have hValueBound : (modulus * index + residue : ℝ) ≤
      (modulus + residue + 1 : ℕ) * count := by
    exact_mod_cast le_of_lt hValueBoundNat
  have hLogValue : Real.log (modulus * index + residue) ≤
      Real.log (modulus + residue + 1) + Real.log count := by
    calc
      Real.log (modulus * index + residue) ≤
          Real.log ((modulus + residue + 1 : ℕ) * count) :=
        Real.log_le_log hValuePositive hValueBound
      _ = Real.log (modulus + residue + 1) + Real.log count := by
        rw [Real.log_mul (by positivity) (ne_of_gt hCountReal)]
        push_cast
        norm_num
  have hCancelHalf : (exponent / 2) * (2 * Real.log 2 / exponent) =
      Real.log 2 := by
    field_simp
  have hHalfExponentNonnegative : 0 ≤ exponent / 2 :=
    div_nonneg hExponent.le (by norm_num)
  have hScaledThreshold := mul_le_mul_of_nonneg_left hLogCount
    hHalfExponentNonnegative
  dsimp [thresholdValue] at hScaledThreshold
  rw [mul_add, hCancelHalf] at hScaledThreshold
  have hScaleLog : (exponent / 2) * Real.log (modulus * index + residue) ≤
      Real.log (sieveLevel exponent count) := by
    have hScaledValue := mul_le_mul_of_nonneg_left hLogValue
      hHalfExponentNonnegative
    calc
      (exponent / 2) * Real.log (modulus * index + residue) ≤
          (exponent / 2) *
            (Real.log (modulus + residue + 1) + Real.log count) := hScaledValue
      _ ≤ exponent * Real.log count - Real.log 2 := by
        nlinarith
      _ ≤ Real.log (sieveLevel exponent count) := hLogHalfPower
  apply scaled_primeLogWeight_le_majorant hModulus hLevel hPrime hLevelValue
  simpa only [Nat.cast_add, Nat.cast_mul] using hScaleLog

noncomputable def envelopingMajorant (modulus residue level : ℕ)
    {ambient : ℕ} (value : ZMod ambient) : ℝ :=
  envelopingMajorantValue modulus level (modulus * value.val + residue)

lemma envelopingMajorant_nonnegative {modulus residue level ambient : ℕ}
    (hModulus : 0 < modulus) (hLevel : 2 ≤ level) (value : ZMod ambient) :
    0 ≤ envelopingMajorant modulus residue level value :=
  envelopingMajorantValue_nonnegative hModulus hLevel

end Submission.SieveMajorant
