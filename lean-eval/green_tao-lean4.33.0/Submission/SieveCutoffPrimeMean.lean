import Submission.SieveCutoffPrimeDensity

open scoped BigOperators Topology

namespace Submission.SieveCutoffPrimeMean

open Filter
open Submission.FiniteAverage
open Submission.SieveCutoffPrimeDensity
open Submission.SieveCutoffPrimeWeight
open Submission.SieveMajorant
open Submission.WTrick

noncomputable def cutoffPrimeMeanLowerBound (exponent : ℝ) : ℝ :=
  exponent * Real.log 2 / 16

lemma cutoffPrimeMeanLowerBound_pos
    {exponent : ℝ} (hExponent : 0 < exponent) :
    0 < cutoffPrimeMeanLowerBound exponent := by
  unfold cutoffPrimeMeanLowerBound
  positivity

lemma cutoffPrimeMeanLowerBound_le_one
    {exponent : ℝ} (hExponent : 0 < exponent) (hExponentOne : exponent < 1) :
    cutoffPrimeMeanLowerBound exponent ≤ 1 := by
  have hLogPositive : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLogUpper : Real.log 2 < 1 := by
    have hLog := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      (by norm_num : (2 : ℝ) ≠ 1)
    norm_num at hLog
    exact hLog
  unfold cutoffPrimeMeanLowerBound
  nlinarith

theorem cutoffPrimeMeanLowerBound_le_average
    {exponent : ℝ} (hExponent : 0 < exponent)
    {modulus count residue : ℕ} (hModulus : 0 < modulus) (hCount : 0 < count)
    (hDense :
      (Real.log 2 / 4) * ((modulus : ℝ) / Nat.totient modulus) * count ≤
        residuePrimeLogSum modulus count residue)
    (hTheta :
      Chebyshev.theta (sieveLevel exponent count) / count ≤ Real.log 2 / 8) :
    cutoffPrimeMeanLowerBound exponent ≤
      zmodAverage hCount (cutoffPrimeWeight exponent modulus residue) := by
  let normalizedTotient : ℝ := (Nat.totient modulus : ℝ) / modulus
  let cutoffSum := cutoffResiduePrimeLogSum modulus count residue
    (sieveLevel exponent count)
  let theta := Chebyshev.theta (sieveLevel exponent count)
  have hTotient : 0 < Nat.totient modulus := Nat.totient_pos.mpr hModulus
  have hModulusReal : (0 : ℝ) < modulus := by positivity
  have hCountReal : (0 : ℝ) < count := by positivity
  have hNormalizedNonnegative : 0 ≤ normalizedTotient := by
    dsimp only [normalizedTotient]
    positivity
  have hNormalizedLeOne : normalizedTotient ≤ 1 := by
    dsimp only [normalizedTotient]
    rw [div_le_one hModulusReal]
    exact_mod_cast Nat.totient_le modulus
  have hDenseScaled :
      (Real.log 2 / 4) * count ≤
        normalizedTotient * residuePrimeLogSum modulus count residue := by
    calc
      (Real.log 2 / 4) * count = normalizedTotient *
          ((Real.log 2 / 4) * ((modulus : ℝ) / Nat.totient modulus) * count) := by
        dsimp only [normalizedTotient]
        field_simp
      _ ≤ normalizedTotient * residuePrimeLogSum modulus count residue :=
        mul_le_mul_of_nonneg_left hDense hNormalizedNonnegative
  have hFullCutoff := residuePrimeLogSum_le_cutoff_add_theta
    (count := count) (residue := residue) (level := sieveLevel exponent count)
    hModulus
  have hThetaNonnegative : 0 ≤ theta := by
    dsimp only [theta]
    exact Chebyshev.theta_nonneg _
  have hScaledFull :
      normalizedTotient * residuePrimeLogSum modulus count residue ≤
        normalizedTotient * cutoffSum + theta := by
    calc
      normalizedTotient * residuePrimeLogSum modulus count residue ≤
          normalizedTotient * (cutoffSum + theta) :=
        mul_le_mul_of_nonneg_left hFullCutoff hNormalizedNonnegative
      _ = normalizedTotient * cutoffSum + normalizedTotient * theta := by ring
      _ ≤ normalizedTotient * cutoffSum + theta := by
        exact add_le_add_right
          (mul_le_of_le_one_left hThetaNonnegative hNormalizedLeOne) _
  have hThetaScaled : theta ≤ (Real.log 2 / 8) * count := by
    rw [div_le_iff₀ hCountReal] at hTheta
    simpa only [theta] using hTheta
  have hCutoffScaled :
      (Real.log 2 / 8) * count ≤ normalizedTotient * cutoffSum := by
    nlinarith [hDenseScaled, hScaledFull]
  rw [zmodAverage_cutoffPrimeWeight hCount, inv_mul_eq_div,
    le_div_iff₀ hCountReal]
  have hMultiply := mul_le_mul_of_nonneg_left hCutoffScaled
    (show 0 ≤ exponent / 2 by positivity)
  dsimp only [cutoffPrimeMeanLowerBound, normalizedTotient, cutoffSum] at *
  nlinarith

theorem eventually_exists_reducedResidue_cutoffPrimeMeanLowerBound
    {exponent : ℝ} (hExponent : 0 < exponent) (hExponentOne : exponent < 1)
    {modulus : ℕ} (hModulus : 1 < modulus) :
    ∀ᶠ count : ℕ in atTop,
      ∀ hCount : 0 < count,
        ∃ residue : ℕ,
          0 < residue ∧ residue < modulus ∧ residue.Coprime modulus ∧
            cutoffPrimeMeanLowerBound exponent ≤
              zmodAverage hCount
                (cutoffPrimeWeight exponent modulus residue) := by
  have hTheta := eventually_theta_sieveLevel_div_le hExponent hExponentOne
    (show 0 < Real.log 2 / 8 by positivity)
  filter_upwards [hTheta, eventually_ge_atTop (primeDensityThreshold modulus)]
    with count hTheta hThreshold
  intro hCount
  obtain ⟨residue, hResidueModulus, hResidueCoprime, hDense⟩ :=
    exists_dense_reduced_residue (show 0 < modulus by omega) hThreshold
  have hResiduePositive : 0 < residue := by
    by_contra hResidue
    have hResidueZero : residue = 0 := by omega
    subst residue
    simp only [Nat.coprime_zero_right] at hResidueCoprime
    omega
  refine ⟨residue, hResiduePositive, hResidueModulus, hResidueCoprime.symm, ?_⟩
  exact cutoffPrimeMeanLowerBound_le_average hExponent (by omega) hCount hDense hTheta

end Submission.SieveCutoffPrimeMean
