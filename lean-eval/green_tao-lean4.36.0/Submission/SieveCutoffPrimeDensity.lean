import Submission.SieveCutoffPrimeWeight
import Submission.SieveShiftedEulerZeroDecay

open scoped BigOperators Topology

namespace Submission.SieveCutoffPrimeDensity

open Filter Finset
open Submission.SieveCutoffPrimeWeight
open Submission.SieveMajorant
open Submission.SieveShiftedEulerZeroDecay
open Submission.WTrick

noncomputable def smallResiduePrimeLogSum
    (modulus count residue level : ℕ) : ℝ :=
  ∑ value ∈ range count,
    if modulus * value + residue ≤ level then
      primeLogWeight (modulus * value + residue)
    else 0

lemma residuePrimeLogSum_eq_cutoff_add_small
    (modulus count residue level : ℕ) :
    residuePrimeLogSum modulus count residue =
      cutoffResiduePrimeLogSum modulus count residue level +
        smallResiduePrimeLogSum modulus count residue level := by
  rw [residuePrimeLogSum, cutoffResiduePrimeLogSum, smallResiduePrimeLogSum,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro value hValue
  by_cases hCutoff : level < modulus * value + residue
  · simp [hCutoff, Nat.not_le_of_lt hCutoff]
  · have hSmall : modulus * value + residue ≤ level := by omega
    simp [hCutoff, hSmall]

lemma smallResiduePrimeLogSum_le_theta
    {modulus count residue level : ℕ} (hModulus : 0 < modulus) :
    smallResiduePrimeLogSum modulus count residue level ≤
      Chebyshev.theta level := by
  let smallIndices :=
    (range count).filter fun value => modulus * value + residue ≤ level
  have hInjective : Set.InjOn (fun value => modulus * value + residue)
      (smallIndices : Set ℕ) := by
    intro first hFirst second hSecond hEqual
    exact Nat.mul_left_cancel hModulus (Nat.add_right_cancel hEqual)
  have hSubset : smallIndices.image (fun value => modulus * value + residue) ⊆
      range (level + 1) := by
    intro value hValue
    obtain ⟨index, hIndex, rfl⟩ := mem_image.mp hValue
    exact mem_range.mpr (by
      have hBound := (mem_filter.mp hIndex).2
      omega)
  rw [smallResiduePrimeLogSum, ← Finset.sum_filter]
  change (∑ value ∈ smallIndices,
      primeLogWeight (modulus * value + residue)) ≤ _
  rw [← Finset.sum_image hInjective]
  calc
    (∑ value ∈ smallIndices.image (fun value => modulus * value + residue),
        primeLogWeight value) ≤
        ∑ value ∈ range (level + 1), primeLogWeight value :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset
        (fun value hValue hSmall => primeLogWeight_nonnegative value)
    _ = Chebyshev.theta level := sum_primeLogWeight_range level

theorem residuePrimeLogSum_le_cutoff_add_theta
    {modulus count residue level : ℕ} (hModulus : 0 < modulus) :
    residuePrimeLogSum modulus count residue ≤
      cutoffResiduePrimeLogSum modulus count residue level +
        Chebyshev.theta level := by
  rw [residuePrimeLogSum_eq_cutoff_add_small]
  exact add_le_add_right
    (smallResiduePrimeLogSum_le_theta
      (modulus := modulus) (count := count) (residue := residue) (level := level)
      hModulus)
    (cutoffResiduePrimeLogSum modulus count residue level)

theorem tendsto_theta_sieveLevel_div_zero
    {exponent : ℝ} (_hExponent : 0 < exponent) (hExponentOne : exponent < 1) :
    Tendsto (fun ambient : ℕ =>
      Chebyshev.theta (sieveLevel exponent ambient) / ambient) atTop (𝓝 0) := by
  have hUpper : ∀ᶠ ambient : ℕ in atTop,
      Chebyshev.theta (sieveLevel exponent ambient) / ambient ≤
        Real.log 4 * (sieveLevel exponent ambient : ℝ) ^ 1 / ambient := by
    filter_upwards with ambient
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg ambient)
    simpa only [pow_one] using
      Chebyshev.theta_le_log4_mul_x
        (show (0 : ℝ) ≤ sieveLevel exponent ambient by positivity)
  apply squeeze_zero'
  · filter_upwards with ambient
    exact div_nonneg (Chebyshev.theta_nonneg _) (Nat.cast_nonneg ambient)
  · exact hUpper
  · exact tendsto_constant_mul_sieveLevel_pow_div_zero
      (Real.log 4) (Real.log_nonneg (by norm_num)) 1 (by simpa using hExponentOne)

theorem eventually_theta_sieveLevel_div_le
    {exponent tolerance : ℝ} (hExponent : 0 < exponent)
    (hExponentOne : exponent < 1) (hTolerance : 0 < tolerance) :
    ∀ᶠ ambient : ℕ in atTop,
      Chebyshev.theta (sieveLevel exponent ambient) / ambient ≤ tolerance := by
  filter_upwards [(tendsto_order.mp
    (tendsto_theta_sieveLevel_div_zero hExponent hExponentOne)).2
      tolerance hTolerance] with ambient hAmbient
  exact hAmbient.le

end Submission.SieveCutoffPrimeDensity
