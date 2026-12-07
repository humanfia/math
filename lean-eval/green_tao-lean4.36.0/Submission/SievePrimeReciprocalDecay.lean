import Mathlib.NumberTheory.Harmonic.Bounds
import Submission.SievePrimeCountingDensity

open scoped BigOperators Topology

namespace Submission.SievePrimeReciprocalDecay

open Filter Finset
open Submission.SievePrimeCountingDensity
open Submission.SievePrimorialReciprocalSum

noncomputable def primeCountingPartialTerm (index : ℕ) : ℝ :=
  (Nat.primeCounting index : ℝ) / ((index : ℝ) * (index + 1))

lemma primeCountingPartialTerm_nonnegative (index : ℕ) :
    0 ≤ primeCountingPartialTerm index := by
  unfold primeCountingPartialTerm
  positivity

lemma primeCountingPartialTerm_le_inv
    {coefficient : ℝ} (hCoefficient : 0 ≤ coefficient)
    {index : ℕ} (hIndex : 0 < index)
    (hCount : (Nat.primeCounting index : ℝ) ≤ coefficient * index) :
    primeCountingPartialTerm index ≤ coefficient * (index : ℝ)⁻¹ := by
  unfold primeCountingPartialTerm
  have hIndexReal : (0 : ℝ) < index := Nat.cast_pos.mpr hIndex
  have hSuccReal : (0 : ℝ) < index + 1 := by positivity
  rw [div_le_iff₀ (mul_pos hIndexReal hSuccReal)]
  calc
    (Nat.primeCounting index : ℝ) ≤ coefficient * index := hCount
    _ ≤ coefficient * (index + 1) :=
      mul_le_mul_of_nonneg_left
        (by norm_num : (index : ℝ) ≤ index + 1) hCoefficient
    _ = (coefficient * (index : ℝ)⁻¹) *
        ((index : ℝ) * (index + 1)) := by
      field_simp

theorem eventually_primeReciprocalSum_le_log
    {coefficient : ℝ} (hCoefficient : 0 < coefficient) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ᶠ cutoff : ℕ in atTop,
        primeReciprocalSum cutoff ≤
          constant + coefficient * (1 + Real.log cutoff) := by
  obtain ⟨start, hStart⟩ :=
    Filter.eventually_atTop.mp (eventually_primeCounting_le_mul hCoefficient)
  let threshold := max start 1
  let constant :=
    (∑ index ∈ Finset.Icc 1 (threshold - 1),
      primeCountingPartialTerm index) + coefficient
  have hConstant : 0 ≤ constant := by
    dsimp only [constant]
    exact add_nonneg
      (Finset.sum_nonneg fun index _ => primeCountingPartialTerm_nonnegative index)
      hCoefficient.le
  refine ⟨constant, hConstant, ?_⟩
  filter_upwards [eventually_ge_atTop threshold] with cutoff hCutoff
  have hThresholdPositive : 0 < threshold :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_right start 1)
  have hUnion : Finset.Icc 1 cutoff =
      Finset.Icc 1 (threshold - 1) ∪ Finset.Icc threshold cutoff := by
    ext index
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hDisjoint : Disjoint (Finset.Icc 1 (threshold - 1))
      (Finset.Icc threshold cutoff) := by
    rw [Finset.disjoint_left]
    intro index hLeft hRight
    simp only [Finset.mem_Icc] at hLeft hRight
    omega
  have hTerminal :
      (Nat.primeCounting cutoff : ℝ) / (cutoff + 1) ≤ coefficient := by
    have hCount := hStart cutoff ((le_max_left start 1).trans hCutoff)
    have hSuccReal : (0 : ℝ) < cutoff + 1 := by positivity
    rw [div_le_iff₀ hSuccReal]
    exact hCount.trans (mul_le_mul_of_nonneg_left
      (by norm_num : (cutoff : ℝ) ≤ cutoff + 1) hCoefficient.le)
  have hTail :
      (∑ index ∈ Finset.Icc threshold cutoff,
          primeCountingPartialTerm index) ≤
        coefficient * (harmonic cutoff : ℝ) := by
    calc
      (∑ index ∈ Finset.Icc threshold cutoff,
          primeCountingPartialTerm index) ≤
          ∑ index ∈ Finset.Icc threshold cutoff,
            coefficient * (index : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro index hIndex
        have hIndexData := Finset.mem_Icc.mp hIndex
        exact primeCountingPartialTerm_le_inv hCoefficient.le
          (hThresholdPositive.trans_le hIndexData.1)
          (hStart index ((le_max_left start 1).trans hIndexData.1))
      _ = coefficient * ∑ index ∈ Finset.Icc threshold cutoff,
          (index : ℝ)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ coefficient * ∑ index ∈ Finset.Icc 1 cutoff,
          (index : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hCoefficient.le
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro index hIndex
          simp only [Finset.mem_Icc] at hIndex ⊢
          exact ⟨hThresholdPositive.trans_le hIndex.1, hIndex.2⟩
        · intro index hIndex _
          positivity
      _ = coefficient * (harmonic cutoff : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        congr 1
  rw [primeReciprocalSum_eq_partialSummation, hUnion,
    Finset.sum_union hDisjoint]
  calc
    (Nat.primeCounting cutoff : ℝ) / (cutoff + 1) +
        ((∑ index ∈ Finset.Icc 1 (threshold - 1),
            primeCountingPartialTerm index) +
          ∑ index ∈ Finset.Icc threshold cutoff,
            primeCountingPartialTerm index) ≤
      coefficient +
        ((∑ index ∈ Finset.Icc 1 (threshold - 1),
            primeCountingPartialTerm index) +
          coefficient * (harmonic cutoff : ℝ)) := by
      gcongr
    _ ≤ constant + coefficient * (1 + Real.log cutoff) := by
      dsimp only [constant]
      have hHarmonic := harmonic_le_one_add_log cutoff
      nlinarith

noncomputable def primeReciprocalLogRatio (cutoff : ℕ) : ℝ :=
  primeReciprocalSum cutoff / Real.log cutoff

lemma primeReciprocalLogRatio_nonnegative (cutoff : ℕ) :
    0 ≤ primeReciprocalLogRatio cutoff := by
  unfold primeReciprocalLogRatio
  exact div_nonneg (primeReciprocalSum_nonnegative cutoff)
    (Real.log_natCast_nonneg cutoff)

theorem tendsto_primeReciprocalLogRatio :
    Tendsto primeReciprocalLogRatio atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro lower hLower
    exact Filter.Eventually.of_forall fun cutoff =>
      hLower.trans_le (primeReciprocalLogRatio_nonnegative cutoff)
  · intro upper hUpper
    let coefficient := upper / 2
    have hCoefficient : 0 < coefficient := by
      dsimp only [coefficient]
      linarith
    obtain ⟨constant, hConstant, hReciprocal⟩ :=
      eventually_primeReciprocalSum_le_log hCoefficient
    let comparison := fun cutoff : ℕ =>
      (constant + coefficient) * (Real.log cutoff)⁻¹ + coefficient
    have hLog : Tendsto (fun cutoff : ℕ => Real.log cutoff) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hComparison : Tendsto comparison atTop (𝓝 coefficient) := by
      have hConstantTendsto :
          Tendsto (fun _ : ℕ => coefficient) atTop (𝓝 coefficient) :=
        tendsto_const_nhds
      simpa [comparison] using
        (hLog.inv_tendsto_atTop.const_mul (constant + coefficient)).add
          hConstantTendsto
    have hComparisonUpper : ∀ᶠ cutoff : ℕ in atTop,
        comparison cutoff < upper :=
      (tendsto_order.mp hComparison).2 upper
        (by dsimp only [coefficient]; linarith)
    filter_upwards [hReciprocal, hComparisonUpper, eventually_ge_atTop 2]
      with cutoff hBound hComparisonBound hCutoff
    have hLogPositive : 0 < Real.log cutoff :=
      Real.log_pos (by exact_mod_cast hCutoff)
    calc
      primeReciprocalLogRatio cutoff ≤ comparison cutoff := by
        rw [primeReciprocalLogRatio, div_le_iff₀ hLogPositive]
        calc
          primeReciprocalSum cutoff ≤
              constant + coefficient * (1 + Real.log cutoff) := hBound
          _ = comparison cutoff * Real.log cutoff := by
            dsimp only [comparison]
            field_simp
            ring
      _ < upper := hComparisonBound

end Submission.SievePrimeReciprocalDecay
