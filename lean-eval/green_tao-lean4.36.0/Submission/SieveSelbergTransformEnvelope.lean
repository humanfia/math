import Submission.SieveSelbergSmoothMass

open scoped BigOperators Topology

namespace Submission.SieveSelbergTransformEnvelope

open Filter Metric
open Submission.SieveMoebiusFloorScale
open Submission.SieveMoebiusScaleError
open Submission.SieveMoebiusSecondNewman
open Submission.SieveSelbergNormalization

noncomputable def fixedModulusTransformErrorEnvelope
    (modulus bound : ℕ) : ℝ :=
  |coprimeMoebiusLogTransform (bound : ℝ) bound modulus -
      (modulus : ℝ) / Nat.totient modulus| +
    (bound : ℝ)⁻¹ * (1 + Real.log bound)

lemma fixedModulusTransformErrorEnvelope_nonnegative_of_pos
    (modulus : ℕ) {bound : ℕ} (hBound : 0 < bound) :
    0 ≤ fixedModulusTransformErrorEnvelope modulus bound := by
  unfold fixedModulusTransformErrorEnvelope
  positivity

theorem tendsto_fixedModulusTransformErrorEnvelope
    (modulus : ℕ) [NeZero modulus] :
    Tendsto (fixedModulusTransformErrorEnvelope modulus)
      atTop (𝓝 0) := by
  have hTransform :
      Tendsto
        (fun bound : ℕ =>
          coprimeMoebiusLogTransform (bound : ℝ) bound modulus -
            (modulus : ℝ) / Nat.totient modulus)
        atTop (𝓝 0) := by
    simpa using (tendsto_coprimeMoebiusLogTransform modulus).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
        (modulus : ℝ) / Nat.totient modulus) atTop _)
  have hTransformAbs :
      Tendsto
        (fun bound : ℕ =>
          |coprimeMoebiusLogTransform (bound : ℝ) bound modulus -
            (modulus : ℝ) / Nat.totient modulus|)
        atTop (𝓝 0) := by
    simpa only [abs_zero] using hTransform.abs
  have hFloor := tendsto_floor_harmonic_envelope (divisor := 1) Nat.zero_lt_one
  have hFloor' :
      Tendsto
        (fun bound : ℕ =>
          (bound : ℝ)⁻¹ * (1 + Real.log bound))
        atTop (𝓝 0) := by
    simpa using hFloor
  change Tendsto
    (fun bound : ℕ =>
      |coprimeMoebiusLogTransform (bound : ℝ) bound modulus -
          (modulus : ℝ) / Nat.totient modulus| +
        (bound : ℝ)⁻¹ * (1 + Real.log bound)) atTop (𝓝 0)
  simpa only [zero_add] using hTransformAbs.add hFloor'

lemma one_add_log_div_le_one
    {bound : ℕ} (hBound : 0 < bound) :
    (bound : ℝ)⁻¹ * (1 + Real.log bound) ≤ 1 := by
  have hBoundReal : 0 < (bound : ℝ) := Nat.cast_pos.mpr hBound
  have hLog := Real.log_le_sub_one_of_pos hBoundReal
  rw [inv_mul_le_iff₀ hBoundReal]
  linarith

theorem abs_floorScaledTransform_sub_limit_le_envelope
    {modulus level divisor : ℕ}
    (hDivisor : 0 < divisor) (hDivisorLevel : divisor ≤ level) :
    |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
          (level / divisor) modulus -
        (modulus : ℝ) / Nat.totient modulus| ≤
      fixedModulusTransformErrorEnvelope modulus (level / divisor) := by
  have hFloor : 0 < level / divisor :=
    (Nat.le_div_iff_mul_le hDivisor).mpr (by simpa using hDivisorLevel)
  have hLevel : 0 < level := hDivisor.trans_le hDivisorLevel
  have hScaleError :
      |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) modulus -
          coprimeMoebiusLogTransform (level / divisor : ℕ)
            (level / divisor) modulus| ≤
        ((level / divisor : ℕ) : ℝ)⁻¹ *
          (1 + Real.log (level / divisor : ℕ)) := by
    calc
      |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) modulus -
          coprimeMoebiusLogTransform (level / divisor : ℕ)
            (level / divisor) modulus| ≤
        |Real.log
            (((level : ℝ) / divisor) / (level / divisor : ℕ))| *
          (1 + Real.log (level / divisor : ℕ)) :=
        abs_coprimeMoebiusLogTransform_sub_scale_le
          (div_ne_zero (Nat.cast_ne_zero.mpr hLevel.ne')
            (Nat.cast_ne_zero.mpr hDivisor.ne'))
          (Nat.cast_ne_zero.mpr hFloor.ne') _ _
      _ ≤ ((level / divisor : ℕ) : ℝ)⁻¹ *
          (1 + Real.log (level / divisor : ℕ)) := by
        exact mul_le_mul_of_nonneg_right
          (abs_log_real_div_floor_ratio_le hDivisor hFloor)
          (add_nonneg zero_le_one
            (Real.log_nonneg (by exact_mod_cast hFloor)))
  unfold fixedModulusTransformErrorEnvelope
  calc
    |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
          (level / divisor) modulus -
        (modulus : ℝ) / Nat.totient modulus| =
      |(coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) modulus -
          coprimeMoebiusLogTransform (level / divisor : ℕ)
            (level / divisor) modulus) +
        (coprimeMoebiusLogTransform (level / divisor : ℕ)
            (level / divisor) modulus -
          (modulus : ℝ) / Nat.totient modulus)| := by
      congr 1
      ring
    _ ≤ |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) modulus -
          coprimeMoebiusLogTransform (level / divisor : ℕ)
            (level / divisor) modulus| +
        |coprimeMoebiusLogTransform (level / divisor : ℕ)
            (level / divisor) modulus -
          (modulus : ℝ) / Nat.totient modulus| := abs_add_le _ _
    _ ≤ _ := by
      simpa [add_comm] using add_le_add_right hScaleError
        |coprimeMoebiusLogTransform (level / divisor : ℕ)
            (level / divisor) modulus -
          (modulus : ℝ) / Nat.totient modulus|

theorem exists_fixedModulusTransformErrorEnvelope_bound
    (modulus : ℕ) [NeZero modulus] :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ bound : ℕ,
        fixedModulusTransformErrorEnvelope modulus bound ≤ constant := by
  have hBounded := Metric.isBounded_range_of_tendsto
    (fixedModulusTransformErrorEnvelope modulus)
    (tendsto_fixedModulusTransformErrorEnvelope modulus)
  obtain ⟨radius, hRadius⟩ := hBounded.subset_closedBall 0
  refine ⟨max radius 0, le_max_right _ _, fun bound => ?_⟩
  have hMember := hRadius (Set.mem_range_self bound)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hMember
  exact (le_abs_self _).trans (hMember.trans (le_max_left _ _))

theorem exists_uniform_floorScaledTransform_error_bound
    (modulus : ℕ) [NeZero modulus] :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ {level divisor : ℕ}, 0 < divisor → divisor ≤ level →
        |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
              (level / divisor) modulus -
            (modulus : ℝ) / Nat.totient modulus| ≤ constant := by
  obtain ⟨constant, hConstant, hBound⟩ :=
    exists_fixedModulusTransformErrorEnvelope_bound modulus
  exact ⟨constant, hConstant, fun hDivisor hDivisorLevel =>
    (abs_floorScaledTransform_sub_limit_le_envelope
      hDivisor hDivisorLevel).trans (hBound _)⟩

end Submission.SieveSelbergTransformEnvelope
