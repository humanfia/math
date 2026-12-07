import Submission.SievePrimorialReciprocalSum

open scoped Topology

namespace Submission.SievePrimeCountingDensity

open Filter

noncomputable def primeCountingDensity (cutoff : ℕ) : ℝ :=
  (Nat.primeCounting cutoff : ℝ) / cutoff

lemma primeCountingDensity_nonnegative (cutoff : ℕ) :
    0 ≤ primeCountingDensity cutoff := by
  unfold primeCountingDensity
  positivity

theorem eventually_primeCountingDensity_le_inv_log :
    ∀ᶠ cutoff : ℕ in atTop,
      primeCountingDensity cutoff ≤
        (Real.log 4 + 1) * (Real.log cutoff)⁻¹ := by
  have hChebyshevReal :=
    Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one
  have hChebyshevNat : ∀ᶠ cutoff : ℕ in atTop,
      (Nat.primeCounting cutoff : ℝ) ≤
        (Real.log 4 + 1) * cutoff / Real.log cutoff := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hChebyshevReal]
      with cutoff hCutoff
    simpa using hCutoff
  filter_upwards [hChebyshevNat, eventually_gt_atTop 0]
    with cutoff hBound hCutoff
  unfold primeCountingDensity
  rw [div_le_iff₀ (Nat.cast_pos.mpr hCutoff)]
  calc
    (Nat.primeCounting cutoff : ℝ) ≤
        (Real.log 4 + 1) * cutoff / Real.log cutoff := hBound
    _ = ((Real.log 4 + 1) * (Real.log cutoff)⁻¹) * cutoff := by
      field_simp

theorem tendsto_primeCountingDensity :
    Tendsto primeCountingDensity atTop (𝓝 0) := by
  have hLog : Tendsto (fun cutoff : ℕ => Real.log cutoff) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hUpper : Tendsto
      (fun cutoff : ℕ => (Real.log 4 + 1) * (Real.log cutoff)⁻¹)
      atTop (𝓝 0) := by
    simpa using hLog.inv_tendsto_atTop.const_mul (Real.log 4 + 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hUpper
    (Filter.Eventually.of_forall fun cutoff =>
      primeCountingDensity_nonnegative cutoff)
    eventually_primeCountingDensity_le_inv_log

theorem eventually_primeCounting_le_mul
    {coefficient : ℝ} (hCoefficient : 0 < coefficient) :
    ∀ᶠ cutoff : ℕ in atTop,
      (Nat.primeCounting cutoff : ℝ) ≤ coefficient * cutoff := by
  have hDensity : ∀ᶠ cutoff : ℕ in atTop,
      primeCountingDensity cutoff < coefficient :=
    (tendsto_order.mp tendsto_primeCountingDensity).2 coefficient hCoefficient
  filter_upwards [hDensity, eventually_gt_atTop 0] with cutoff hBound hCutoff
  have hCutoffReal : (0 : ℝ) < cutoff := Nat.cast_pos.mpr hCutoff
  rw [primeCountingDensity, div_lt_iff₀ hCutoffReal] at hBound
  exact hBound.le

end Submission.SievePrimeCountingDensity
