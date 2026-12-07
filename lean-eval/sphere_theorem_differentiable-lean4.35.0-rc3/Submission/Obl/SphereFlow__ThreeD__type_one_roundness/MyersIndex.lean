import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set MeasureTheory
open scoped ContDiff

/-- The sine test in the index form gives the sharp Myers length comparison.
The geometric second-variation argument supplies `hindex`. -/
theorem myers_length_of_index_nonneg {k L : ℝ} (hL : 0 ≤ L)
    (hindex : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ 0 = 0 → φ L = 0 →
      0 ≤ ∫ t in 0..L, deriv φ t ^ 2 - k * φ t ^ 2) :
    k * L ^ 2 ≤ Real.pi ^ 2 := by
  rcases hL.eq_or_lt with rfl | hL
  · simpa using sq_nonneg Real.pi
  let a : ℝ := Real.pi / L
  have ha : 0 < a := div_pos Real.pi_pos hL
  have haL : a * L = Real.pi := div_mul_cancel₀ _ hL.ne'
  let φ : ℝ → ℝ := fun t => Real.sin (a * t)
  have hφ : ContDiff ℝ ∞ φ := by dsimp [φ]; fun_prop
  have hd : ∀ t, deriv φ t = a * Real.cos (a * t) := by
    intro t
    have h := ((hasDerivAt_id t).const_mul a).sin
    simpa only [φ, id_eq, mul_one, mul_comm] using h.deriv
  have hsin : (∫ t in 0..L, Real.sin (a * t) ^ 2) = L / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) ha.ne',
      mul_zero, haL, integral_sin_sq]
    simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi, zero_mul,
      sub_zero, zero_add, smul_eq_mul]
    dsimp [a]
    field_simp
  have hcos : (∫ t in 0..L, Real.cos (a * t) ^ 2) = L / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t ^ 2) ha.ne',
      mul_zero, haL, integral_cos_sq]
    simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi, mul_zero,
      sub_zero, zero_add, smul_eq_mul]
    dsimp [a]
    field_simp
  have hn := hindex φ hφ (by simp [φ]) (by simp [φ, haL])
  simp_rw [hd, mul_pow] at hn
  have hc : Continuous (fun t : ℝ => a ^ 2 * Real.cos (a * t) ^ 2) := by fun_prop
  have hs : Continuous (fun t : ℝ => k * φ t ^ 2) := by dsimp [φ]; fun_prop
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos] at hn
  change 0 ≤ a ^ 2 * (L / 2) - k * (∫ t in 0..L, Real.sin (a * t) ^ 2) at hn
  rw [hsin] at hn
  have hk : k ≤ a ^ 2 := by nlinarith
  calc
    k * L ^ 2 ≤ a ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg L)
    _ = (a * L) ^ 2 := (mul_pow a L 2).symm
    _ = Real.pi ^ 2 := by rw [haL]


/-- A continuous curvature coefficient bounded below by `k` gives the same
comparison when its index form is nonnegative. -/
theorem myers_length_of_variable_index_nonneg {k L : ℝ} {K : ℝ → ℝ}
    (hL : 0 ≤ L) (hK : ContinuousOn K (Icc 0 L))
    (hlower : ∀ t ∈ Icc (0 : ℝ) L, k ≤ K t)
    (hindex : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ 0 = 0 → φ L = 0 →
      0 ≤ ∫ t in 0..L, deriv φ t ^ 2 - K t * φ t ^ 2) :
    k * L ^ 2 ≤ Real.pi ^ 2 := by
  apply myers_length_of_index_nonneg hL
  intro φ hφ hφ0 hφL
  have hd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hi₁ : IntervalIntegrable (fun t => deriv φ t ^ 2 - K t * φ t ^ 2) volume 0 L :=
    ((hd.pow 2).continuousOn.sub (hK.mul (hφ.continuous.pow 2).continuousOn)).intervalIntegrable_of_Icc hL
  have hi₂ : IntervalIntegrable (fun t => deriv φ t ^ 2 - k * φ t ^ 2) volume 0 L :=
    ((hd.pow 2).sub (continuous_const.mul (hφ.continuous.pow 2))).intervalIntegrable 0 L
  apply (hindex φ hφ hφ0 hφL).trans
  apply intervalIntegral.integral_mono_on hL hi₁ hi₂
  intro t ht
  have := mul_le_mul_of_nonneg_right (hlower t ht) (sq_nonneg (φ t))
  linarith

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
