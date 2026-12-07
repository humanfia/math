import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set MeasureTheory Filter
open scoped Topology

/-- A competitor whose length is at least the parameter interval has energy at
least the parameter interval. This follows by integrating `(v - 1)² ≥ 0`. -/
theorem interval_length_le_energy {v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : IntervalIntegrable v volume a b)
    (hv2 : IntervalIntegrable (fun t => v t ^ 2) volume a b)
    (hlen : b - a ≤ ∫ t in a..b, v t) :
    b - a ≤ ∫ t in a..b, v t ^ 2 := by
  have hlin : IntervalIntegrable (fun t => 2 * v t - 1) volume a b :=
    (hv.const_mul 2).sub intervalIntegrable_const
  have hi := intervalIntegral.integral_mono_on hab hlin hv2
    (fun t _ => by nlinarith [sq_nonneg (v t - 1)])
  rw [intervalIntegral.integral_sub (hv.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul, mul_one] at hi
  linarith

/-- The second derivative at a continuous local minimum is nonnegative, also
with Mathlib's totalized derivative. -/
theorem second_deriv_nonneg_at_local_min {f : ℝ → ℝ} {a : ℝ}
    (hmin : IsLocalMin f a) (hc : ContinuousAt f a) : 0 ≤ deriv (deriv f) a := by
  by_contra hn
  have hn' : deriv (deriv f) a < 0 := lt_of_not_ge hn
  have hmax := isLocalMax_of_deriv_deriv_neg hn' hmin.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] (fun _ => f a) := by
    filter_upwards [hmin, hmax] with x hx hx'
    exact le_antisymm hx' hx
  have hz : deriv (deriv f) a = 0 := by simpa using he.deriv.deriv_eq
  linarith

/-- Length minimality makes the energy of a unit-speed curve a local minimum
under any integrable variation with the same endpoint constraint. -/
theorem energy_local_min_of_length_min {L : ℝ} (hL : 0 ≤ L)
    {v : ℝ → ℝ → ℝ} {E : ℝ → ℝ} (hE0 : E 0 = L)
    (hvar : ∀ᶠ ε in 𝓝 (0 : ℝ),
      IntervalIntegrable (v ε) volume 0 L ∧
      IntervalIntegrable (fun t => v ε t ^ 2) volume 0 L ∧
      L ≤ ∫ t in 0..L, v ε t ∧ E ε = ∫ t in 0..L, v ε t ^ 2) :
    IsLocalMin E 0 := by
  filter_upwards [hvar] with ε hε
  rw [hE0, hε.2.2.2]
  simpa only [sub_zero] using interval_length_le_energy hL hε.1 hε.2.1
    (by simpa only [sub_zero] using hε.2.2.1)

/-- The scalar nonnegativity step after a geometric second-variation formula. -/
theorem index_nonneg_of_length_min {L J : ℝ} (hL : 0 ≤ L)
    {v : ℝ → ℝ → ℝ} {E : ℝ → ℝ} (hE0 : E 0 = L) (hc : ContinuousAt E 0)
    (hvar : ∀ᶠ ε in 𝓝 (0 : ℝ),
      IntervalIntegrable (v ε) volume 0 L ∧
      IntervalIntegrable (fun t => v ε t ^ 2) volume 0 L ∧
      L ≤ ∫ t in 0..L, v ε t ∧ E ε = ∫ t in 0..L, v ε t ^ 2)
    (hsecond : deriv (deriv E) 0 = 2 * J) : 0 ≤ J := by
  have h := second_deriv_nonneg_at_local_min (energy_local_min_of_length_min hL hE0 hvar) hc
  rw [hsecond] at h
  linarith

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
