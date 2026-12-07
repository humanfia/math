import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.PositiveQuadratic

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous positive definite metric has a uniform quadratic lower bound near each
point. The bound is expressed in the original coordinate norm. -/
theorem exists_local_quadratic_lower_bound
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {q : E} (hg : ContinuousAt g q)
    (hpos : ∀ v : E, v ≠ 0 → 0 < g q v v) :
    ∃ c > 0, ∀ᶠ z in 𝓝 q, ∀ v : E, c * ‖v‖ ^ 2 ≤ g z v v := by
  obtain ⟨c, hc, hcoerce⟩ := positive_quadratic_coercive (g q) hpos
  refine ⟨c / 2, half_pos hc, ?_⟩
  have hnear : ∀ᶠ z in 𝓝 q, ‖g z - g q‖ < c / 2 := by
    have h := hg.eventually (Metric.ball_mem_nhds (g q) (half_pos hc))
    filter_upwards [h] with z hz
    exact (dist_eq_norm (g z) (g q)) ▸ hz
  filter_upwards [hnear] with z hz
  intro v
  have hn := (g z - g q).le_opNorm₂ v v
  change ‖g z v v - g q v v‖ ≤ ‖g z - g q‖ * ‖v‖ * ‖v‖ at hn
  rw [Real.norm_eq_abs] at hn
  have hm : ‖g z - g q‖ * ‖v‖ * ‖v‖ ≤ c / 2 * ‖v‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hz.le (sq_nonneg ‖v‖)]
  have hl := (abs_le.mp (hn.trans hm)).1
  have ha := hcoerce v
  linarith

/-- A local quadratic lower bound gives a positive lower bound on speed. -/
theorem exists_local_speed_lower_bound
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {q : E} (hg : ContinuousAt g q)
    (hpos : ∀ v : E, v ≠ 0 → 0 < g q v v) :
    ∃ c > 0, ∀ᶠ z in 𝓝 q, ∀ v : E, c * ‖v‖ ≤ Real.sqrt (g z v v) := by
  obtain ⟨c, hc, hnear⟩ := exists_local_quadratic_lower_bound hg hpos
  refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, ?_⟩
  filter_upwards [hnear] with z hz
  intro v
  have hnon : 0 ≤ g z v v := (mul_nonneg hc.le (sq_nonneg ‖v‖)).trans (hz v)
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hnon]
  exact hz v

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
