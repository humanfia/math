import Submission.Obl.hs304_exponential_local_homeomorph.Basic

namespace Submission.Obl.hs304_exponential_local_homeomorph

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A speed bound on a whole one-parameter subgroup bounds its coordinate in any radial chart. -/
theorem parameter_bound_of_speed {l : GroupNorm G} {γ : E → ℝ → G}
    (hγ : CurveData γ) {a r L : ℝ} (hr : 0 < r)
    (hrad : ∀ v : E, ‖v‖ < r → a * ‖v‖ ≤ l (γ v 1))
    (v : E) (hspeed : ∀ t : ℝ, 0 < t → l (γ v t) ≤ L * t) :
    a * ‖v‖ ≤ L := by
  let t := r / (2 * (‖v‖ + 1))
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  have ht : 0 < t := div_pos hr hden
  have hmul : t * (2 * (‖v‖ + 1)) = r := div_mul_cancel₀ r hden.ne'
  have hnorm : ‖t • v‖ = t * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hsmall : ‖t • v‖ < r := by
    rw [hnorm]
    nlinarith [norm_nonneg v]
  have hb := hrad (t • v) hsmall
  rw [hnorm, hγ.smul_time, mul_one] at hb
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    t * (a * ‖v‖) = a * (t * ‖v‖) := by ring
    _ ≤ L * t := hb.trans (hspeed t ht)
    _ = t * L := by ring

end Submission.Obl.hs304_exponential_local_homeomorph
