import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- A positive definite continuous quadratic form in finite dimension uniformly controls
the original norm. -/
theorem positive_quadratic_coercive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : E, c * ‖v‖ ^ 2 ≤ B v v := by
  classical
  by_cases hE : Subsingleton E
  · letI := hE
    exact ⟨1, zero_lt_one, fun v => by simp [Subsingleton.elim v 0]⟩
  · haveI : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hunit {v : E} (hv : v ≠ 0) : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hs : IsCompact {v : E | ‖v‖ = 1} := by
      simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
    have hB : Continuous (fun v : E => B v v) := B.continuous.clm_apply continuous_id
    obtain ⟨w, hw, hmin⟩ := hs.exists_isMinOn ⟨(‖v₀‖⁻¹ : ℝ) • v₀, hunit hv₀⟩ hB.continuousOn
    have hwne : w ≠ 0 := by intro h; simpa [h] using hw
    refine ⟨B w w, hpos w hwne, ?_⟩
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hm := hmin (show (‖v‖⁻¹ : ℝ) • v ∈ {v : E | ‖v‖ = 1} from hunit hv)
      have hscale : B ((‖v‖⁻¹ : ℝ) • v) ((‖v‖⁻¹ : ℝ) • v) = ‖v‖⁻¹ ^ 2 * B v v := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      change B w w ≤ B ((‖v‖⁻¹ : ℝ) • v) ((‖v‖⁻¹ : ℝ) • v) at hm
      rw [hscale] at hm
      have hmul := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖v‖)
      convert hmul using 1
      field_simp [norm_ne_zero_iff.mpr hv]

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
