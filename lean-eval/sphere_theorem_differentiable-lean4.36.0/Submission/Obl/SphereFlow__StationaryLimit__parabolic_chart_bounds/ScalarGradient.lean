import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameGradient
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.GradientReduction

/-! The first derivative estimate for the scalar coordinate equation. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

theorem fieldD_twice_eq_hessian {X : R2 → R2} {f : R2 → ℝ} {z : R2}
    (hX : DifferentiableAt ℝ X z) (hf : ContDiffAt ℝ ∞ f z) :
    fieldD X (fieldD X f) z = fderiv ℝ (fderiv ℝ f) z (X z) (X z) +
      fderiv ℝ f z (fderiv ℝ X z (X z)) := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ f y (X y)) z (X z) = _
  rw [fderiv_clm_apply hd hX]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

/-- Bounded solutions of the scalar coordinate equation have locally uniform
first derivatives after a positive waiting time. -/
theorem scalarGradientEstimate_R2 : ScalarGradientEstimate R2 := by
  intro _ Ω hΩ X Y b K hX hY hb hK hlin k f hf hbound hflow
  let Z : R2 → R2 := fun z => b z - fderiv ℝ X z (X z) - fderiv ℝ Y z (Y z)
  have hZ : ContDiffOn ℝ ∞ Z Ω := by
    intro z hz
    have hx := hX.contDiffAt (hΩ.mem_nhds hz)
    have hy := hY.contDiffAt (hΩ.mem_nhds hz)
    exact (((hb.contDiffAt (hΩ.mem_nhds hz)).sub
      ((hx.fderiv_right (m := ∞) (by simp)).clm_apply hx)).sub
      ((hy.fderiv_right (m := ∞) (by simp)).clm_apply hy)).contDiffWithinAt
  obtain ⟨C₀, hC₀⟩ := hbound
  refine frame_gradient_bound hΩ X Y Z K hX hY hZ hK hlin k f hf
    (le_max_left 0 C₀) (fun t ht z hz => (hC₀ t ht z hz).trans (le_max_right 0 C₀)) ?_
  intro t ht z hz
  have hft : ContDiffOn ℝ ∞ (f t) Ω := hf.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y hy => show (t, y) ∈ Ioi (0 : ℝ) ×ˢ Ω from ⟨ht, hy⟩)
  have hfeq : frameL X Y Z (f t) z =
      fderiv ℝ (fderiv ℝ (f t)) z (X z) (X z) +
      fderiv ℝ (fderiv ℝ (f t)) z (Y z) (Y z) + fderiv ℝ (f t) z (b z) := by
    unfold frameL
    rw [fieldD_twice_eq_hessian ((hX.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
      (hft.contDiffAt (hΩ.mem_nhds hz)),
      fieldD_twice_eq_hessian ((hY.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
      (hft.contDiffAt (hΩ.mem_nhds hz))]
    simp only [fieldD, Z, map_sub]
    ring
  rw [hfeq]
  exact hflow t ht z hz

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
