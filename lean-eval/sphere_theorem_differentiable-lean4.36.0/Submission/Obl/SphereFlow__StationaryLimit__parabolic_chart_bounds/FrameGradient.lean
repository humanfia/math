import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.GradientDrift
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.SpatialFrame
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.BallDrift
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameErrorBounds
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.GradientNorm

/-! The local uniform first derivative estimate for the frame equation. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

set_option maxHeartbeats 800000 in
theorem frame_gradient_bound {Ω : Set R2} (hΩ : IsOpen Ω)
    (X Y Z : R2 → R2) (K : R2 → ℝ)
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hZ : ContDiffOn ℝ ∞ Z Ω) (hK : ContDiffOn ℝ ∞ K Ω)
    (hlin : ∀ z ∈ Ω, LinearIndependent ℝ ![X z, Y z])
    (k : ℝ) (f : ℝ → R2 → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => f p.1 p.2) (Ioi (0 : ℝ) ×ˢ Ω))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hbound : ∀ t > 0, ∀ z ∈ Ω, |f t z| ≤ C₀)
    (hflow : ∀ t > 0, ∀ z ∈ Ω,
      deriv (fun s => f s z) t = k + Real.exp (-2 * f t z) * (frameL X Y Z (f t) z - K z)) :
    ∀ z₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.closedBall z₀ r ⊆ Ω ∧
      ∃ B : ℝ, ∀ t : ℝ, 1 / 2 ≤ t → ∀ z ∈ Metric.ball z₀ r, ‖fderiv ℝ (f t) z‖ ≤ B := by
  intro z₀ hz₀
  obtain ⟨R, hR, hRΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz₀)
  let V := Metric.ball z₀ R
  let S := Ioi (0 : ℝ) ×ˢ V
  let F : ℝ × R2 → ℝ := fun p => f p.1 p.2
  let u : ℝ → R2 → ℝ := fun t z =>
    weightedFrameQ (C₀ + 1) (spatialField X) (spatialField Y) F (t, z)
  let p₀ := Real.exp (-2 * C₀) / (2 * C₀ + 1)
  have hp₀ : 0 < p₀ := by dsimp [p₀]; positivity
  have hV : IsOpen V := Metric.isOpen_ball
  have hVΩ : V ⊆ Ω := Metric.ball_subset_closedBall.trans hRΩ
  have hS : IsOpen S := isOpen_Ioi.prod hV
  have hFV : ContDiffOn ℝ ∞ F S := hf.mono (prod_mono Subset.rfl hVΩ)
  have hXV := hX.mono hVΩ
  have hYV := hY.mono hVΩ
  have hZV := hZ.mono hVΩ
  have hXs := contDiffOn_spatialField (U := Ioi (0 : ℝ)) hXV
  have hYs := contDiffOn_spatialField (U := Ioi (0 : ℝ)) hYV
  have hZs := contDiffOn_spatialField (U := Ioi (0 : ℝ)) hZV
  have hKs : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => K p.2) (Ioi (0 : ℝ) ×ˢ Ω) :=
    hK.comp contDiffOn_snd (fun _ hp => hp.2)
  have hgap : ∀ p ∈ S, F p < C₀ + 1 := by
    intro p hp
    have h := (abs_le.mp (hbound p.1 hp.1 p.2 (hVΩ hp.2))).2
    dsimp [F]
    linarith
  have hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) S :=
    (contDiffOn_bernsteinWeight_comp hFV hgap).mul (contDiffOn_frameQ hS hXs hYs hFV)
  have hft (t : ℝ) (ht : 0 < t) : ContDiffOn ℝ ∞ (f t) Ω := by
    exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => show (t, y) ∈ Ioi (0 : ℝ) ×ˢ Ω from ⟨ht, hy⟩)
  obtain ⟨Ce, hCe, herrors⟩ := compact_frame_error_bounds hΩ (isCompact_closedBall z₀ R) hRΩ
    X Y Z K hX hY hZ hK hlin
  have hflowS : ∀ p ∈ S, fieldD timeField F p = k + Real.exp (-2 * F p) *
      (frameL (spatialField X) (spatialField Y) (spatialField Z) F p - K p.2) := by
    rintro ⟨t, z⟩ hp
    have hzΩ := hVΩ hp.2
    rw [fieldD_time_eq_deriv ((hFV.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)),
      spatial_frameL_eq isOpen_Ioi hΩ hf hX hY hp.1 hzΩ]
    exact hflow t hp.1 z hzΩ
  have hTX : ∀ p ∈ S, fieldD timeField (fieldD (spatialField X) F) p =
      fieldD (spatialField X) (fieldD timeField F) p := by
    intro p hp
    exact fieldD_time_spatial_comm
      ((hX.contDiffAt (hΩ.mem_nhds (hVΩ hp.2))).differentiableAt (by simp))
      (hFV.contDiffAt (hS.mem_nhds hp))
  have hTY : ∀ p ∈ S, fieldD timeField (fieldD (spatialField Y) F) p =
      fieldD (spatialField Y) (fieldD timeField F) p := by
    intro p hp
    exact fieldD_time_spatial_comm
      ((hY.contDiffAt (hΩ.mem_nhds (hVΩ hp.2))).differentiableAt (by simp))
      (hFV.contDiffAt (hS.mem_nhds hp))
  obtain ⟨C, d, D, hC, hd, hD, hineq⟩ := conformal_gradient_drift_bound hS timeField
    hXs hYs hZs hFV (hKs.mono (prod_mono Subset.rfl hVΩ)) k hC₀ hCe
    (fun p hp => hbound p.1 hp.1 p.2 (hVΩ hp.2)) hflowS hTX hTY (by
      rintro ⟨t, z⟩ hp
      have hzΩ := hVΩ hp.2
      dsimp only [F]
      simp only [spatial_commutator_eq isOpen_Ioi hΩ hf hX hY hZ hX hp.1 hzΩ,
        spatial_commutator_eq isOpen_Ioi hΩ hf hX hY hZ hY hp.1 hzΩ,
        spatial_frameH_eq isOpen_Ioi hΩ hf hX hY hp.1 hzΩ,
        spatial_frameQ_eq isOpen_Ioi hΩ hf X Y hp.1 hzΩ,
        spatial_fieldD_eq isOpen_Ioi hΩ hf Z hp.1 hzΩ,
        spatial_fieldD_eq isOpen_Ioi hΩ hKs X hp.1 hzΩ,
        spatial_fieldD_eq isOpen_Ioi hΩ hKs Y hp.1 hzΩ]
      exact herrors (f t) (hft t hp.1) z (Metric.ball_subset_closedBall hp.2))
  have hueq (t : ℝ) (ht : 0 < t) (z : R2) (hz : z ∈ V) :
      u t z = bernsteinWeight (C₀ + 1) (f t z) * frameQ X Y (f t) z := by
    dsimp only [u, weightedFrameQ]
    rw [spatial_frameQ_eq isOpen_Ioi hΩ hf X Y ht (hVΩ hz)]
  have hhalfV : Metric.closedBall z₀ (R / 2) ⊆ V := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨B, hB⟩ := ball_logistic_drift_bound (e := fun t z => Real.exp (-2 * f t z))
    (u := u) (f := f) hV
    (show 0 < R / 4 by positivity) (show R / 4 < R / 2 by linarith) hhalfV hXV hYV hZV
    hC hd hD (Real.exp_pos (2 * C₀)).le (inv_nonneg.mpr hp₀.le)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num) hu
    (fun t ht z hz => by
      rw [hueq t ht z (hhalfV hz)]
      exact mul_nonneg (bernsteinWeight_pos (hgap (t, z) ⟨ht, hhalfV hz⟩)).le
        (by dsimp [frameQ]; positivity))
    (fun t ht z hz => ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by
      have h := (abs_le.mp (hbound t ht z (hVΩ (hhalfV hz)))).1
      linarith)⟩)
    (fun t ht z hz => by
      change frameG X Y (f t) (f t) z ≤ p₀⁻¹ * u t z
      rw [hueq t ht z (hhalfV hz), inv_mul_eq_div]
      apply (le_div_iff₀ hp₀).mpr
      have hp := (bernsteinWeight_bounds hC₀ (hbound t ht z (hVΩ (hhalfV hz)))).1
      have hq : 0 ≤ frameQ X Y (f t) z := by dsimp [frameQ]; positivity
      have h := mul_le_mul_of_nonneg_right hp hq
      convert! h using 1 <;> dsimp [frameG, frameQ, p₀] <;> ring)
    (fun t ht z hz => by
      have h := hineq (t, z) ⟨ht, hhalfV hz⟩
      rw [fieldD_time_eq_deriv (p := (t, z)) ((hu.contDiffAt (hS.mem_nhds
          (show (t, z) ∈ S from ⟨ht, hhalfV hz⟩))).differentiableAt (by simp)),
        spatial_frameL_eq isOpen_Ioi hV hu hXV hYV ht (hhalfV hz),
        spatial_frameG_eq isOpen_Ioi hV hFV hu X Y ht (hhalfV hz)] at h
      exact h)
  obtain ⟨μ, hμ, hell⟩ := compact_frame_ellipticity (isCompact_closedBall z₀ R)
    (hX.continuousOn.mono hRΩ) (hY.continuousOn.mono hRΩ) (fun z hz => hlin z (hRΩ hz))
  refine ⟨R / 4, by positivity,
    (Metric.closedBall_subset_closedBall (by linarith)).trans hRΩ,
    Real.sqrt (2 * max 0 B / (μ * p₀)), ?_⟩
  intro t ht z hz
  have ht0 : 0 < t := by linarith
  have hzsmall := Metric.ball_subset_closedBall hz
  have hzR : z ∈ Metric.closedBall z₀ R := Metric.closedBall_subset_closedBall (by linarith) hzsmall
  have hzV : z ∈ V := Metric.ball_subset_ball (by linarith) hz
  have huB := hB t (by simpa only [zero_add] using ht) z hzsmall
  have hq : 0 ≤ frameQ X Y (f t) z := by dsimp [frameQ]; positivity
  have hpq := mul_le_mul_of_nonneg_right
    (bernsteinWeight_bounds hC₀ (hbound t ht0 z (hRΩ hzR))).1 hq
  rw [hueq t ht0 z hzV] at huB
  have hn := elliptic_frame_gradient_bound ((hft t ht0).contDiffAt (hΩ.mem_nhds (hRΩ hzR)))
    X Y hμ.le (hell z hzR)
  have hn' := mul_le_mul_of_nonneg_left hn hp₀.le
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (mul_pos hμ hp₀)).mpr
  change _ ≤ 2 * max 0 B
  nlinarith only [hn', hpq, huB, le_max_right (0 : ℝ) B]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
