import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.LocalLogistic

/-! Critical-point calculations for the full frame operator. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

theorem fieldD_twice_at_critical {X : R2 → R2} {f : R2 → ℝ} {z : R2}
    (hX : DifferentiableAt ℝ X z) (hf : ContDiffAt ℝ ∞ f z)
    (hcrit : fderiv ℝ f z = 0) :
    fieldD X (fieldD X f) z = fderiv ℝ (fderiv ℝ f) z (X z) (X z) := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ f y (X y)) z (X z) = _
  rw [fderiv_clm_apply hd hX, hcrit]
  simp

theorem frameL_nonpos_at_max {Ω : Set R2} (hΩ : IsOpen Ω) {X Y Z : R2 → R2}
    {f : R2 → ℝ} (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω) (hm : IsLocalMax f z) :
    frameL X Y Z f z ≤ 0 := by
  have hf' := hf.contDiffAt (hΩ.mem_nhds hz)
  have hc := hm.fderiv_eq_zero
  have hx := pd_pd_self_nonpos hΩ hf hz hm (X z)
  have hy := pd_pd_self_nonpos hΩ hf hz hm (Y z)
  rw [pd_pd_eq_fderiv hf'] at hx hy
  unfold frameL
  rw [fieldD_twice_at_critical ((hX.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)) hf' hc,
    fieldD_twice_at_critical ((hY.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)) hf' hc]
  have hz0 : fieldD Z f z = 0 := by simp [fieldD, hc]
  rw [hz0]
  linarith

theorem frame_cutoff_at_critical {Ω : Set R2} (hΩ : IsOpen Ω) {X Y Z : R2 → R2}
    {η f : R2 → ℝ} (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hη : ContDiffOn ℝ ∞ η Ω) (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω)
    (hcrit : fderiv ℝ (fun y => η y * f y) z = 0) :
    η z * frameL X Y Z (fun y => η y * f y) z = η z ^ 2 * frameL X Y Z f z +
      η z * f z * frameL X Y Z η z - 2 * f z * frameG X Y η η z := by
  have hηd := (hη.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hfd := (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hD (W : R2 → R2) : η z * fieldD W f z = -f z * fieldD W η z := by
    have h := fieldD_mul W hηd hfd
    have h0 : fieldD W (fun y => η y * f y) z = 0 := by simp [fieldD, hcrit]
    rw [h0] at h
    linarith only [h]
  have hG : η z * frameG X Y η f z = -f z * frameG X Y η η z := by
    dsimp only [frameG]
    nlinarith only [congrArg (fun a : ℝ => fieldD X η z * a) (hD X),
      congrArg (fun a : ℝ => fieldD Y η z * a) (hD Y)]
  rw [frameL_mul hΩ hX hY hη hf hz]
  nlinarith only [hG]

theorem frameG_cauchy (X Y : R2 → R2) (f g : R2 → ℝ) (z : R2) :
    frameG X Y f g z ^ 2 ≤ frameG X Y f f z * frameG X Y g g z := by
  dsimp only [frameG]
  nlinarith only [sq_nonneg (fieldD X f z * fieldD Y g z - fieldD Y f z * fieldD X g z)]

theorem frameG_cutoff_flux {X Y : R2 → R2} {η f u : R2 → ℝ} {z : R2}
    (hη : DifferentiableAt ℝ η z) (hu : DifferentiableAt ℝ u z)
    (hcrit : fderiv ℝ (fun y => η y * u y) z = 0) :
    η z * frameG X Y f u z = -u z * frameG X Y f η z := by
  have hD (W : R2 → R2) : η z * fieldD W u z = -u z * fieldD W η z := by
    have h := fieldD_mul W hη hu
    have h0 : fieldD W (fun y => η y * u y) z = 0 := by simp [fieldD, hcrit]
    rw [h0] at h
    linarith only [h]
  dsimp only [frameG]
  nlinarith only [congrArg (fun a : ℝ => fieldD X f z * a) (hD X),
    congrArg (fun a : ℝ => fieldD Y f z * a) (hD Y)]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
