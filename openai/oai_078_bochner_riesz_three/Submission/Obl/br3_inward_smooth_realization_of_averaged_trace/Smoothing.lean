import Mathlib
import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.LocalCalculus

namespace Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

open MeasureTheory Set Filter Topology
open scoped Convolution ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]

/-- Global convolution with a normalized smooth compact kernel. -/
noncomputable def smooth (φ : ContDiffBump (0 : X)) (f : X → ℝ) : X → ℝ :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

theorem smooth_eq_integral (φ : ContDiffBump (0 : X)) (f : X → ℝ) (x : X) :
    smooth φ f x = ∫ y, φ.normed volume y * f (x - y) := by
  simp only [smooth, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem integrable_smooth_integrand (φ : ContDiffBump (0 : X))
    {f : X → ℝ} (hf : Continuous f) (x : X) :
    Integrable (fun y => φ.normed volume y * f (x - y)) := by
  have hc : Continuous (fun y => φ.normed volume y * f (x - y)) := by
    exact φ.continuous_normed.mul (hf.comp (continuous_const.sub continuous_id))
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right

theorem contDiff_smooth (φ : ContDiffBump (0 : X)) {f : X → ℝ}
    (hf : Continuous f) : ContDiff ℝ ∞ (smooth φ f) := by
  exact φ.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff_normed hf.locallyIntegrable

/-- A normalized positive convolution preserves finite increment bounds locally. -/
theorem smooth_increment_bounds (φ : ContDiffBump (0 : X)) {f : X → ℝ}
    (hf : Continuous f) {x v : X} {t M : ℝ}
    (hinc : ∀ y ∈ Metric.ball (0 : X) φ.rOut,
      0 ≤ f (x + t • v - y) - f (x - y) ∧
      f (x + t • v - y) - f (x - y) ≤ M * t) :
    0 ≤ smooth φ f (x + t • v) - smooth φ f x ∧
      smooth φ f (x + t • v) - smooth φ f x ≤ M * t := by
  have hi := (integrable_smooth_integrand φ hf (x + t • v)).sub
    (integrable_smooth_integrand φ hf x)
  have heq : smooth φ f (x + t • v) - smooth φ f x =
      ∫ y, φ.normed volume y * (f (x + t • v - y) - f (x - y)) := by
    rw [smooth_eq_integral, smooth_eq_integral,
      ← integral_sub (integrable_smooth_integrand φ hf _) (integrable_smooth_integrand φ hf _)]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [heq]
  constructor
  · apply integral_nonneg
    intro y
    by_cases hy : y ∈ Metric.ball (0 : X) φ.rOut
    · exact mul_nonneg (φ.nonneg_normed y) (hinc y hy).1
    · have hz : φ.normed volume y = 0 := by
        simpa only [← Function.notMem_support, φ.support_normed_eq] using hy
      simp [hz]
  · calc
      _ ≤ ∫ y, φ.normed volume y * (M * t) := by
        apply integral_mono
        · convert hi using 1
          funext y
          change φ.normed volume y * (f (x + t • v - y) - f (x - y)) =
            φ.normed volume y * f (x + t • v - y) - φ.normed volume y * f (x - y)
          ring
        · exact φ.integrable_normed.mul_const _
        · intro y
          by_cases hy : y ∈ Metric.ball (0 : X) φ.rOut
          · exact mul_le_mul_of_nonneg_left (hinc y hy).2 (φ.nonneg_normed y)
          · have hz : φ.normed volume y = 0 := by
              simpa only [← Function.notMem_support, φ.support_normed_eq] using hy
            simp [hz]
      _ = M * t := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- A positive convolution preserves a nonpositive rectangular finite difference locally. -/
theorem smooth_rectangle_nonpos (φ : ContDiffBump (0 : X)) {f : X → ℝ}
    (hf : Continuous f) {x v w : X} {t s : ℝ}
    (hrect : ∀ y ∈ Metric.ball (0 : X) φ.rOut,
      f (x + t • v + s • w - y) - f (x + t • v - y) -
        f (x + s • w - y) + f (x - y) ≤ 0) :
    smooth φ f (x + t • v + s • w) - smooth φ f (x + t • v) -
      smooth φ f (x + s • w) + smooth φ f x ≤ 0 := by
  have hi₁ := integrable_smooth_integrand φ hf (x + t • v + s • w)
  have hi₂ := integrable_smooth_integrand φ hf (x + t • v)
  have hi₃ := integrable_smooth_integrand φ hf (x + s • w)
  have hi₄ := integrable_smooth_integrand φ hf x
  simp only [smooth_eq_integral]
  have hi₁₂ : Integrable (fun y => φ.normed volume y * f (x + t • v + s • w - y) -
      φ.normed volume y * f (x + t • v - y)) := by exact hi₁.sub hi₂
  have hi₁₂₃ : Integrable (fun y => φ.normed volume y * f (x + t • v + s • w - y) -
      φ.normed volume y * f (x + t • v - y) - φ.normed volume y * f (x + s • w - y)) := by
    exact hi₁₂.sub hi₃
  rw [← integral_sub hi₁ hi₂, ← integral_sub hi₁₂ hi₃, ← integral_add hi₁₂₃ hi₄]
  apply integral_nonpos
  intro y
  change φ.normed volume y * f (x + t • v + s • w - y) -
    φ.normed volume y * f (x + t • v - y) - φ.normed volume y * f (x + s • w - y) +
    φ.normed volume y * f (x - y) ≤ 0
  have heq : φ.normed volume y * f (x + t • v + s • w - y) -
      φ.normed volume y * f (x + t • v - y) -
      φ.normed volume y * f (x + s • w - y) + φ.normed volume y * f (x - y) =
      φ.normed volume y * (f (x + t • v + s • w - y) -
        f (x + t • v - y) - f (x + s • w - y) + f (x - y)) := by ring
  rw [heq]
  by_cases hy : y ∈ Metric.ball (0 : X) φ.rOut
  · exact mul_nonpos_of_nonneg_of_nonpos (φ.nonneg_normed y) (hrect y hy)
  · have hz : φ.normed volume y = 0 := by
      simpa only [← Function.notMem_support, φ.support_normed_eq] using hy
    simp [hz]

/-- The normalized smoothing has the uniform Lipschitz approximation bound. -/
theorem dist_smooth_le (φ : ContDiffBump (0 : X)) {f : X → ℝ}
    {K : NNReal} (hf : LipschitzWith K f) (x : X) :
    dist (smooth φ f x) (f x) ≤ K * φ.rOut := by
  apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  intro y hy
  exact (hf.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le K.coe_nonneg)

/-- Coordinate and mixed-Hessian signs of a smoothing at any point with kernel clearance. -/
theorem smooth_coordinate_signs {m : ℕ}
    (φ : ContDiffBump (0 : Fin m → ℝ)) {f : (Fin m → ℝ) → ℝ}
    (hf : Continuous f) {D : Set (Fin m → ℝ)} {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j)
    (hinc : ∀ (z : Fin m → ℝ) (j : Fin m) (t : ℝ), z ∈ D → 0 ≤ t →
      z + t • Pi.single j 1 ∈ D →
      0 ≤ f (z + t • Pi.single j 1) - f z ∧
      f (z + t • Pi.single j 1) - f z ≤ d j * t)
    (hrect : ∀ (z : Fin m → ℝ) (j k : Fin m) (t s : ℝ), j ≠ k →
      0 ≤ t → 0 ≤ s → z ∈ D → z + t • Pi.single j 1 ∈ D →
      z + s • Pi.single k 1 ∈ D → z + t • Pi.single j 1 + s • Pi.single k 1 ∈ D →
      f (z + t • Pi.single j 1 + s • Pi.single k 1) - f (z + t • Pi.single j 1) -
        f (z + s • Pi.single k 1) + f z ≤ 0)
    {x : Fin m → ℝ} (hball : Metric.ball x (2 * φ.rOut) ⊆ D) :
    (∀ j, 0 ≤ fderiv ℝ (smooth φ f) x (Pi.single j 1) ∧
      fderiv ℝ (smooth φ f) x (Pi.single j 1) ≤ d j) ∧
    (∀ j k : Fin m, j ≠ k →
      fderiv ℝ (fun z => fderiv ℝ (smooth φ f) z (Pi.single j 1)) x (Pi.single k 1) ≤ 0) := by
  let U := Metric.ball x φ.rOut
  have hx : x ∈ interior U := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self φ.rOut_pos
  have hshift : ∀ z ∈ U, ∀ y ∈ Metric.ball (0 : Fin m → ℝ) φ.rOut,
      z - y ∈ D := by
    intro z hz y hy
    apply hball
    apply Metric.mem_ball.mpr
    have hz' : ‖z - x‖ < φ.rOut := Metric.mem_ball.mp hz
    have hy' : ‖y‖ < φ.rOut := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    calc
      dist (z - y) x = ‖(z - x) - y‖ := by rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖z - x‖ + ‖y‖ := norm_sub_le _ _
      _ < 2 * φ.rOut := by linarith
  have hinc' (j : Fin m) : ∀ z : Fin m → ℝ, ∀ t : ℝ, z ∈ U → 0 ≤ t →
      z + t • Pi.single j 1 ∈ U →
      0 ≤ smooth φ f (z + t • Pi.single j 1) - smooth φ f z ∧
      smooth φ f (z + t • Pi.single j 1) - smooth φ f z ≤ d j * t := by
    intro z t hz ht hzt
    apply smooth_increment_bounds φ hf
    intro y hy
    simpa only [sub_add_eq_add_sub] using
      hinc (z - y) j t (hshift z hz y hy) ht
        (by simpa only [sub_add_eq_add_sub] using hshift _ hzt y hy)
  have hrect' (j k : Fin m) (hjk : j ≠ k) :
      ∀ z : Fin m → ℝ, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → z ∈ U →
      z + t • Pi.single j 1 ∈ U → z + s • Pi.single k 1 ∈ U →
      z + t • Pi.single j 1 + s • Pi.single k 1 ∈ U →
      smooth φ f (z + t • Pi.single j 1 + s • Pi.single k 1) -
        smooth φ f (z + t • Pi.single j 1) - smooth φ f (z + s • Pi.single k 1) +
        smooth φ f z ≤ 0 := by
    intro z t s ht hs hz hzt hzs hzts
    apply smooth_rectangle_nonpos φ hf
    intro y hy
    simpa only [sub_add_eq_add_sub] using
      hrect (z - y) j k t s hjk ht hs (hshift z hz y hy)
        (by simpa only [sub_add_eq_add_sub] using hshift _ hzt y hy)
        (by simpa only [sub_add_eq_add_sub] using hshift _ hzs y hy)
        (by simpa only [sub_add_eq_add_sub] using hshift _ hzts y hy)
  constructor
  · intro j
    exact fderiv_bounds_of_increments hx (hd j) (hinc' j)
  · intro j k hjk
    apply mixed_fderiv_nonpos_of_rectangles hx
      (contDiff_smooth φ hf |>.differentiable (by simp) |>.differentiableOn)
      (hrect := hrect' j k hjk)
    have hc : ContDiff ℝ 1 (fun z => fderiv ℝ (smooth φ f) z (Pi.single j 1)) :=
      ((contDiff_smooth φ hf).fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
    exact hc.differentiable (by norm_num) |>.differentiableAt

end Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
