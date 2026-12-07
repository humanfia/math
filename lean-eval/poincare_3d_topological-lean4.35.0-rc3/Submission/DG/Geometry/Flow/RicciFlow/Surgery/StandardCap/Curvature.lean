-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/ProfileEstimates.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/Curvature.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.Profile
import Submission.DG.Geometry.Metric.RadialCurvature
import Submission.DG.Geometry.Curvature.Nonnegative
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.TipCurvature

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/ProfileEstimates.lean ======
section


noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

private theorem sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := by positivity

private theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)

private theorem sin_angle_pos {r : ℝ} (hr : 0 < r) : 0 < Real.sin (angle r) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_pos hr)
    ((angle_le_pi_div_two r).trans_lt (half_lt_self Real.pi_pos))

theorem neg_deriv_deriv_warpingFunction_div_eq_angle {r : ℝ} (hr : 0 < r) :
    -deriv (deriv warpingFunction) r / warpingFunction r =
      (deriv angle r) ^ 2 -
        Real.cot (angle r) * deriv (deriv angle) r := by
  rw [deriv_deriv_warpingFunction, warpingFunction, Real.cot_eq_cos_div_sin]
  have hsin := (sin_angle_pos hr).ne'
  field_simp [sqrt_two_ne_zero]
  ring

theorem one_sub_deriv_warpingFunction_sq_div_eq_angle (r : ℝ) :
    (1 - (deriv warpingFunction r) ^ 2) / (warpingFunction r) ^ 2 =
      (1 - 2 * (Real.cos (angle r)) ^ 2 * (deriv angle r) ^ 2) /
        (2 * (Real.sin (angle r)) ^ 2) := by
  rw [deriv_warpingFunction, warpingFunction]
  simp only [mul_pow, sqrt_two_sq]

theorem neg_deriv_deriv_warpingFunction_div_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ -deriv (deriv warpingFunction) r / warpingFunction r :=
  div_nonneg (neg_nonneg.mpr (deriv_deriv_warpingFunction_nonpos hr.le))
    (warpingFunction_pos hr).le

private theorem deriv_angle_sq_le_half (r : ℝ) : (deriv angle r) ^ 2 ≤ 1 / 2 := by
  have hbound := pow_le_pow_left₀ (deriv_angle_nonneg r) (deriv_angle_le r) 2
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, one_pow, sqrt_two_sq]
  exact hbound.trans_eq hsq

theorem deriv_warpingFunction_sq_add_half_sq_le_one (r : ℝ) :
    (deriv warpingFunction r) ^ 2 + (warpingFunction r) ^ 2 / 2 ≤ 1 := by
  rw [deriv_warpingFunction, warpingFunction]
  simp only [mul_pow, sqrt_two_sq]
  have hprod := mul_le_mul_of_nonneg_left (deriv_angle_sq_le_half r)
    (show 0 ≤ 2 * (Real.cos (angle r)) ^ 2 by positivity)
  nlinarith [Real.sin_sq_add_cos_sq (angle r)]

theorem half_le_one_sub_deriv_warpingFunction_sq_div {r : ℝ} (hr : 0 < r) :
    1 / 2 ≤ (1 - (deriv warpingFunction r) ^ 2) / (warpingFunction r) ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos (warpingFunction_pos hr))).mpr
  linarith [deriv_warpingFunction_sq_add_half_sq_le_one r]

theorem one_le_warpingFunction_derivative_combination {r : ℝ} (hr : 0 < r) :
    1 ≤ 4 * (-deriv (deriv warpingFunction) r / warpingFunction r) +
      2 * ((1 - (deriv warpingFunction r) ^ 2) / (warpingFunction r) ^ 2) := by
  linarith [neg_deriv_deriv_warpingFunction_div_nonneg hr,
    half_le_one_sub_deriv_warpingFunction_sq_div hr]

theorem deriv_angle_eq_of_le_transitionStart {r : ℝ} (hr : r ≤ transitionStart) :
    deriv angle r = 1 / Real.sqrt 2 := by
  rw [deriv_angle, Real.smoothTransition.one_of_one_le, mul_one]
  dsimp only [transitionEnd]
  linarith

theorem deriv_deriv_angle_eq_zero_of_lt_transitionStart {r : ℝ} (hr : r < transitionStart) :
    deriv (deriv angle) r = 0 := by
  have heq : deriv angle =ᶠ[𝓝 r] fun _ => 1 / Real.sqrt 2 := by
    filter_upwards [eventually_lt_nhds hr] with x hx
    exact deriv_angle_eq_of_le_transitionStart hx.le
  rw [heq.deriv_eq, deriv_const]

theorem neg_deriv_deriv_warpingFunction_div_eq_half_of_lt_transitionStart
    {r : ℝ} (hr : 0 < r) (hround : r < transitionStart) :
    -deriv (deriv warpingFunction) r / warpingFunction r = 1 / 2 := by
  rw [neg_deriv_deriv_warpingFunction_div_eq_angle hr,
    deriv_angle_eq_of_le_transitionStart hround.le,
    deriv_deriv_angle_eq_zero_of_lt_transitionStart hround,
    mul_zero, sub_zero, div_pow, one_pow, sqrt_two_sq]

theorem one_sub_deriv_warpingFunction_sq_div_eq_half_of_lt_transitionStart
    {r : ℝ} (hr : 0 < r) (hround : r < transitionStart) :
    (1 - (deriv warpingFunction r) ^ 2) / (warpingFunction r) ^ 2 = 1 / 2 := by
  rw [one_sub_deriv_warpingFunction_sq_div_eq_angle,
    deriv_angle_eq_of_le_transitionStart hround.le,
    div_pow, one_pow, sqrt_two_sq]
  have hsin := (sin_angle_pos hr).ne'
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (angle r)]

theorem deriv_angle_eq_zero_of_transitionEnd_le {r : ℝ} (hr : transitionEnd ≤ r) :
    deriv angle r = 0 := by
  rw [deriv_angle, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr), mul_zero]

theorem deriv_warpingFunction_eq_zero_of_transitionEnd_le {r : ℝ} (hr : transitionEnd ≤ r) :
    deriv warpingFunction r = 0 := by
  rw [deriv_warpingFunction, deriv_angle_eq_zero_of_transitionEnd_le hr, mul_zero]

theorem deriv_deriv_warpingFunction_eq_zero_of_transitionEnd_le
    {r : ℝ} (hr : transitionEnd ≤ r) :
    deriv (deriv warpingFunction) r = 0 := by
  rw [deriv_deriv_warpingFunction, angle_eq_pi_div_two hr,
    deriv_angle_eq_zero_of_transitionEnd_le hr, Real.cos_pi_div_two]
  ring

theorem neg_deriv_deriv_warpingFunction_div_eq_zero_of_transitionEnd_le
    {r : ℝ} (hr : transitionEnd ≤ r) :
    -deriv (deriv warpingFunction) r / warpingFunction r = 0 := by
  rw [deriv_deriv_warpingFunction_eq_zero_of_transitionEnd_le hr]
  simp only [neg_zero, zero_div]

theorem one_sub_deriv_warpingFunction_sq_div_eq_half_of_transitionEnd_le
    {r : ℝ} (hr : transitionEnd ≤ r) :
    (1 - (deriv warpingFunction r) ^ 2) / (warpingFunction r) ^ 2 = 1 / 2 := by
  rw [deriv_warpingFunction_eq_zero_of_transitionEnd_le hr,
    warpingFunction_eq_sqrt_two hr, sqrt_two_sq]
  norm_num

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/ProfileEstimates.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/Curvature.lean ======
section


set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian
open scoped Manifold InnerProductSpace Topology
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem metric_eventually_radial {x : E3} (hx : x ≠ 0) :
    (fun y => tangentBilinearFormToModel y (metric.inner y)) =ᶠ[𝓝 x]
      radialBilinearField warpingFunction := by
  filter_upwards [eventually_ne_nhds hx] with y hy
  ext u v
  exact metric_inner_of_ne_zero hy u v

theorem metricRm04_radial {x v : E3} (hx : x ≠ 0) (hv : ⟪x, v⟫_ℝ = 0) :
    metricRm04StandardAt metric x x v v x =
      -warpingFunction ‖x‖ * deriv (deriv warpingFunction) ‖x‖ * ‖v‖ ^ 2 := by
  exact metricRm04StdAt_radialBilinearField_radial metric (metric_eventually_radial hx)
    contDiff_warpingFunction hx (warpingFunction_pos (norm_pos_iff.mpr hx)).ne' hv

theorem metricRm04_tangential {x v w : E3} (hx : x ≠ 0)
    (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0) :
    metricRm04StandardAt metric x v w w v =
      warpingFunction ‖x‖ ^ 2 * (1 - deriv warpingFunction ‖x‖ ^ 2) / ‖x‖ ^ 4 *
        (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2) := by
  exact metricRm04StdAt_radialBilinearField_tangential metric (metric_eventually_radial hx)
    contDiff_warpingFunction hx (warpingFunction_pos (norm_pos_iff.mpr hx)).ne' hv hw

theorem metric_inner_tangential {x v : E3} (hx : x ≠ 0) (hv : ⟪x, v⟫_ℝ = 0) (w : E3) :
    metric.inner x v w = (warpingFunction ‖x‖ / ‖x‖) ^ 2 * ⟪v, w⟫_ℝ :=
  (metric_inner_of_ne_zero hx v w).trans (radialBilinearField_tangential _ x w hv)

theorem sectionalCurvature_radial {x v : E3} (hx : x ≠ 0)
    (hv : v ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    sectionalCurvature metric x x v = -deriv (deriv warpingFunction) ‖x‖ / warpingFunction ‖x‖ := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have ha : warpingFunction ‖x‖ ≠ 0 := (warpingFunction_pos (norm_pos_iff.mpr hx)).ne'
  calc
    _ = metricRm04StandardAt metric x x v v x /
        (metric.inner x x x * metric.inner x v v - (metric.inner x x v) ^ 2) :=
      sectionalCurvature_eq_metricRm04StandardAt_div metric x x v
    _ = _ := by
      rw [metricRm04_radial hx hxv, metric_inner_radial, metric_inner_radial,
        metric_inner_tangential hx hxv, hxv, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      field_simp
      ring

theorem sectionalCurvature_tangential {x v w : E3} (hx : x ≠ 0)
    (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0)
    (hvw : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 ≠ 0) :
    sectionalCurvature metric x v w =
      (1 - deriv warpingFunction ‖x‖ ^ 2) / warpingFunction ‖x‖ ^ 2 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have ha : warpingFunction ‖x‖ ≠ 0 := (warpingFunction_pos (norm_pos_iff.mpr hx)).ne'
  calc
    _ = metricRm04StandardAt metric x v w w v /
        (metric.inner x v v * metric.inner x w w - (metric.inner x v w) ^ 2) :=
      sectionalCurvature_eq_metricRm04StandardAt_div metric x v w
    _ = _ := by
      rw [metricRm04_tangential hx hv hw, metric_inner_tangential hx hv,
        metric_inner_tangential hx hw, metric_inner_tangential hx hv,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have hg : (warpingFunction ‖x‖ / ‖x‖) ^ 2 * ‖v‖ ^ 2 *
          ((warpingFunction ‖x‖ / ‖x‖) ^ 2 * ‖w‖ ^ 2) -
          ((warpingFunction ‖x‖ / ‖x‖) ^ 2 * ⟪v, w⟫_ℝ) ^ 2 =
          (warpingFunction ‖x‖ / ‖x‖) ^ 4 * (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2) := by ring
      rw [hg]
      field_simp

theorem sectionalCurvature_radial_nonneg {x v : E3} (hx : x ≠ 0)
    (hv : v ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    0 ≤ sectionalCurvature metric x x v := by
  rw [sectionalCurvature_radial hx hv hxv]
  exact neg_deriv_deriv_warpingFunction_div_nonneg (norm_pos_iff.mpr hx)

theorem half_le_sectionalCurvature_tangential {x v w : E3} (hx : x ≠ 0)
    (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0)
    (hvw : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 ≠ 0) :
    1 / 2 ≤ sectionalCurvature metric x v w := by
  rw [sectionalCurvature_tangential hx hv hw hvw]
  exact half_le_one_sub_deriv_warpingFunction_sq_div (norm_pos_iff.mpr hx)

theorem sectionalCurvature_radial_cylindrical {x v : E3}
    (hx : transitionEnd ≤ ‖x‖) (hv : v ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    sectionalCurvature metric x x v = 0 :=
  (sectionalCurvature_radial (norm_pos_iff.mp (transitionEnd_pos.trans_le hx)) hv hxv).trans
    (neg_deriv_deriv_warpingFunction_div_eq_zero_of_transitionEnd_le hx)

theorem sectionalCurvature_tangential_cylindrical {x v w : E3}
    (hx : transitionEnd ≤ ‖x‖) (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0)
    (hvw : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 ≠ 0) :
    sectionalCurvature metric x v w = 1 / 2 :=
  (sectionalCurvature_tangential (norm_pos_iff.mp (transitionEnd_pos.trans_le hx)) hv hw hvw).trans
    (one_sub_deriv_warpingFunction_sq_div_eq_half_of_transitionEnd_le hx)

theorem sectionalCurvature_radial_eq_angle {x v : E3} (hx : x ≠ 0)
    (hv : v ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    sectionalCurvature metric x x v = (deriv angle ‖x‖) ^ 2 -
      Real.cot (angle ‖x‖) * deriv (deriv angle) ‖x‖ :=
  (sectionalCurvature_radial hx hv hxv).trans
    (neg_deriv_deriv_warpingFunction_div_eq_angle (norm_pos_iff.mpr hx))

theorem sectionalCurvature_tangential_eq_angle {x v w : E3} (hx : x ≠ 0)
    (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, w⟫_ℝ = 0)
    (hvw : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 ≠ 0) :
    sectionalCurvature metric x v w =
      (1 - 2 * (Real.cos (angle ‖x‖)) ^ 2 * (deriv angle ‖x‖) ^ 2) /
        (2 * (Real.sin (angle ‖x‖)) ^ 2) :=
  (sectionalCurvature_tangential hx hv hw hvw).trans
    (one_sub_deriv_warpingFunction_sq_div_eq_angle ‖x‖)

theorem metricRm04_nonneg (x u v : E3) : 0 ≤ metricRm04StandardAt metric x u v v u := by
  by_cases hx : x = 0
  · subst x
    rw [metricRm04_zero]
    apply mul_nonneg (by norm_num)
    simpa only [← pow_two, sub_nonneg] using real_inner_mul_inner_self_le u v
  · have hslope : |deriv warpingFunction ‖x‖| ≤ 1 := by
      rw [abs_of_nonneg (deriv_warpingFunction_nonneg (norm_nonneg x))]
      exact deriv_warpingFunction_le_one ‖x‖
    exact metricRm04StdAt_radialBilinearField_nonneg metric (metric_eventually_radial hx)
      contDiff_warpingFunction hx (warpingFunction_pos (norm_pos_iff.mpr hx))
      (deriv_deriv_warpingFunction_nonpos (norm_nonneg x)) hslope u v

theorem hasNonnegativeSectionalCurvature_metric :
    DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature metric :=
  (DifferentialGeometry.Geometry.hasNonnegativeSectionalCurvature_iff metric).mpr metricRm04_nonneg

theorem sectionalCurvature_nonneg (x u v : E3) : 0 ≤ sectionalCurvature metric x u v := by
  have hd : 0 ≤ metric.inner x u u * metric.inner x v v - (metric.inner x u v) ^ 2 :=
    sectionalCurvatureDenominator_nonneg metric x u v
  exact (div_nonneg (metricRm04_nonneg x u v) hd).trans_eq
    (sectionalCurvature_eq_metricRm04StandardAt_div metric x u v).symm

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/Curvature.lean ======
