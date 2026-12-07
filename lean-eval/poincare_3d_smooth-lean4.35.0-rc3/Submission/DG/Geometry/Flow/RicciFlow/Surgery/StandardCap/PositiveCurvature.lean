-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/RadialPositive.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/PositiveCurvature.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.RadialCurvature
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.CurvatureProfiles

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/RadialPositive.lean ======
section


set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold InnerProductSpace Topology ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem radialBilinearField_gram (a : ℝ → ℝ) {x : E} (hx : x ≠ 0) (u v : E) :
    let r := ‖x‖
    let uT := u - (⟪x, u⟫_ℝ / r ^ 2) • x
    let vT := v - (⟪x, v⟫_ℝ / r ^ 2) • x
    radialBilinearField a x u u * radialBilinearField a x v v -
      radialBilinearField a x u v ^ 2 =
      a r ^ 2 / r ^ 4 * ‖⟪x, u⟫_ℝ • v - ⟪x, v⟫_ℝ • u‖ ^ 2 +
        a r ^ 4 / r ^ 4 * (‖uT‖ ^ 2 * ‖vT‖ ^ 2 - ⟪uT, vT⟫_ℝ ^ 2) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  dsimp only
  simp only [radialBilinearField_apply, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm]
  rw [real_inner_self_eq_norm_sq x]
  field_simp
  ring

theorem metricRm04StdAt_radialBilinearField_pos
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {a : ℝ → ℝ} {x : E}
    (hg : (fun y : E => tangentBilinearFormToModel y (g.inner y)) =ᶠ[𝓝 x]
      radialBilinearField a)
    (ha : ContDiff ℝ ∞ a) (hx : x ≠ 0) (hapos : 0 < a ‖x‖)
    (hconc : deriv (deriv a) ‖x‖ < 0) (hslope : |deriv a ‖x‖| < 1) (u v : E)
    (hplane : 0 <
      g.inner x ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm u)
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm u) *
      g.inner x ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm v)
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm v) -
      (g.inner x ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm u)
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm v)) ^ 2) :
    0 < metricRm04StandardAt (I := 𝓘(ℝ, E)) g x
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm u)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm v)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm v)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm u) := by
  let B := ‖⟪x, u⟫_ℝ • v - ⟪x, v⟫_ℝ • u‖ ^ 2
  let uT := u - (⟪x, u⟫_ℝ / ‖x‖ ^ 2) • x
  let vT := v - (⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x
  let D := ‖uT‖ ^ 2 * ‖vT‖ ^ 2 - ⟪uT, vT⟫_ℝ ^ 2
  have hB : 0 ≤ B := sq_nonneg _
  have hD : 0 ≤ D := by
    simpa only [D, real_inner_self_eq_norm_sq, ← pow_two, sub_nonneg] using
      real_inner_mul_inner_self_le uT vT
  have hGram : 0 < a ‖x‖ ^ 2 / ‖x‖ ^ 4 * B + a ‖x‖ ^ 4 / ‖x‖ ^ 4 * D := by
    change 0 < tangentBilinearFormToModel x (g.inner x) u u *
      tangentBilinearFormToModel x (g.inner x) v v -
      tangentBilinearFormToModel x (g.inner x) u v ^ 2 at hplane
    rw [hg.eq_of_nhds, radialBilinearField_gram a hx u v] at hplane
    exact hplane
  have hpos : 0 < B ∨ 0 < D := by
    by_contra! h
    have hB0 : B = 0 := le_antisymm h.1 hB
    have hD0 : D = 0 := le_antisymm h.2 hD
    rw [hB0, hD0] at hGram
    norm_num at hGram
  have hR : 0 < -a ‖x‖ * deriv (deriv a) ‖x‖ / ‖x‖ ^ 4 :=
    div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hapos) hconc)
      (pow_pos (norm_pos_iff.mpr hx) 4)
  have hT : 0 < a ‖x‖ ^ 2 * (1 - deriv a ‖x‖ ^ 2) / ‖x‖ ^ 4 :=
    div_pos (mul_pos (sq_pos_of_pos hapos)
      (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hslope)))
      (pow_pos (norm_pos_iff.mpr hx) 4)
  rw [metricRm04StdAt_radialBilinearField_plane g hg ha hx hapos.ne' u v]
  change 0 < _ * B + _ * D
  rcases hpos with hpos | hpos
  · exact add_pos_of_pos_of_nonneg (mul_pos hR hpos) (mul_nonneg hT.le hD)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hR.le hB) (mul_pos hT hpos)

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RadialPositive.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/PositiveCurvature.lean ======
section


set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian
open scoped Manifold InnerProductSpace ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem deriv_angle_pos {r : ℝ} (hr : r < transitionEnd) : 0 < deriv angle r := by
  rw [deriv_angle]
  exact mul_pos (by positivity) (Real.smoothTransition.pos_of_pos (sub_pos.mpr hr))

theorem deriv_deriv_warpingFunction_neg {r : ℝ} (hr : 0 < r) (hL : r < transitionEnd) :
    deriv (deriv warpingFunction) r < 0 := by
  rw [deriv_deriv_warpingFunction]
  apply mul_neg_of_pos_of_neg (by positivity)
  have hcos : 0 ≤ Real.cos (angle r) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [angle_nonneg hr.le, Real.pi_pos],
      angle_le_pi_div_two r⟩
  have hsin : 0 < Real.sin (angle r) :=
    Real.sin_pos_of_pos_of_lt_pi (angle_pos hr)
      ((angle_le_pi_div_two r).trans_lt (half_lt_self Real.pi_pos))
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos hcos
    (deriv_deriv_angle_nonpos r)).trans_lt (mul_pos hsin (sq_pos_of_pos (deriv_angle_pos hL))))

theorem abs_deriv_warpingFunction_lt_one {r : ℝ} (hr : 0 < r) :
    |deriv warpingFunction r| < 1 := by
  apply (sq_lt_one_iff_abs_lt_one _).mp
  have ha := sq_pos_of_pos (warpingFunction_pos hr)
  linarith [deriv_warpingFunction_sq_add_half_sq_le_one r]

theorem radialSectionalValue_pos {r : ℝ} (hr : r < transitionEnd) :
    0 < radialSectionalValue r := by
  by_cases h0 : r ≤ 0
  · norm_num [radialSectionalValue, h0]
  · have hp : 0 < r := lt_of_not_ge h0
    rw [radialSectionalValue_of_pos hp]
    exact div_pos (neg_pos.mpr (deriv_deriv_warpingFunction_neg hp hr)) (warpingFunction_pos hp)

theorem sectionalCurvature_radial_pos {x v : E3} (hx : x ≠ 0)
    (hL : ‖x‖ < transitionEnd) (hv : v ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    0 < sectionalCurvature metric x x v := by
  rw [sectionalCurvature_radial_eq_profile hx hv hxv]
  exact radialSectionalValue_pos hL

theorem metricRm04_pos {x : E3} (hL : ‖x‖ < transitionEnd) (u v : E3)
    (hplane : 0 < metric.inner x u u * metric.inner x v v - (metric.inner x u v) ^ 2) :
    0 < metricRm04StandardAt metric x u v v u := by
  by_cases hx : x = 0
  · subst x
    rw [metricRm04_zero]
    apply mul_pos (by norm_num)
    simpa only [metric_inner_zero] using hplane
  · exact metricRm04StdAt_radialBilinearField_pos metric (metric_eventually_radial hx)
      contDiff_warpingFunction hx (warpingFunction_pos (norm_pos_iff.mpr hx))
      (deriv_deriv_warpingFunction_neg (norm_pos_iff.mpr hx) hL)
      (abs_deriv_warpingFunction_lt_one (norm_pos_iff.mpr hx)) u v hplane

theorem sectionalCurvature_pos {x : E3} (hL : ‖x‖ < transitionEnd) (u v : E3)
    (hplane : metric.inner x u u * metric.inner x v v - (metric.inner x u v) ^ 2 ≠ 0) :
    0 < sectionalCurvature metric x u v := by
  have hpos : 0 < metric.inner x u u * metric.inner x v v - (metric.inner x u v) ^ 2 :=
    (sectionalCurvatureDenominator_nonneg metric x u v).lt_of_ne' hplane
  exact (div_pos (metricRm04_pos hL u v hpos) hpos).trans_eq
    (sectionalCurvature_eq_metricRm04StandardAt_div metric x u v).symm

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/PositiveCurvature.lean ======
