-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Boundary.lean, DifferentialGeometry/Geometry/Curvature/ConformalGaussBonnet.lean, DifferentialGeometry/Geometry/Curvature/RegularizedConformalDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.ComplexPlane.Regularization.Defs
import Submission.DG.Analysis.Elliptic.ComplexPlane.Disk.GreenIdentity
import Submission.DG.Geometry.Curvature.ConformalPlane
import Submission.DG.Geometry.Curvature.ConformalCircle

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Boundary.lean ======
section




noncomputable section

open Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis


theorem fderiv_regularizedConformalCoefficient {a f : ℂ → ℝ} {z : ℂ}
    (ha : DifferentiableAt ℝ a z) (hf : DifferentiableAt ℝ f z) (ε : ℝ) (v : ℂ) :
    fderiv ℝ (regularizedConformalCoefficient a f ε) z v =
      fderiv ℝ a z v + 2 * ε ^ 2 * Real.exp (2 * f z) * fderiv ℝ f z v := by
  have h := (ha.hasFDerivAt.add
    (((hf.hasFDerivAt.const_mul 2).exp).const_mul (ε ^ 2))).fderiv
  change fderiv ℝ (regularizedConformalCoefficient a f ε) z = _ at h
  rw [h]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring





theorem regularizedConformal_boundary_density {a f : ℂ → ℝ} {z v : ℂ}
    (ha : DifferentiableAt ℝ a z) (hf : DifferentiableAt ℝ f z)
    (han : ∀ᶠ q in 𝓝 z, 0 ≤ a q) (hfν : fderiv ℝ f z v = -1)
    {ε : ℝ} (hε : ε ≠ 0) :
    1 + (1 / 2 : ℝ) * fderiv ℝ
        (fun q => Real.log (regularizedConformalCoefficient a f ε q)) z v =
      regularizedConformalWeight a f ε z *
        (1 + (1 / 2 : ℝ) * fderiv ℝ (fun q => Real.log (a q)) z v) := by
  have hp := (regularizedConformalCoefficient_pos (f := f) han.self_of_nhds hε).ne'
  have hdiff : DifferentiableAt ℝ (regularizedConformalCoefficient a f ε) z :=
    ha.add ((hf.const_mul 2).exp.const_mul (ε ^ 2))
  rw [fderiv.log hdiff hp]
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [fderiv_regularizedConformalCoefficient ha hf, hfν]
  by_cases ha0 : a z = 0
  · have hm : IsLocalMin a z := by
      change ∀ᶠ q in 𝓝 z, a z ≤ a q
      simpa only [ha0] using han
    rw [hm.fderiv_eq_zero]
    dsimp [regularizedConformalWeight, regularizedConformalCoefficient] at hp ⊢
    simp only [ha0, zero_add, zero_div, zero_mul, _root_.zero_apply]
    field_simp
    ring
  · rw [fderiv.log ha ha0]
    simp only [_root_.smul_apply, smul_eq_mul]
    dsimp [regularizedConformalWeight, regularizedConformalCoefficient] at hp ⊢
    field_simp
    ring

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Boundary.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/ConformalGaussBonnet.lean ======
section









noncomputable section

open Set MeasureTheory InnerProductSpace Bundle Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis



theorem gaussBonnet_conformalDisk {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      planeGaussianCurvature (conformalEuclideanMetric f hf) z *
        tangentTwoJacobian (conformalEuclideanMetric f hf) (x := z) (1 : ℂ) Complex.I) +
    (∫ θ in -Real.pi..Real.pi,
      let z := Complex.polarCoord.symm (1, θ)
      conformalCircleGeodesicCurvature f hf z *
        Real.sqrt ((conformalEuclideanMetric f hf).inner z (Complex.I * z) (Complex.I * z))) =
      2 * Real.pi := by
  have hz (θ : ℝ) : ‖Complex.polarCoord.symm (1, θ)‖ = 1 := by
    simp
  simp only [planeGaussianCurvature_mul_areaDensity hf,
    conformalCircleGeodesicCurvature_mul_arclength hf (hz _)]
  rw [integral_neg, integral_laplacian_closedBall
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) (by norm_num)]
  simp only [one_mul]
  have hint : IntervalIntegrable (fun θ : ℝ =>
      fderiv ℝ f (Complex.polarCoord.symm (1, θ)) (Complex.polarCoord.symm (1, θ)))
      volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    have hp : Continuous (fun θ : ℝ => Complex.polarCoord.symm (1, θ)) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact ((hf.continuous_fderiv (by simp)).comp hp).clm_apply hp
  rw [intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one]
  ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/ConformalGaussBonnet.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RegularizedConformalDisk.lean ======
section








noncomputable section

open Set MeasureTheory InnerProductSpace Bundle Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis DifferentialGeometry


def regularizedConformalMetric (a f : ℂ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    (ε : ℝ) (hε : ε ≠ 0) : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ :=
  conformalEuclideanMetric (regularizedConformalLogFactor a f ε)
    (contDiff_regularizedConformalLogFactor ha hf han hε)


theorem regularizedConformalMetric_inner {a f : ℂ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    {ε : ℝ} (hε : ε ≠ 0) (z v w : ℂ) :
    (regularizedConformalMetric a f ha hf han ε hε).inner z v w =
      regularizedConformalCoefficient a f ε z * inner ℝ v w := by
  rw [regularizedConformalMetric, conformalEuclideanMetric_inner,
    exp_two_regularizedConformalLogFactor (han z) hε]



theorem regularizedConformalMetric_curvatureDensity {a f : ℂ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    {ε : ℝ} (hε : ε ≠ 0) (z : ℂ) :
    planeGaussianCurvature (regularizedConformalMetric a f ha hf han ε hε) z *
        tangentTwoJacobian (regularizedConformalMetric a f ha hf han ε hε)
          (x := z) (1 : ℂ) Complex.I =
      -(1 / 2 : ℝ) * Laplacian.laplacian
        (fun q => Real.log (regularizedConformalCoefficient a f ε q)) z := by
  rw [regularizedConformalMetric, planeGaussianCurvature_mul_areaDensity,
    laplacian_regularizedConformalLogFactor
      (ha.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (hf.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) (han z) hε]
  ring



theorem regularizedConformalMetric_curvatureDensity_le {a f : ℂ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    {ε : ℝ} (hε : ε ≠ 0) (z : ℂ) :
    planeGaussianCurvature (regularizedConformalMetric a f ha hf han ε hε) z *
        tangentTwoJacobian (regularizedConformalMetric a f ha hf han ε hε)
          (x := z) (1 : ℂ) Complex.I ≤
      (if a z = 0 then 0 else regularizedConformalWeight a f ε z *
        (-(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q)) z)) +
      (1 - regularizedConformalWeight a f ε z) * (-Laplacian.laplacian f z) := by
  rw [regularizedConformalMetric_curvatureDensity ha hf han hε]
  exact regularizedConformal_curvature_le
    (ha.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (hf.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (Filter.Eventually.of_forall han) hε



theorem regularizedConformalMetric_boundaryDensity {a f : ℂ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    {ε : ℝ} (hε : ε ≠ 0) {z : ℂ} (hz : ‖z‖ = 1)
    (hfν : fderiv ℝ f z z = -1) :
    conformalCircleGeodesicCurvature (regularizedConformalLogFactor a f ε)
        (contDiff_regularizedConformalLogFactor ha hf han hε) z *
      Real.sqrt ((regularizedConformalMetric a f ha hf han ε hε).inner z
        (Complex.I * z) (Complex.I * z)) =
      regularizedConformalWeight a f ε z *
        (1 + (1 / 2 : ℝ) * fderiv ℝ (fun q => Real.log (a q)) z z) := by
  rw [regularizedConformalMetric, conformalCircleGeodesicCurvature_mul_arclength _ hz]
  have hd : DifferentiableAt ℝ
      (fun q => Real.log (regularizedConformalCoefficient a f ε q)) z := by
    exact ((ha.differentiable (by simp) z).add
      (((hf.differentiable (by simp) z).const_mul 2).exp.const_mul (ε ^ 2))).log
        (regularizedConformalCoefficient_pos (f := f) (han z) hε).ne'
  unfold regularizedConformalLogFactor
  rw [(hd.hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]
  exact regularizedConformal_boundary_density (ha.differentiable (by simp) z)
    (hf.differentiable (by simp) z) (Filter.Eventually.of_forall han) hfν hε

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RegularizedConformalDisk.lean ======
