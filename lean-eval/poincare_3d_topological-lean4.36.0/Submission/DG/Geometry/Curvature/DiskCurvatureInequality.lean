-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Limit.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Integrability.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Vanishing.lean, DifferentialGeometry/Geometry/Curvature/DiskBoundaryLimit.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskCoefficientExtension.lean, DifferentialGeometry/Geometry/Curvature/RegularizedDiskComparison.lean, DifferentialGeometry/Geometry/Curvature/RegularizedIntegralComparison.lean, DifferentialGeometry/Geometry/Curvature/RegularizedDiskBoundary.lean, DifferentialGeometry/Geometry/Curvature/RegularizedGaussBonnet.lean, DifferentialGeometry/Geometry/Curvature/DiskCurvatureInequality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Analysis.Elliptic.ComplexPlane.Regularization.Defs
import Submission.DG.Geometry.Curvature.DiskTraceDensity
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskMetricCoefficient
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothExtension
import Submission.DG.Analysis.Calculus.SmoothExtension.Ball
import Submission.DG.Geometry.Curvature.DiskGauss
import Submission.DG.Geometry.Curvature.RegularizedConformalDisk
import Submission.DG.Geometry.Curvature.DiskSectionalDensity
import Submission.DG.Analysis.Elliptic.ComplexPlane.LaplacianRegularity
import Submission.DG.Geometry.Curvature.DiskCurvatureDensity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Limit.lean ======
section








noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis


theorem regularizedConformalWeight_zero (a f : ℂ → ℝ) (z : ℂ) :
    regularizedConformalWeight a f 0 z = if a z = 0 then 0 else 1 := by
  by_cases ha : a z = 0 <;>
    simp [regularizedConformalWeight, regularizedConformalCoefficient, ha]



theorem regularizedConformalWeight_mem_Icc_all {a f : ℂ → ℝ} {z : ℂ}
    (ha : 0 ≤ a z) (ε : ℝ) : regularizedConformalWeight a f ε z ∈ Set.Icc 0 1 := by
  by_cases hε : ε = 0
  · subst ε
    rw [regularizedConformalWeight_zero]
    split_ifs <;> constructor <;> norm_num
  · exact regularizedConformalWeight_mem_Icc ha hε



theorem tendsto_regularizedConformalWeight (a f : ℂ → ℝ) (z : ℂ) :
    Tendsto (fun ε : ℝ => regularizedConformalWeight a f ε z) (𝓝 0)
      (𝓝 (if a z = 0 then 0 else 1)) := by
  by_cases ha : a z = 0
  · simp [regularizedConformalWeight, regularizedConformalCoefficient, ha]
  · have h : ContinuousAt (fun ε : ℝ => regularizedConformalWeight a f ε z) 0 := by
      unfold regularizedConformalWeight regularizedConformalCoefficient
      exact continuousAt_const.div (G₀ := ℝ)
        (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const)) (by simpa)
    change Tendsto _ _ (𝓝 (regularizedConformalWeight a f 0 z)) at h
    simpa only [regularizedConformalWeight_zero] using h




theorem tendsto_integral_regularizedConformalWeight_comp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : X → ℂ} {a f : ℂ → ℝ} {b : X → ℝ}
    (hc : Measurable c) (ha : Measurable a) (hf : Measurable f) (han : ∀ᵐ z ∂μ, 0 ≤ a (c z))
    (hb : Integrable b μ) :
    Tendsto (fun ε : ℝ => ∫ z, regularizedConformalWeight a f ε (c z) * b z ∂μ) (𝓝 0)
      (𝓝 (∫ z, if a (c z) = 0 then 0 else b z ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖b z‖)
  · apply Eventually.of_forall
    intro ε
    have hw : Measurable (regularizedConformalWeight a f ε) :=
      ha.div (ha.add (measurable_const.mul ((measurable_const.mul hf).exp)))
    exact (hw.comp hc).aestronglyMeasurable.mul hb.aestronglyMeasurable
  · apply Eventually.of_forall
    intro ε
    filter_upwards [han] with z hz
    have hw := regularizedConformalWeight_mem_Icc_all (f := f) hz ε
    rw [norm_mul, Real.norm_of_nonneg hw.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hw.2
  · exact hb.norm
  · apply Eventually.of_forall
    intro z
    convert (tendsto_regularizedConformalWeight a f (c z)).mul_const (b z) using 1
    split_ifs <;> simp



theorem tendsto_integral_regularizedConformalWeight
    {μ : Measure ℂ} {a f b : ℂ → ℝ}
    (ha : Measurable a) (hf : Measurable f) (han : ∀ᵐ z ∂μ, 0 ≤ a z)
    (hb : Integrable b μ) :
    Tendsto (fun ε : ℝ => ∫ z, regularizedConformalWeight a f ε z * b z ∂μ) (𝓝 0)
      (𝓝 (∫ z, if a z = 0 then 0 else b z ∂μ)) :=
  tendsto_integral_regularizedConformalWeight_comp (c := id) measurable_id ha hf han hb

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Limit.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Integrability.lean ======
section




noncomputable section

open MeasureTheory Filter

namespace DifferentialGeometry.Analysis



theorem integrable_regularizedConformalWeight_comp_mul
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : X → ℂ} {a f : ℂ → ℝ} {b : X → ℝ}
    (hc : Measurable c) (ha : Measurable a) (hf : Measurable f)
    (han : ∀ᵐ z ∂μ, 0 ≤ a (c z)) (hb : Integrable b μ) (ε : ℝ) :
    Integrable (fun z => regularizedConformalWeight a f ε (c z) * b z) μ := by
  have hw : Measurable (regularizedConformalWeight a f ε) :=
    ha.div (ha.add (measurable_const.mul ((measurable_const.mul hf).exp)))
  apply hb.norm.mono' ((hw.comp hc).aestronglyMeasurable.mul hb.aestronglyMeasurable)
  filter_upwards [han] with z hz
  have hbound := regularizedConformalWeight_mem_Icc_all (f := f) hz ε
  change ‖regularizedConformalWeight a f ε (c z) * b z‖ ≤ ‖b z‖
  rw [norm_mul, Real.norm_of_nonneg hbound.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hbound.2

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Integrability.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Vanishing.lean ======
section




noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis



theorem tendsto_integral_regularizedConformalWeight_comp_of_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : X → ℂ} {a f : ℂ → ℝ} {b : X → ℝ}
    (hc : Measurable c) (ha : Measurable a) (hf : Measurable f)
    (han : ∀ᵐ z ∂μ, 0 ≤ a (c z)) (hb : Integrable b μ)
    (hzero : ∀ᵐ z ∂μ, a (c z) = 0 → b z = 0) :
    Tendsto (fun ε : ℝ => ∫ z, regularizedConformalWeight a f ε (c z) * b z ∂μ) (𝓝 0)
      (𝓝 (∫ z, b z ∂μ)) := by
  have h := tendsto_integral_regularizedConformalWeight_comp hc ha hf han hb
  have heq : (fun z => if a (c z) = 0 then 0 else b z) =ᵐ[μ] b := by
    filter_upwards [hzero] with z hz
    split_ifs with hza
    · exact (hz hza).symm
    · rfl
  rwa [integral_congr_ae heq] at h




theorem tendsto_integral_one_sub_regularizedConformalWeight_comp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : X → ℂ} {a f : ℂ → ℝ} {b : X → ℝ}
    (hc : Measurable c) (ha : Measurable a) (hf : Measurable f)
    (han : ∀ᵐ z ∂μ, 0 ≤ a (c z)) (hb : Integrable b μ)
    (hzero : ∀ᵐ z ∂μ, a (c z) = 0 → b z = 0) :
    Tendsto (fun ε : ℝ => ∫ z, (1 - regularizedConformalWeight a f ε (c z)) * b z ∂μ) (𝓝 0)
      (𝓝 0) := by
  have h := tendsto_integral_regularizedConformalWeight_comp_of_zero hc ha hf han hb hzero
  have heq (ε : ℝ) : (∫ z, (1 - regularizedConformalWeight a f ε (c z)) * b z ∂μ) =
      (∫ z, b z ∂μ) - ∫ z, regularizedConformalWeight a f ε (c z) * b z ∂μ := by
    rw [← integral_sub hb (integrable_regularizedConformalWeight_comp_mul hc ha hf han hb ε)]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  simp_rw [heq]
  simpa only [sub_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => ∫ z, b z ∂μ) (𝓝 0) (𝓝 (∫ z, b z ∂μ))).sub h

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Vanishing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DiskBoundaryLimit.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]




theorem tendsto_intervalIntegral_diskMapTraceBoundaryDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    {a f : ℂ → ℝ} (ha : Measurable a) (hf : Measurable f) (han : ∀ z, 0 ≤ a z)
    (haeq : ∀ z ∈ Metric.closedBall 0 1, a z = diskMapConformalCoefficient g U z) (l r : ℝ) :
    Tendsto (fun ε : ℝ => ∫ θ in l..r,
      regularizedConformalWeight a f ε (circleMap 0 1 θ) * diskMapTraceBoundaryDensity g U γ φ θ)
      (𝓝 0) (𝓝 (∫ θ in l..r, diskMapTraceBoundaryDensity g U γ φ θ)) := by
  have hzero (θ : ℝ) (hz : a (circleMap 0 1 θ) = 0) :
      diskMapTraceBoundaryDensity g U γ φ θ = 0 := by
    apply diskMapTraceBoundaryDensity_eq_zero
    rw [← haeq _ (by simp [Metric.mem_closedBall, dist_zero_right])]
    exact hz
  have hB := intervalIntegrable_diskMapTraceBoundaryDensity g hs hU hDs hconf hγ hi hφ htrace l r
  have hlim (ν : Measure ℝ) (hb : Integrable (diskMapTraceBoundaryDensity g U γ φ) ν) :=
    tendsto_integral_regularizedConformalWeight_comp_of_zero (measurable_circleMap 0 1) ha hf
      (Eventually.of_forall (fun θ => han _)) hb (Eventually.of_forall hzero)
  exact (hlim _ hB.1).sub (hlim _ hB.2)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DiskBoundaryLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskCoefficientExtension.lean ======
section




noncomputable section

open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]





theorem SmoothDiskExtension.exists_nonneg_coefficient_extension
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : SmoothDiskExtension (E := E) u U) :
    ∃ A : ℂ → ℝ, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧ (∀ z, 0 ≤ A z) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        A =ᶠ[𝓝 z] diskMapConformalCoefficient g U := by
  obtain ⟨_, N, hN, hDN, hU⟩ := hu
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hN hDN
  rw [cthickening_closedBall hδ.le (by norm_num : (0 : ℝ) ≤ 1)] at hδN
  have hball : Metric.ball (0 : ℂ) (δ + 1) ⊆ N := Metric.ball_subset_closedBall.trans hδN
  exact exists_contDiff_nonneg_compactSupport_eq_near_closedBall (by norm_num)
    (by linarith : (1 : ℝ) < δ + 1)
    ((contDiffOn_diskMapConformalCoefficient g hN hU).mono hball)
    (fun z _ => diskMapConformalCoefficient_nonneg g U z)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskCoefficientExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RegularizedDiskComparison.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter InnerProductSpace
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem regularizedConformalMetric_eq_pullback_add
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {z : ℂ}
    (hconf : DiskMapConformalAt g U z)
    {a f : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    {ε : ℝ} (hε : ε ≠ 0) (heq : a z = diskMapConformalCoefficient g U z) (v w : ℂ) :
    (regularizedConformalMetric a f ha hf han ε hε).inner z v w =
      g.inner (U z) (diskMapPartial U z v) (diskMapPartial U z w) +
        ε ^ 2 * (conformalEuclideanMetric f hf).inner z v w := by
  rw [regularizedConformalMetric_inner, hconf.inner_partials, conformalEuclideanMetric_inner]
  unfold regularizedConformalCoefficient
  rw [heq]
  ring





theorem regularizedDisk_curvatureDensity_le_sectional
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconf : ∀ q ∈ s, DiskMapConformalAt g U q)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    {a f : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    {ε : ℝ} (hε : ε ≠ 0) {z : ℂ} (hz : z ∈ s)
    (heq : a =ᶠ[𝓝 z] diskMapConformalCoefficient g U) :
    planeGaussianCurvature (regularizedConformalMetric a f ha hf han ε hε) z *
        tangentTwoJacobian (regularizedConformalMetric a f ha hf han ε hε)
          (x := z) (1 : ℂ) Complex.I ≤
      regularizedConformalWeight a f ε z *
        (sectionalCurvature g (U z) (diskMapPartial U z 1) (diskMapPartial U z Complex.I) *
          diskMapConformalCoefficient g U z) +
      (1 - regularizedConformalWeight a f ε z) * (-Laplacian.laplacian f z) := by
  apply (regularizedConformalMetric_curvatureDensity_le ha hf han hε z).trans
  refine add_le_add ?_ le_rfl
  by_cases hzero : a z = 0
  · have hw : regularizedConformalWeight a f ε z = 0 := by
      simp [regularizedConformalWeight, hzero]
    rw [ite_eq_left hzero, hw, zero_mul]
  · rw [ite_eq_right hzero]
    apply mul_le_mul_of_nonneg_left _ (regularizedConformalWeight_mem_Icc (han z) hε).1
    have hpos : 0 < diskMapConformalCoefficient g U z := by
      rw [← heq.eq_of_nhds]
      exact lt_of_le_of_ne (han z) (Ne.symm hzero)
    have hlog : (fun q => Real.log (a q)) =ᶠ[𝓝 z]
        (fun q => Real.log (diskMapConformalCoefficient g U q)) := heq.fun_comp Real.log
    rw [(laplacian_congr_nhds hlog).eq_of_nhds]
    exact diskMap_curvature_density_le_sectional g hs hU hconf hharm hz hpos

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RegularizedDiskComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RegularizedIntegralComparison.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

set_option backward.isDefEq.respectTransparency false in




theorem integral_regularizedDisk_curvatureDensity_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    (hharm : ∀ q ∈ Metric.ball 0 1, diskMapTension g U q = 0)
    {a f : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    (haeq : ∀ z ∈ Metric.closedBall 0 1, a =ᶠ[𝓝 z] diskMapConformalCoefficient g U)
    {ε : ℝ} (hε : ε ≠ 0) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      planeGaussianCurvature (regularizedConformalMetric a f ha hf han ε hε) z *
        tangentTwoJacobian (regularizedConformalMetric a f ha hf han ε hε)
          (x := z) (1 : ℂ) Complex.I) ≤
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      regularizedConformalWeight a f ε z * diskMapSectionalDensity g U z) +
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      (1 - regularizedConformalWeight a f ε z) * (-Laplacian.laplacian f z)) := by
  let D := Metric.closedBall (0 : ℂ) 1
  have hD : IsCompact D := isCompact_closedBall _ _
  have hB : IntegrableOn (diskMapSectionalDensity g U) D :=
    integrableOn_diskMapSectionalDensity g hs hU hD hDs hconf
  have hL : IntegrableOn (fun z => -Laplacian.laplacian f z) D :=
    (continuous_laplacian (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))).neg.continuousOn.integrableOn_compact hD
  have hwB := integrable_regularizedConformalWeight_comp_mul (c := id) measurable_id
    ha.continuous.measurable hf.continuous.measurable (Eventually.of_forall han) hB ε
  have hwL := integrable_regularizedConformalWeight_comp_mul (c := id) measurable_id
    ha.continuous.measurable hf.continuous.measurable (Eventually.of_forall han) hL ε
  have hcL : IntegrableOn (fun z => (1 - regularizedConformalWeight a f ε z) *
      (-Laplacian.laplacian f z)) D := by
    convert hL.sub hwL using 1
    funext z
    simp only [Pi.sub_apply, id_eq]
    ring
  have hlog := contDiff_regularizedConformalLogFactor ha hf han hε
  have hK : IntegrableOn (fun z =>
      planeGaussianCurvature (regularizedConformalMetric a f ha hf han ε hε) z *
        tangentTwoJacobian (regularizedConformalMetric a f ha hf han ε hε)
          (x := z) (1 : ℂ) Complex.I) D := by
    have hcont : Continuous (fun z =>
        planeGaussianCurvature (regularizedConformalMetric a f ha hf han ε hε) z *
          tangentTwoJacobian (regularizedConformalMetric a f ha hf han ε hε)
            (x := z) (1 : ℂ) Complex.I) := by
      have heq : (fun z =>
          planeGaussianCurvature (regularizedConformalMetric a f ha hf han ε hε) z *
            tangentTwoJacobian (regularizedConformalMetric a f ha hf han ε hε)
              (x := z) (1 : ℂ) Complex.I) =
          (fun z : ℂ => -Laplacian.laplacian (regularizedConformalLogFactor a f ε) z) := by
        funext z
        exact planeGaussianCurvature_mul_areaDensity hlog z
      rw [heq]
      exact (continuous_laplacian (hlog.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))).neg
    exact hcont.continuousOn.integrableOn_compact hD
  erw [← integral_add hwB hcL]
  apply integral_mono_ae hK (hwB.add hcL)
  have hsphere : ∀ᵐ z : ℂ, z ∉ Metric.sphere (0 : ℂ) 1 := by
    apply ae_iff.mpr
    convert Measure.addHaar_sphere volume (0 : ℂ) (1 : ℝ) using 1
    congr 1
    ext z
    simp
  filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hsphere] with z hz hn
  have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by
    have hle : ‖z‖ ≤ 1 := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hz
    have hne : ‖z‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hn
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_ne hle hne
  exact regularizedDisk_curvatureDensity_le_sectional g Metric.isOpen_ball
    (hU.mono (Metric.ball_subset_closedBall.trans hDs))
    (fun q hq => hconf q (Metric.ball_subset_closedBall hq)) hharm ha hf han hε hzball (haeq z hz)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RegularizedIntegralComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RegularizedDiskBoundary.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]




theorem regularizedDisk_boundaryDensity_eq_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    {a f : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (han : ∀ z, 0 ≤ a z) (θ : ℝ)
    (haeq : a =ᶠ[𝓝 (circleMap 0 1 θ)] diskMapConformalCoefficient g U)
    (hfν : fderiv ℝ f (circleMap 0 1 θ) (circleMap 0 1 θ) = -1)
    {ε : ℝ} (hε : ε ≠ 0) :
    let z := circleMap 0 1 θ
    conformalCircleGeodesicCurvature (regularizedConformalLogFactor a f ε)
        (contDiff_regularizedConformalLogFactor ha hf han hε) z *
      Real.sqrt ((regularizedConformalMetric a f ha hf han ε hε).inner z
        (Complex.I * z) (Complex.I * z)) =
      regularizedConformalWeight a f ε z * diskMapTraceBoundaryDensity g U γ φ θ := by
  dsimp only
  rw [regularizedConformalMetric_boundaryDensity ha hf han hε (by simp) hfν]
  by_cases hz : a (circleMap 0 1 θ) = 0
  · simp [regularizedConformalWeight, hz]
  · have hap : 0 < diskMapConformalCoefficient g U (circleMap 0 1 θ) := by
      rw [← haeq.eq_of_nhds]
      exact lt_of_le_of_ne (han _) (Ne.symm hz)
    have hb : diskMapTraceBoundaryDensity g U γ φ θ =
        1 + fderiv ℝ (diskMapConformalCoefficient g U) (circleMap 0 1 θ) (circleMap 0 1 θ) /
          (2 * diskMapConformalCoefficient g U (circleMap 0 1 θ)) :=
      diskMapTraceCurvature_density g hs hU hDs hconf hγ hi hφ hm htrace θ hap
    rw [hb, fderiv.log (ha.differentiable (by simp) _) hz]
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [haeq.fderiv_eq, haeq.eq_of_nhds]
    ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RegularizedDiskBoundary.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RegularizedGaussBonnet.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]




theorem gaussBonnet_regularizedDisk_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    {a f : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    (haeq : ∀ z ∈ Metric.closedBall 0 1, a =ᶠ[𝓝 z] diskMapConformalCoefficient g U)
    (hfν : ∀ z : ℂ, ‖z‖ = 1 → fderiv ℝ f z z = -1)
    {ε : ℝ} (hε : ε ≠ 0) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      planeGaussianCurvature (regularizedConformalMetric a f ha hf han ε hε) z *
        tangentTwoJacobian (regularizedConformalMetric a f ha hf han ε hε)
          (x := z) (1 : ℂ) Complex.I) +
    (∫ θ in -Real.pi..Real.pi, regularizedConformalWeight a f ε (circleMap 0 1 θ) *
      diskMapTraceBoundaryDensity g U γ φ θ) = 2 * Real.pi := by
  have hgb := gaussBonnet_conformalDisk (contDiff_regularizedConformalLogFactor ha hf han hε)
  have hcircle (θ : ℝ) : Complex.polarCoord.symm (1, θ) = circleMap 0 1 θ := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  simp_rw [hcircle] at hgb
  convert hgb using 1
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  erw [hcircle θ]
  exact (regularizedDisk_boundaryDensity_eq_trace g hs hU hDs hconf hγ hi hφ hm htrace
    ha hf han θ (haeq _ (by simp [Metric.mem_closedBall, dist_zero_right]))
    (hfν _ (by simp)) hε).symm

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RegularizedGaussBonnet.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DiskCurvatureInequality.lean ======
section










noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]





theorem SmoothDiskExtension.curvature_inequality
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : SmoothDiskExtension (E := E) u U)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    (hharm : ∀ q ∈ Metric.ball 0 1, diskMapTension g U q = 0)
    (hnon : ¬ ∃ c : M, ∀ z : closedDisk, u z = c)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ) :
    2 * Real.pi ≤
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapSectionalDensity g U z) +
      (∫ θ in -Real.pi..Real.pi, diskMapTraceBoundaryDensity g U γ φ θ) := by
  obtain ⟨a, ha, _, han, haeq⟩ := hu.exists_nonneg_coefficient_extension g
  obtain ⟨κ, f, _, _, hκsupp, _, _, hf, _, hfΔ, hfν⟩ :=
    hu.exists_curvature_regularizer g
      (fun q hq => hconf q (Metric.ball_subset_closedBall hq)) hnon
  obtain ⟨_, s, hs, hDs, hU⟩ := hu
  let D := Metric.closedBall (0 : ℂ) 1
  have hD : IsCompact D := isCompact_closedBall _ _
  have hae (z : ℂ) (hz : z ∈ D) : a z = diskMapConformalCoefficient g U z :=
    (haeq z hz).eq_of_nhds
  have hB : IntegrableOn (diskMapSectionalDensity g U) D :=
    integrableOn_diskMapSectionalDensity g hs hU hD hDs hconf
  have hL : IntegrableOn (fun z => -Laplacian.laplacian f z) D :=
    (continuous_laplacian (hf.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))).neg.continuousOn.integrableOn_compact hD
  have hBzero : ∀ᵐ z ∂volume.restrict D, a z = 0 → diskMapSectionalDensity g U z = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz hza
    simp only [diskMapSectionalDensity, ← hae z hz, hza, mul_zero]
  have hLzero : ∀ᵐ z ∂volume.restrict D, a z = 0 → -Laplacian.laplacian f z = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz hza
    rw [hfΔ z hz]
    by_contra hκz
    have hp := (hκsupp (subset_tsupport κ (Function.mem_support.mpr hκz))).2
    change 0 < diskMapConformalCoefficient g U z at hp
    rw [← hae z hz, hza] at hp
    exact (lt_irrefl 0) hp
  have hBl := tendsto_integral_regularizedConformalWeight_comp_of_zero
    (c := id) measurable_id ha.continuous.measurable hf.continuous.measurable
    (Eventually.of_forall han) hB hBzero
  have hLl := tendsto_integral_one_sub_regularizedConformalWeight_comp
    (c := id) measurable_id ha.continuous.measurable hf.continuous.measurable
    (Eventually.of_forall han) hL hLzero
  have hCl := tendsto_intervalIntegral_diskMapTraceBoundaryDensity g hs hU hDs hconf
    hγ hi hφ htrace ha.continuous.measurable hf.continuous.measurable han hae (-Real.pi) Real.pi
  have hlim := ((hBl.add hLl).add hCl).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hεpos
  have hε : ε ≠ 0 := ne_of_gt hεpos
  have hgb := gaussBonnet_regularizedDisk_trace g hs hU hDs hconf hγ hi hφ hm htrace
    ha hf han haeq hfν hε
  have hle := integral_regularizedDisk_curvatureDensity_le g hs hU hDs hconf hharm
    ha hf han haeq hε
  exact hgb.ge.trans (add_le_add hle le_rfl)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DiskCurvatureInequality.lean ======
