-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/SmoothDensity.lean, DifferentialGeometry/Geometry/Metric/ZeroDerivative.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/NonconstantCoefficient.lean, DifferentialGeometry/Geometry/Curvature/DiskCurvatureDensity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Submission.DG.Geometry.Metric.ConvexSourceLipschitz
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskMetricCoefficient
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothExtension
import Submission.DG.Geometry.Curvature.DiskRegularizer

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/SmoothDensity.lean ======
section




noncomputable section

open Set MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis



theorem exists_smooth_nonneg_density
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {s : Set E} (hs : IsOpen s) (hne : s.Nonempty) {mass : ℝ} (hmass : 0 < mass) :
    ∃ κ : E → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ tsupport κ ⊆ s ∧
      (∀ z, 0 ≤ κ z) ∧ (∫ z, κ z ∂μ) = mass := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f, hfs, hfc, hf, hrange, hfx⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hs.mem_nhds hx)
  have hn (z : E) : 0 ≤ f z := (hrange (mem_range_self z)).1
  have hpos : 0 < ∫ z, f z ∂μ :=
    hf.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc hn (by rw [hfx]; norm_num)
  refine ⟨fun z => (mass / ∫ z, f z ∂μ) * f z,
    contDiff_const.mul hf, hfc.mul_left, tsupport_mul_subset_right.trans hfs,
    fun z => mul_nonneg (div_nonneg hmass.le hpos.le) (hn z), ?_⟩
  rw [integral_const_mul]
  exact div_mul_cancel₀ mass hpos.ne'

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/SmoothDensity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ZeroDerivative.lean ======
section




noncomputable section

open Set Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Bundle Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem eq_of_mfderiv_eq_zero_on_convex
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : V → M} {U S : Set V}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) 1 f U)
    (hSU : S ⊆ U) (hS : Convex ℝ S)
    (hd : ∀ p ∈ S, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f p = 0)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have hdist := riemannian_edist_le_on_convex_source g hU hf hSU hS (C := 0)
    (fun p hp v => by simp [hd p hp]) hx hy
  have hzero : riemannianEDistOf g (f x) (f y) = 0 := by
    simpa only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] using hdist
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  exact edist_eq_zero.mp hzero

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ZeroDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/NonconstantCoefficient.lean ======
section




noncomputable section

open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]





theorem SmoothDiskExtension.exists_pos_coefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : SmoothDiskExtension (E := E) u U)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U z)
    (hnon : ¬ ∃ c : M, ∀ z : closedDisk, u z = c) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, 0 < diskMapConformalCoefficient g U z := by
  by_contra hpos
  push Not at hpos
  obtain ⟨heq, N, hN, hDN, hU⟩ := hu
  have hder : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z = 0 := by
    intro z hz
    exact (hconf z hz).coefficient_eq_zero_iff.mp
      (le_antisymm (hpos z hz) (diskMapConformalCoefficient_nonneg g U z))
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hconst : EqOn U (fun _ => U 0) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    exact eq_of_mfderiv_eq_zero_on_convex g hN (hU.of_le (by simp))
      (Metric.ball_subset_closedBall.trans hDN) (convex_ball (0 : ℂ) 1) hder hz h0
  have hclosed : EqOn U (fun _ => U 0) (Metric.closedBall (0 : ℂ) 1) :=
    hconst.of_subset_closure (hU.continuousOn.mono hDN) continuousOn_const
      Metric.ball_subset_closedBall (by rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)])
  apply hnon
  exact ⟨U 0, fun z => (heq z).symm.trans (hclosed z.property)⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/NonconstantCoefficient.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DiskCurvatureDensity.lean ======
section




noncomputable section

open Set Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]




theorem SmoothDiskExtension.exists_curvature_density
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : SmoothDiskExtension (E := E) u U)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U z)
    (hnon : ¬ ∃ c : M, ∀ z : closedDisk, u z = c) :
    ∃ κ : ℂ → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ Metric.ball (0 : ℂ) 1 ∩
        (diskMapConformalCoefficient g U) ⁻¹' Ioi 0 ∧
      (∀ z, 0 ≤ κ z) ∧ (∫ z, κ z) = 2 * Real.pi := by
  obtain ⟨z, hz, hpos⟩ := hu.exists_pos_coefficient g hconf hnon
  obtain ⟨_, N, hN, hDN, hU⟩ := hu
  have hc := ((contDiffOn_diskMapConformalCoefficient g hN hU).mono
    (Metric.ball_subset_closedBall.trans hDN)).continuousOn
  exact exists_smooth_nonneg_density
    (hc.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi) ⟨z, hz, Set.mem_preimage.mpr (Set.mem_Ioi.mpr hpos)⟩
    (mul_pos (by norm_num) Real.pi_pos)




theorem SmoothDiskExtension.exists_curvature_regularizer
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : SmoothDiskExtension (E := E) u U)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U z)
    (hnon : ¬ ∃ c : M, ∀ z : closedDisk, u z = c) :
    ∃ κ F : ℂ → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ Metric.ball (0 : ℂ) 1 ∩
        (diskMapConformalCoefficient g U) ⁻¹' Ioi 0 ∧
      (∀ z, 0 ≤ κ z) ∧ (∫ z, κ z) = 2 * Real.pi ∧ ContDiff ℝ ∞ F ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, F =ᶠ[𝓝 z] diskRegularizerPotential κ) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, -Laplacian.laplacian F z = κ z) ∧
      (∀ z : ℂ, ‖z‖ = 1 → fderiv ℝ F z z = -1) := by
  obtain ⟨κ, hκ, hc, hs, hn, hmass⟩ := hu.exists_curvature_density g hconf hnon
  obtain ⟨F, hF, heq, hK, hk⟩ := exists_diskRegularizer_metric hc hκ
    (hs.trans inter_subset_left) hmass
  refine ⟨κ, F, hκ, hc, hs, hn, hmass, hF, heq, ?_, ?_⟩
  · intro z hz
    simpa only [planeGaussianCurvature_mul_areaDensity hF] using hK z hz
  · intro z hz
    have h := hk z hz
    rw [conformalCircleGeodesicCurvature_eq hF hz] at h
    have h' := (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
    linarith

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DiskCurvatureDensity.lean ======
