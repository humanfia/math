-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Measure/Area/ManifoldComposition.lean, DifferentialGeometry/Geometry/Metric/ScalarCurveComparison.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Measure.Area.ManifoldRademacher
import Submission.DG.Geometry.Metric.CurveSpeedCalculus

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/ManifoldComposition.lean ======
section











noncomputable section

open Bundle Manifold DifferentialGeometry Filter Set MeasureTheory
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

set_option backward.isDefEq.respectTransparency false in
theorem riemannianAreaDensity_eq_zero_of_model_subsingleton [Subsingleton E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℂ → M) (z : ℂ) :
    riemannianAreaDensity g u z = 0 := by
  let : Subsingleton (TangentSpace 𝓘(ℝ, E) (u z)) := ‹Subsingleton E›
  have hzero : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z = 0 := by ext; exact Subsingleton.elim _ _
  simp [riemannianAreaDensity, hzero, tangentTwoJacobian]

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem eventuallyEq_const_of_model_subsingleton [Subsingleton E]
    {X : Type*} [TopologicalSpace X] {u : X → M} {x : X} (hu : ContinuousAt u x) :
    u =ᶠ[𝓝 x] (fun _ => u x) := by
  filter_upwards [hu ((chartAt E (u x)).open_source.mem_nhds (mem_chart_source E (u x)))] with y hy
  exact (chartAt E (u x)).injOn hy (mem_chart_source E (u x)) (Subsingleton.elim _ _)

theorem riemannian_lipschitz_comp {X : Type*} [PseudoEMetricSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    {u : X → M} {f : M → N} {C L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (x y : X) : riemannianEDistOf h ((f ∘ u) x) ((f ∘ u) y) ≤
      (↑(L * C) : ℝ≥0∞) * edist x y := by
  apply (hf (u x) (u y)).trans
  calc
    (L : ℝ≥0∞) * riemannianEDistOf g (u x) (u y) ≤
        (L : ℝ≥0∞) * ((C : ℝ≥0∞) * edist x y) := by gcongr; exact hu x y
    _ = (↑(L * C) : ℝ≥0∞) * edist x y := by simp only [ENNReal.coe_mul, mul_assoc]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T3Space M] [T3Space N]

set_option backward.isDefEq.respectTransparency false in

theorem riemannianAreaDensity_comp_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    {u : ℂ → M} {f : M → N} {z : ℂ} {L : ℝ≥0}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z)
    (hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (f ∘ u) z)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    riemannianAreaDensity h (f ∘ u) z ≤ (L : ℝ) ^ 2 * riemannianAreaDensity g u z := by
  by_cases hF : Module.finrank ℝ F = 0
  · let : Subsingleton F := Module.finrank_zero_iff.mp hF
    rw [riemannianAreaDensity_eq_zero_of_model_subsingleton]
    exact mul_nonneg (sq_nonneg _) (riemannianAreaDensity_nonneg g u z)
  let : NeZero (Module.finrank ℝ F) := ⟨hF⟩
  by_cases hE : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hE
    have heq : (f ∘ u) =ᶠ[𝓝 z] (fun _ => f (u z)) :=
      (eventuallyEq_const_of_model_subsingleton (E := E) hu.continuousAt).fun_comp f
    rw [riemannianAreaDensity_congr h heq, riemannianAreaDensity_const]
    exact mul_nonneg (sq_nonneg _) (riemannianAreaDensity_nonneg g u z)
  let : NeZero (Module.finrank ℝ E) := ⟨hE⟩
  apply tangentTwoJacobian_le_of_combinations g h L.coe_nonneg
  intro a b
  have hb := metric_differential_le_of_edist_le g h hu hcomp (fun y => hf (u z) (u y))
    (a • (1 : ℂ) + b • Complex.I)
  simpa only [map_add, map_smul] using hb



theorem ae_riemannianAreaDensity_comp_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    {u : ℂ → M} {f : M → N} {C L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    ∀ᵐ z ∂volume, riemannianAreaDensity h (f ∘ u) z ≤
      (L : ℝ) ^ 2 * riemannianAreaDensity g u z := by
  filter_upwards [ae_mdifferentiableAt_of_riemannian_lipschitz g hu,
    ae_mdifferentiableAt_of_riemannian_lipschitz h (riemannian_lipschitz_comp g h hu hf)] with z hz hcomp
  exact riemannianAreaDensity_comp_le g h hz hcomp hf


theorem riemannianArea_comp_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    {u : ℂ → M} {f : M → N} {C L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (s : Set ℂ) [IsFiniteMeasure (volume.restrict s)] :
    riemannianArea h (f ∘ u) s ≤ (L : ℝ) ^ 2 * riemannianArea g u s := by
  have hi := integral_mono_ae
    (integrableOn_riemannianAreaDensity_of_lipschitz h (riemannian_lipschitz_comp g h hu hf) s)
    ((integrableOn_riemannianAreaDensity_of_lipschitz g hu s).const_mul ((L : ℝ) ^ 2))
    (ae_restrict_of_ae (ae_riemannianAreaDensity_comp_le g h hu hf))
  simpa only [integral_const_mul, riemannianArea] using hi

local instance : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
  isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne


theorem riemannianDiskArea_comp_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    {u : closedDisk → M} {f : M → N} {C L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    riemannianDiskArea h (f ∘ u) ≤ (L : ℝ) ^ 2 * riemannianDiskArea g u :=
  riemannianArea_comp_le g h (diskExtension_riemannian_lipschitz g hu) hf _

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/ManifoldComposition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ScalarCurveComparison.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry Filter
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry


theorem riemannianCurveSpeed_real (ν : ℝ → ℝ) (x : ℝ) :
    riemannianCurveSpeed (standardEuclideanMetric ℝ) ν x = |deriv ν x| := by
  unfold riemannianCurveSpeed
  rw [mfderiv_eq_fderiv]
  change Real.sqrt ((fderiv ℝ ν x) 1 * (fderiv ℝ ν x) 1) = |deriv ν x|
  rw [fderiv_apply_one_eq_deriv]
  rw [← sq, Real.sqrt_sq_eq_abs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

set_option backward.isDefEq.respectTransparency false in


theorem abs_deriv_le_of_riemannian_distance_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : ℝ → M} {ν : ℝ → ℝ} {x : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ x) (hν : DifferentiableAt ℝ ν x)
    (hbound : ∀ y, |ν y - ν x| ≤ (riemannianEDistOf g (γ x) (γ y)).toReal) :
    |deriv ν x| ≤ riemannianCurveSpeed g γ x := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    have hlocal := eventuallyEq_const_of_model_subsingleton (E := E) hγ.continuousAt
    have hconst : ν =ᶠ[𝓝 x] (fun _ => ν x) := by
      filter_upwards [hlocal] with y hy
      have h := hbound y
      rw [hy, riemannianEDistOf_self, ENNReal.toReal_zero] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    rw [hconst.deriv_eq, deriv_const, abs_zero]
    exact riemannianCurveSpeed_nonneg g γ x
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  have h := metric_differential_le_of_edist_le g (standardEuclideanMetric ℝ)
    (L := 1) hγ hν.mdifferentiableAt (fun y => by
      rw [riemannianEDistOf_standardEuclideanMetric, edist_dist, Real.dist_eq,
        ENNReal.coe_one, one_mul, abs_sub_comm]
      exact (ENNReal.ofReal_le_ofReal (hbound y)).trans ENNReal.ofReal_toReal_le) (1 : ℝ)
  change riemannianCurveSpeed (standardEuclideanMetric ℝ) ν x ≤
    (1 : ℝ≥0) * riemannianCurveSpeed g γ x at h
  simpa only [riemannianCurveSpeed_real, NNReal.coe_one, one_mul] using h

set_option backward.isDefEq.respectTransparency false in


theorem riemannianCurveSpeed_le_abs_deriv_of_distance_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : ℝ → M} {ν : ℝ → ℝ} {x : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ x) (hν : DifferentiableAt ℝ ν x)
    (hbound : ∀ y, riemannianEDistOf g (γ x) (γ y) ≤ ENNReal.ofReal |ν y - ν x|) :
    riemannianCurveSpeed g γ x ≤ |deriv ν x| := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    let : Subsingleton (TangentSpace 𝓘(ℝ, E) (γ x)) := ‹Subsingleton E›
    have hz : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ x 1 = (0 : E) := Subsingleton.elim _ _
    simp only [riemannianCurveSpeed, hz, map_zero, Real.sqrt_zero, abs_nonneg]
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  have h := metric_differential_le_of_edist_le (standardEuclideanMetric ℝ) g
    (L := 1) hν.mdifferentiableAt hγ (fun y => by
      rw [riemannianEDistOf_standardEuclideanMetric, edist_dist, Real.dist_eq,
        ENNReal.coe_one, one_mul, abs_sub_comm]
      exact hbound y) (1 : ℝ)
  change riemannianCurveSpeed g γ x ≤
    (1 : ℝ≥0) * riemannianCurveSpeed (standardEuclideanMetric ℝ) ν x at h
  simpa only [riemannianCurveSpeed_real, NNReal.coe_one, one_mul] using h

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ScalarCurveComparison.lean ======
