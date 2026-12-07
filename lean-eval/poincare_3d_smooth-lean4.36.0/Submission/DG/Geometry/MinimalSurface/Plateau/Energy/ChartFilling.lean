-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/CircleAnchor.lean, DifferentialGeometry/Geometry/Metric/ChartDistance/InverseMetric.lean, DifferentialGeometry/Geometry/Metric/CurveEnergy/Chart.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/HomogeneousRegularity.lean, DifferentialGeometry/Geometry/Metric/ChartDistance/FirstExit.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/HomogeneousChart.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartFilling.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Analysis.Calculus.AbsolutelyContinuous
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Submission.DG.Geometry.Metric.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Submission.DG.Geometry.Metric.SmoothMapLipschitz
import Submission.DG.Geometry.Metric.Distance.Basic
import Submission.DG.Geometry.Metric.LipschitzCurves
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskDifferential
import Submission.DG.Geometry.Measure.Area.ManifoldRademacherSource
import Submission.DG.Geometry.Metric.Completeness.PseudoEMetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Submission.DG.Geometry.Metric.CurveSpeedCalculus
import Submission.DG.Geometry.Metric.SmoothLipschitz
import Submission.DG.Topology.FirstExit
import Submission.DG.Geometry.Metric.Comparison.DistanceScaling
import Submission.DG.Geometry.Metric.CurveEnergy.Lipschitz
import Submission.DG.Analysis.Sobolev.Euclidean.Replacement.DiskFilling
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Lipschitz
import Submission.DG.Geometry.Metric.ConvexSourceLipschitz
import Submission.DG.Topology.MetricSpace.LipschitzExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/CircleAnchor.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem lipschitz_circle_parameter :
    LipschitzWith ⟨2 * Real.pi, by positivity⟩
      (fun t : ℝ => circleMap 0 1 (2 * Real.pi * t - Real.pi)) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => circleMap 0 1 (2 * Real.pi * t - Real.pi))
      ((2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * t - Real.pi) * Complex.I)) t := by
    have hθ : HasDerivAt (fun t : ℝ => 2 * Real.pi * t - Real.pi) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sub_const Real.pi
    exact (hasDerivAt_circleMap 0 1 (2 * Real.pi * t - Real.pi)).scomp (h := fun t : ℝ => 2 * Real.pi * t - Real.pi) t hθ
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd t).differentiableAt)
  intro t
  change ‖deriv (fun t : ℝ => circleMap 0 1 (2 * Real.pi * t - Real.pi)) t‖ ≤ _
  rw [(hd t).deriv]
  simp [abs_of_pos Real.pi_pos]

private theorem norm_sub_start_sq_le_integral_deriv_sq
    {b : ℝ → F} {C : ℝ≥0} (hb : LipschitzWith C b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖b t - b 0‖ ^ 2 ≤ ∫ s in Icc (0 : ℝ) 1, ‖deriv b s‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hdb : MemLp (deriv b) 2 μ := MemLp.of_bound (aestronglyMeasurable_deriv b _) C
    (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hb)
  have hdi : Integrable (fun s => ‖deriv b s‖) μ := hdb.norm.integrable (by norm_num)
  have hac : AbsolutelyContinuousOnInterval b 0 t :=
    hb.lipschitzOnWith.absolutelyContinuousOnInterval
  have hnorm : ‖b t - b 0‖ ≤ ∫ s, ‖deriv b s‖ ∂μ := by
    rw [← hac.integral_deriv_eq_sub_vector]
    calc
      _ ≤ ∫ s in uIoc (0 : ℝ) t, ‖deriv b s‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s, ‖deriv b s‖ ∂μ := by
        exact setIntegral_mono_set hdi
          (Eventually.of_forall fun _ => norm_nonneg _) (by
            apply Eventually.of_forall
            intro s hs
            rw [uIoc_of_le ht.1] at hs
            exact ⟨hs.1.le, hs.2.trans ht.2⟩)
  have hholder : (∫ s, ‖deriv b s‖ ∂μ) ≤
      Real.sqrt (∫ s, ‖deriv b s‖ ^ 2 ∂μ) := by
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun s => ‖deriv b s‖)
      (by simpa using (memLp_const (p := 2) (μ := μ) (1 : ℝ)))
      (by simpa using hdb.norm)
    simpa only [norm_one, norm_norm, one_mul, one_pow, integral_const, Measure.real, μ,
      Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, smul_eq_mul, Real.one_rpow, Real.rpow_two,
      ← Real.sqrt_eq_rpow, Real.sqrt_one] using h
  have hnonneg : 0 ≤ ∫ s, ‖deriv b s‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  calc
    ‖b t - b 0‖ ^ 2 ≤ (Real.sqrt (∫ s, ‖deriv b s‖ ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hholder) 2
    _ = _ := Real.sq_sqrt hnonneg

private theorem integral_norm_sub_start_sq_le_integral_deriv_sq
    {b : ℝ → F} {C : ℝ≥0} (hb : LipschitzWith C b) :
    (∫ t in Icc (0 : ℝ) 1, ‖b t - b 0‖ ^ 2) ≤
      ∫ s in Icc (0 : ℝ) 1, ‖deriv b s‖ ^ 2 := by
  have hv : IntegrableOn (fun t => ‖b t - b 0‖ ^ 2) (Icc (0 : ℝ) 1) :=
    ((hb.continuous.sub continuous_const).norm.pow 2).integrableOn_Icc
  have h := setIntegral_mono_on hv
    (integrableOn_const (by simp : volume (Icc (0 : ℝ) 1) ≠ ∞)) measurableSet_Icc
    (fun t ht => norm_sub_start_sq_le_integral_deriv_sq hb ht)
  simpa only [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] using h

private theorem exists_unit_circle_parameter {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, circleMap 0 1 (2 * Real.pi * t - Real.pi) = z := by
  have hmem : z ∈ range (circleMap 0 1) := by
    rw [range_circleMap, Metric.mem_sphere, dist_zero_right]
    simpa using hz
  rw [← (periodic_circleMap 0 1).image_Ioc Real.two_pi_pos (-Real.pi)] at hmem
  obtain ⟨θ, hθ, hθz⟩ := hmem
  refine ⟨(θ + Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith [hθ.1]) (by positivity)
  · exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [hθ.2])
  · have heq : 2 * Real.pi * ((θ + Real.pi) / (2 * Real.pi)) - Real.pi = θ := by
      field_simp
      ring
    rwa [heq]

theorem norm_sq_le_boundary_energy_of_circle_anchor
    {u : ℂ → F} {C : ℝ≥0} (hu : LipschitzWith C u) (p : F)
    (hanchor : u (circleMap 0 1 (-Real.pi)) = p)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖u z - p‖ ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t‖ ^ 2 := by
  let b : ℝ → F := fun t => u (circleMap 0 1 (2 * Real.pi * t - Real.pi))
  have hb : LipschitzWith (C * ⟨2 * Real.pi, by positivity⟩) b :=
    hu.comp lipschitz_circle_parameter
  have hb0 : b 0 = p := by simpa only [b, mul_zero, zero_sub] using hanchor
  obtain ⟨t, ht, htz⟩ := exists_unit_circle_parameter hz
  have he := norm_sub_start_sq_le_integral_deriv_sq hb ht
  rw [hb0] at he
  simpa only [b, htz] using he

theorem integral_norm_sq_le_boundary_energy_of_circle_anchor
    {u : ℂ → F} {C : ℝ≥0} (hu : LipschitzWith C u) (p : F)
    (hanchor : u (circleMap 0 1 (-Real.pi)) = p) :
    (∫ t in Icc (0 : ℝ) 1,
      ‖u (circleMap 0 1 (2 * Real.pi * t - Real.pi)) - p‖ ^ 2) ≤
      ∫ t in Icc (0 : ℝ) 1,
        ‖deriv (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t‖ ^ 2 := by
  let b : ℝ → F := fun t => u (circleMap 0 1 (2 * Real.pi * t - Real.pi))
  have hb : LipschitzWith (C * ⟨2 * Real.pi, by positivity⟩) b :=
    hu.comp lipschitz_circle_parameter
  have hb0 : b 0 = p := by simpa only [b, mul_zero, zero_sub] using hanchor
  have he := integral_norm_sub_start_sq_le_integral_deriv_sq hb
  rw [hb0] at he
  exact he

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/CircleAnchor.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ChartDistance/InverseMetric.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {V E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private theorem mfderiv_apply_mfderiv_symm
    (ψ : OpenPartialHomeomorph V M)
    (hψ : ContMDiffOn 𝓘(ℝ, V) I 1 ψ ψ.source)
    (hψsymm : ContMDiffOn I 𝓘(ℝ, V) 1 ψ.symm ψ.target)
    {y : V} (hy : y ∈ ψ.source) (v : TangentSpace I (ψ y)) :
    mfderiv 𝓘(ℝ, V) I ψ y (mfderiv I 𝓘(ℝ, V) ψ.symm (ψ y) v) = v := by
  have hforward : MDifferentiableAt 𝓘(ℝ, V) I ψ y :=
    (hψ.contMDiffAt (ψ.open_source.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hbackward : MDifferentiableAt I 𝓘(ℝ, V) ψ.symm (ψ y) :=
    (hψsymm.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hy))).mdifferentiableAt
      one_ne_zero
  have heq : (ψ : V → M) ∘ (ψ.symm : M → V) =ᶠ[𝓝 (ψ y)] id := by
    filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hy)] with p hp
    exact ψ.right_inv hp
  have hchain := mfderiv_comp_apply_of_eq (I := I) (I' := 𝓘(ℝ, V)) (I'' := I)
    (x := ψ y) hforward hbackward (ψ.left_inv hy) v
  rw [heq.mfderiv_eq, mfderiv_id] at hchain
  exact hchain.symm

variable [IsManifold I ∞ M]

theorem mul_norm_mfderiv_symm_sq_le
    (g : SmoothRiemannianMetric I M) (ψ : OpenPartialHomeomorph V M)
    (hψ : ContMDiffOn 𝓘(ℝ, V) I 1 ψ ψ.source)
    (hψsymm : ContMDiffOn I 𝓘(ℝ, V) 1 ψ.symm ψ.target)
    {y : V} (hy : y ∈ ψ.source) {m : ℝ}
    (hbound : ∀ ξ : V, m * ‖ξ‖ ^ 2 ≤
      g.inner (ψ y) (mfderiv 𝓘(ℝ, V) I ψ y ξ) (mfderiv 𝓘(ℝ, V) I ψ y ξ))
    (v : TangentSpace I (ψ y)) :
    m * @norm V _ (mfderiv I 𝓘(ℝ, V) ψ.symm (ψ y) v) ^ 2 ≤ g.inner (ψ y) v v := by
  have h := hbound (mfderiv I 𝓘(ℝ, V) ψ.symm (ψ y) v)
  rwa [mfderiv_apply_mfderiv_symm ψ hψ hψsymm hy v] at h

theorem norm_mfderiv_symm_le_inv_sqrt_mul
    (g : SmoothRiemannianMetric I M) (ψ : OpenPartialHomeomorph V M)
    (hψ : ContMDiffOn 𝓘(ℝ, V) I 1 ψ ψ.source)
    (hψsymm : ContMDiffOn I 𝓘(ℝ, V) 1 ψ.symm ψ.target)
    {y : V} (hy : y ∈ ψ.source) {m : ℝ} (hm : 0 < m)
    (hbound : ∀ ξ : V, m * ‖ξ‖ ^ 2 ≤
      g.inner (ψ y) (mfderiv 𝓘(ℝ, V) I ψ y ξ) (mfderiv 𝓘(ℝ, V) I ψ y ξ))
    (v : TangentSpace I (ψ y)) :
    @norm V _ (mfderiv I 𝓘(ℝ, V) ψ.symm (ψ y) v) ≤
      (Real.sqrt m)⁻¹ * Real.sqrt (g.inner (ψ y) v v) := by
  let w : V := mfderiv I 𝓘(ℝ, V) ψ.symm (ψ y) v
  change ‖w‖ ≤ (Real.sqrt m)⁻¹ * Real.sqrt (g.inner (ψ y) v v)
  have hsq : m * ‖w‖ ^ 2 ≤ g.inner (ψ y) v v :=
    mul_norm_mfderiv_symm_sq_le g ψ hψ hψsymm hy hbound v
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul hm.le, Real.sqrt_sq_eq_abs, abs_norm] at hs
  calc
    ‖w‖ ≤ Real.sqrt (g.inner (ψ y) v v) / Real.sqrt m :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hm)).mpr (by simpa only [mul_comm] using hs)
    _ = (Real.sqrt m)⁻¹ * Real.sqrt (g.inner (ψ y) v v) := by ring

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ChartDistance/InverseMetric.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CurveEnergy/Chart.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Filter Set MeasureTheory Metric Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_lipschitzOnWith_comp_of_contMDiffOn_of_isCompact
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → F} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f U)
    {X : Type*} [PseudoMetricSpace X] {γ : X → M} {K : ℝ≥0}
    (hγ : ∀ s t, riemannianEDistOf g (γ s) (γ t) ≤ (K : ℝ≥0∞) * edist s t)
    {S : Set X} (hS : IsCompact S) (hγU : MapsTo γ S U) :
    ∃ L : ℝ≥0, LipschitzOnWith L (f ∘ γ) S := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, F) : F → Type _) :=
    ⟨(riemannianMetricVectorSpace F).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (TangentSpace 𝓘(ℝ, F) : F → Type _) :=
    ⟨(riemannianMetricVectorSpace F).inner,
      (riemannianMetricVectorSpace F).contMDiff.continuous, fun _ _ _ => rfl⟩
  have hγLip : LipschitzWith K γ := hγ
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  intro t ht
  have hft := (hf (γ t) (hγU ht)).contMDiffAt (hU.mem_nhds (hγU ht))
  obtain ⟨C, V, hV, hCV⟩ := hft.exists_lipschitzOnWith
  refine ⟨C * K, γ ⁻¹' V, nhdsWithin_le_nhds (hγLip.continuous.continuousAt hV), ?_⟩
  intro x hx y hy
  exact (hCV hx hy).trans ((mul_le_mul_right (hγLip x y) (C : ℝ≥0∞)).trans_eq (by
    rw [ENNReal.coe_mul, mul_assoc]))

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {V E M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem mul_norm_deriv_symm_comp_sq_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : OpenPartialHomeomorph V M)
    (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) 1 ψ ψ.source)
    (hψsymm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) 1 ψ.symm ψ.target)
    {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t)
    (ht : γ t ∈ ψ.target) {m : ℝ}
    (hbound : ∀ ξ : V, m * ‖ξ‖ ^ 2 ≤
      g.inner (ψ (ψ.symm (γ t)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (ψ.symm (γ t)) ξ)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (ψ.symm (γ t)) ξ)) :
    m * ‖deriv ((ψ.symm : M → V) ∘ γ) t‖ ^ 2 ≤ (riemannianCurveSpeed g γ t) ^ 2 := by
  have hψmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) ψ.symm (γ t) :=
    (hψsymm.contMDiffAt (ψ.open_target.mem_nhds ht)).mdifferentiableAt one_ne_zero
  have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))
    (I'' := 𝓘(ℝ, V)) t hψmd hγ (1 : ℝ)
  have hcoordD : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ((ψ.symm : M → V) ∘ γ) t (1 : ℝ) =
      deriv ((ψ.symm : M → V) ∘ γ) t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := (ψ.symm : M → V) ∘ γ) (x := t)
  have hder := hcoordD.symm.trans hchain
  have hmetric := mul_norm_mfderiv_symm_sq_le g ψ hψ hψsymm (ψ.map_target ht) hbound
  rw [ψ.right_inv ht] at hmetric
  have h := hmetric (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1)
  have hspeed : (riemannianCurveSpeed g γ t) ^ 2 =
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1) :=
    Real.sq_sqrt (metric_inner_self_nonneg g _ _)
  rw [hspeed]
  rw [hder]
  exact h

variable [FiniteDimensional ℝ E] [T3Space M]

theorem ae_mul_norm_deriv_symm_comp_sq_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : OpenPartialHomeomorph V M)
    (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) 1 ψ ψ.source)
    (hψsymm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) 1 ψ.symm ψ.target)
    {S : Set V} (hS : S ⊆ ψ.source) {m : ℝ}
    (hbound : ∀ y ∈ S, ∀ ξ : V, m * ‖ξ‖ ^ 2 ≤
      g.inner (ψ y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y ξ)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y ξ))
    {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    {s : Set ℝ} (hs : MeasurableSet s) (himage : MapsTo γ s (ψ '' S)) :
    ∀ᵐ t ∂volume.restrict s,
      m * ‖deriv ((ψ.symm : M → V) ∘ γ) t‖ ^ 2 ≤ (riemannianCurveSpeed g γ t) ^ 2 := by
  filter_upwards [ae_restrict_mem hs,
    ae_restrict_of_ae (s := s) (ae_mdifferentiableAt_riemannian_curve g hγ)] with t ht hdt
  obtain ⟨y, hy, hyt⟩ := himage ht
  have htarget : γ t ∈ ψ.target := hyt ▸ ψ.map_source (hS hy)
  apply mul_norm_deriv_symm_comp_sq_le g ψ hψ hψsymm hdt htarget
  have hcoord : ψ.symm (γ t) = y := by rw [← hyt, ψ.left_inv (hS hy)]
  intro ξ
  convert hbound y hy ξ using 1
  rw [hcoord]

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CurveEnergy/Chart.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/HomogeneousRegularity.lean ======
section


noncomputable section

open Bundle Manifold DifferentialGeometry Set
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

abbrev plateauCoordinateSpace := EuclideanSpace ℝ (Fin 3)

def plateauOpenCube : Set plateauCoordinateSpace := {y | ∀ i, |y i| < 1}
def plateauClosedCube : Set plateauCoordinateSpace := {y | ∀ i, |y i| ≤ 1}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]


def plateauChartCoefficient (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : OpenPartialHomeomorph plateauCoordinateSpace M) (i j : Fin 3)
    (y : plateauCoordinateSpace) : ℝ :=
  g.inner (ψ y)
    (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y (EuclideanSpace.single i (1 : ℝ)))
    (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y (EuclideanSpace.single j (1 : ℝ)))




def HomogeneouslyRegularMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∃ m A : ℝ, 0 < m ∧ m ≤ A ∧
    ∃ ψ : M → OpenPartialHomeomorph plateauCoordinateSpace M,
      (∀ p, plateauClosedCube ⊆ (ψ p).source ∧ ψ p 0 = p ∧
        ContMDiffOn 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ∞ (ψ p) (ψ p).source ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, plateauCoordinateSpace) ∞ (ψ p).symm (ψ p).target ∧
        ∀ y ∈ plateauOpenCube, ∀ ξ : plateauCoordinateSpace,
          m * ‖ξ‖ ^ 2 ≤ g.inner (ψ p y)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ) ∧
          g.inner (ψ p y)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ) ≤ A * ‖ξ‖ ^ 2) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p i j y, y ∈ plateauOpenCube →
        ‖iteratedFDeriv ℝ k (plateauChartCoefficient g (ψ p) i j) y‖ ≤ C



end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/HomogeneousRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ChartDistance/FirstExit.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem edist_comp_le_riemannianCurveELength_of_bound_on_path
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → F} {C : ℝ≥0} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f U)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hbound : ∀ t ∈ Ioo a b, ∀ v : TangentSpace 𝓘(ℝ, E) (γ t),
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ t) v : F)‖ ≤
        C * Real.sqrt (g.inner (γ t) v v)) :
    edist (f (γ a)) (f (γ b)) ≤ (C : ℝ≥0∞) * riemannianCurveELength g γ a b := by
  have hη : ContDiffOn ℝ 1 (f ∘ γ) (Icc a b) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp hγ hγU)
  have hh := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hη hab
  rw [← edist_eq_enorm_sub, edist_comm] at hh
  apply hh.trans
  unfold riemannianCurveELength riemannianCurveSpeed
  rw [← restrict_Ioo_eq_restrict_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htIcc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hγt := (hγ t htIcc).contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  have hft := (hf (γ t) (hγU htIcc)).contMDiffAt (hU.mem_nhds (hγU htIcc))
  have hD := mfderiv_comp t (hft.mdifferentiableAt one_ne_zero)
    (hγt.mdifferentiableAt one_ne_zero)
  have hder : deriv (f ∘ γ) t =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ t))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) := by
    rw [mfderiv_eq_fderiv] at hD
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (γ t))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) hD
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
  rw [hder]
  have hb := ENNReal.ofReal_le_ofReal
    (hbound t ht (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)))
  simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm] using hb

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Filter Set MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem mapsTo_chart_ball_of_riemannianCurveELength_lt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : OpenPartialHomeomorph F M)
    {R : ℝ} (hR : 0 < R) (hsource : closedBall (0 : F) R ⊆ ψ.source)
    (hψinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) 1 ψ.symm ψ.target)
    {C : ℝ≥0}
    (hbound : ∀ y ∈ ψ '' ball (0 : F) R, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ψ.symm y v : F)‖ ≤
        C * Real.sqrt (g.inner y v v))
    {γ : ℝ → M} {b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 b))
    (hstart : γ 0 = ψ 0)
    (hshort : (C : ℝ≥0∞) * riemannianCurveELength g γ 0 b < ENNReal.ofReal R) :
    MapsTo γ (Icc 0 b) (ψ '' ball (0 : F) R) := by
  let U := ψ '' ball (0 : F) R
  let K := ψ '' closedBall (0 : F) R
  have hsub : ball (0 : F) R ⊆ ψ.source := ball_subset_closedBall.trans hsource
  have hU : IsOpen U := ψ.isOpen_image_of_subset_source isOpen_ball hsub
  have hK : IsClosed K :=
    ((isCompact_closedBall (0 : F) R).image_of_continuousOn
      (ψ.continuousOn.mono hsource)).isClosed
  have hUK : U ⊆ K := image_mono ball_subset_closedBall
  have h0 : γ 0 ∈ U := hstart ▸ mem_image_of_mem ψ (mem_ball_self hR)
  intro q hq
  by_contra hqU
  have hqpos : 0 < q := lt_of_le_of_ne hq.1 (by
    intro heq
    exact hqU (heq ▸ h0))
  obtain ⟨t, ht, hbefore, hfront⟩ :=
    DifferentialGeometry.exists_first_exit_frontier_of_not_mem_interior hqpos
      (hγ.continuousOn.mono (Icc_subset_Icc le_rfl hq.2))
      (hU.interior_eq ▸ h0) (by simpa only [hU.interior_eq] using hqU)
  have hbeforeU : ∀ s ∈ Ico (0 : ℝ) t, γ s ∈ U := by
    simpa only [hU.interior_eq] using hbefore
  have htK : γ t ∈ K :=
    closure_minimal hUK hK (frontier_subset_closure hfront)
  have htNot : γ t ∉ U := by
    simpa only [hU.interior_eq] using hfront.2
  obtain ⟨x, hx, hxt⟩ := htK
  have hxsource : x ∈ ψ.source := hsource hx
  have hxtarget : γ t ∈ ψ.target := hxt ▸ ψ.map_source hxsource
  have hxnorm : ‖x‖ = R := by
    have hle : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hge : R ≤ ‖x‖ := le_of_not_gt (fun hlt =>
      htNot ⟨x, by simpa only [mem_ball, dist_zero_right] using hlt, hxt⟩)
    exact le_antisymm hle hge
  have hmaps : MapsTo γ (Icc 0 t) ψ.target := by
    intro s hs
    by_cases hst : s = t
    · simpa only [hst] using hxtarget
    · obtain ⟨y, hy, hyγ⟩ := hbeforeU s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
      exact hyγ ▸ ψ.map_source (hsub hy)
  have hdisp := edist_comp_le_riemannianCurveELength_of_bound_on_path g ψ.open_target
    hψinv ht.1.le (hγ.mono (Icc_subset_Icc le_rfl (ht.2.trans hq.2))) hmaps
    (fun s hs => hbound (γ s) (hbeforeU s ⟨hs.1.le, hs.2⟩))
  have heq : edist (ψ.symm (γ 0)) (ψ.symm (γ t)) = ENNReal.ofReal R := by
    rw [hstart, ψ.left_inv (hsource (mem_closedBall_self hR.le)), ← hxt,
      ψ.left_inv hxsource, edist_dist, dist_zero_left, hxnorm]
  rw [heq] at hdisp
  have hlen : riemannianCurveELength g γ 0 t ≤ riemannianCurveELength g γ 0 b :=
    lintegral_mono' (Measure.restrict_mono_set volume
      (Icc_subset_Icc le_rfl (ht.2.trans hq.2))) (fun _ => le_rfl)
  exact (not_lt_of_ge (hdisp.trans (mul_le_mul_right hlen _))) hshort

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Filter Set MeasureTheory Metric Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem mem_chart_ball_of_riemannianEDistOf_lt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : OpenPartialHomeomorph F M)
    {R : ℝ} (hR : 0 < R) (hsource : closedBall (0 : F) R ⊆ ψ.source)
    (hψinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) 1 ψ.symm ψ.target)
    {C : ℝ≥0} (hC : 0 < C)
    (hbound : ∀ y ∈ ψ '' ball (0 : F) R, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ψ.symm y v : F)‖ ≤
        C * Real.sqrt (g.inner y v v))
    {q : M} (hq : riemannianEDistOf g (ψ 0) q < ENNReal.ofReal R / C) :
    q ∈ ψ '' ball (0 : F) R := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hq
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hshort : (C : ℝ≥0∞) * riemannianCurveELength g γ 0 1 < ENNReal.ofReal R := by
    rw [riemannianCurveELength_eq_pathELength]
    have h := (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.coe_ne_top)).mp hlen
    simpa only [mul_comm] using h
  have hmaps := mapsTo_chart_ball_of_riemannianCurveELength_lt
    g ψ hR hsource hψinv hbound hγ hγ0 hshort
  simpa only [hγ1] using hmaps (right_mem_Icc.mpr zero_le_one)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem edist_chart_symm_center_le_riemannianEDistOf
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : OpenPartialHomeomorph F M)
    {R : ℝ} (hR : 0 < R) (hsource : closedBall (0 : F) R ⊆ ψ.source)
    (hψinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) 1 ψ.symm ψ.target)
    {C : ℝ≥0} (hC : 0 < C)
    (hbound : ∀ y ∈ ψ '' ball (0 : F) R, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ψ.symm y v : F)‖ ≤
        C * Real.sqrt (g.inner y v v))
    {q : M} (hq : riemannianEDistOf g (ψ 0) q < ENNReal.ofReal R / C) :
    edist (ψ.symm q) (0 : F) ≤ (C : ℝ≥0∞) * riemannianEDistOf g (ψ 0) q := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  by_contra hn
  have hgap : riemannianEDistOf g (ψ 0) q < edist (ψ.symm q) (0 : F) / C := by
    apply (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.coe_ne_top)).mpr
    simpa only [mul_comm] using lt_of_not_ge hn
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt (lt_min hq hgap)
  have hshort : (C : ℝ≥0∞) * riemannianCurveELength g γ 0 1 < ENNReal.ofReal R := by
    rw [riemannianCurveELength_eq_pathELength]
    have h := (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.coe_ne_top)).mp
      (lt_of_lt_of_le hlen (min_le_left _ _))
    simpa only [mul_comm] using h
  have hmaps := mapsTo_chart_ball_of_riemannianCurveELength_lt
    g ψ hR hsource hψinv hbound hγ hγ0 hshort
  have htarget : MapsTo γ (Icc 0 1) ψ.target := by
    intro t ht
    obtain ⟨x, hx, hxeq⟩ := hmaps ht
    exact hxeq ▸ ψ.map_source (hsource (ball_subset_closedBall hx))
  have hdisp := edist_comp_le_riemannianCurveELength_of_bound_on_path g ψ.open_target
    hψinv zero_le_one hγ htarget
    (fun t ht => hbound (γ t) (hmaps ⟨ht.1.le, ht.2.le⟩))
  have hstart := ψ.left_inv (hsource (mem_closedBall_self hR.le))
  rw [hγ0, hγ1, hstart, edist_comm] at hdisp
  have hstrict : (C : ℝ≥0∞) * riemannianCurveELength g γ 0 1 < edist (ψ.symm q) (0 : F) := by
    rw [riemannianCurveELength_eq_pathELength]
    have h := (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.coe_ne_top)).mp
      (lt_of_lt_of_le hlen (min_le_right _ _))
    simpa only [mul_comm] using h
  exact (not_lt_of_ge hdisp) hstrict

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ChartDistance/FirstExit.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/HomogeneousChart.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Filter Set MeasureTheory Metric Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem mem_chart_ball_and_norm_symm_le_of_metric_lower_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : OpenPartialHomeomorph plateauCoordinateSpace M)
    (hsource : plateauClosedCube ⊆ ψ.source)
    (hψ : ContMDiffOn 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ∞ ψ ψ.source)
    (hψinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, plateauCoordinateSpace) ∞ ψ.symm ψ.target)
    {m R : ℝ} (hm : 0 < m) (hR : 0 < R) (hR1 : R < 1)
    (hlower : ∀ y ∈ plateauOpenCube, ∀ ξ : plateauCoordinateSpace,
      m * ‖ξ‖ ^ 2 ≤ g.inner (ψ y)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ))
    {q : M} (hq : riemannianEDistOf g (ψ 0) q < ENNReal.ofReal (R * Real.sqrt m)) :
    q ∈ ψ '' ball (0 : plateauCoordinateSpace) R ∧
      ENNReal.ofReal ‖ψ.symm q‖ ≤
        ENNReal.ofReal (Real.sqrt m)⁻¹ * riemannianEDistOf g (ψ 0) q := by
  have hball : closedBall (0 : plateauCoordinateSpace) R ⊆ plateauOpenCube := by
    intro y hy i
    have hn : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hy
    have hi : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    exact hi.trans_lt (hn.trans_lt hR1)
  have hsrc : closedBall (0 : plateauCoordinateSpace) R ⊆ ψ.source :=
    fun y hy => hsource (fun i => (hball hy i).le)
  let C : ℝ≥0 := ⟨(Real.sqrt m)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg m)⟩
  have hC : 0 < C := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  have hbound : ∀ y ∈ ψ '' ball (0 : plateauCoordinateSpace) R,
      ∀ v : TangentSpace 𝓘(ℝ, E) y,
        @norm plateauCoordinateSpace _ (mfderiv 𝓘(ℝ, E)
          𝓘(ℝ, plateauCoordinateSpace) ψ.symm y v) ≤ C * Real.sqrt (g.inner y v v) := by
    rintro y ⟨x, hx, rfl⟩ v
    exact norm_mfderiv_symm_le_inv_sqrt_mul g ψ (hψ.of_le (by simp))
      (hψinv.of_le (by simp)) (hsrc (ball_subset_closedBall hx)) hm
      (hlower x (hball (ball_subset_closedBall hx))) v
  have hCeq : (C : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt m)⁻¹ := by
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (Real.sqrt_nonneg m))]
    rfl
  have hradius : ENNReal.ofReal R / C = ENNReal.ofReal (R * Real.sqrt m) := by
    rw [hCeq, ← ENNReal.ofReal_div_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hm))]
    congr 1
    simp only [div_inv_eq_mul]
  have hq' : riemannianEDistOf g (ψ 0) q < ENNReal.ofReal R / C := by
    rwa [hradius]
  refine ⟨mem_chart_ball_of_riemannianEDistOf_lt g ψ hR hsrc
    (hψinv.of_le (by simp)) hC hbound hq', ?_⟩
  have hd := edist_chart_symm_center_le_riemannianEDistOf g ψ hR hsrc
    (hψinv.of_le (by simp)) hC hbound hq'
  simpa only [edist_dist, dist_zero_right, hCeq] using hd

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Filter Set MeasureTheory Metric Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem mapsTo_chart_ball_of_lipschitz_curve_energy_lt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : OpenPartialHomeomorph plateauCoordinateSpace M)
    (hsource : plateauClosedCube ⊆ ψ.source)
    (hψ : ContMDiffOn 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ∞ ψ ψ.source)
    (hψinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, plateauCoordinateSpace) ∞ ψ.symm ψ.target)
    {m R : ℝ} (hm : 0 < m) (hR : 0 < R) (hR1 : R < 1)
    (hlower : ∀ y ∈ plateauOpenCube, ∀ ξ : plateauCoordinateSpace,
      m * ‖ξ‖ ^ 2 ≤ g.inner (ψ y)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ))
    {γ : ℝ → M} {K : ℝ≥0}
    (hγ : ∀ s t, riemannianEDistOf g (γ s) (γ t) ≤ (K : ℝ≥0∞) * edist s t)
    (hstart : γ 0 = ψ 0)
    (henergy : IntegrableOn (fun t => (riemannianCurveSpeed g γ t) ^ 2) (Icc 0 1))
    (hsmall : (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g γ t) ^ 2) < m * R ^ 2) :
    MapsTo γ (Icc 0 1) (ψ '' ball (0 : plateauCoordinateSpace) R) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal ‖ψ.symm (γ t)‖ ≤
        ENNReal.ofReal ((Real.sqrt m)⁻¹ *
          Real.sqrt (∫ s in Icc (0 : ℝ) 1, (riemannianCurveSpeed g γ s) ^ 2)) := by
  have hnonneg : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g γ t) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      riemannianEDistOf g (ψ 0) (γ t) ≤
        ENNReal.ofReal (Real.sqrt (∫ s in Icc (0 : ℝ) 1,
          (riemannianCurveSpeed g γ s) ^ 2)) := by
    have he := riemannianEDistOf_le_ofReal_sqrt_interval_energy g hγ ht.1
      (henergy.mono_set (Icc_subset_Icc le_rfl ht.2))
    rw [hstart] at he
    apply he.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    rw [sub_zero]
    calc
      _ ≤ 1 * ∫ s in Icc (0 : ℝ) t, (riemannianCurveSpeed g γ s) ^ 2 :=
        mul_le_mul_of_nonneg_right ht.2 (integral_nonneg fun _ => sq_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact setIntegral_mono_set henergy (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall (Icc_subset_Icc le_rfl ht.2))
  have hshort : Real.sqrt (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g γ t) ^ 2) <
      R * Real.sqrt m := by
    have hs := Real.sqrt_lt_sqrt hnonneg hsmall
    rw [Real.sqrt_mul hm.le, Real.sqrt_sq_eq_abs, abs_of_pos hR] at hs
    simpa only [mul_comm] using hs
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    mem_chart_ball_and_norm_symm_le_of_metric_lower_bound g ψ hsource hψ hψinv hm hR hR1
      hlower ((hend t ht).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
        (mul_pos hR (Real.sqrt_pos.mpr hm))).mpr hshort))
  refine ⟨fun t ht => (hmem t ht).1, ?_⟩
  intro t ht
  apply (hmem t ht).2.trans
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg m))]
  exact mul_le_mul_right (hend t ht) _

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Filter Set MeasureTheory Metric Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem chart_curve_energy_le_of_intrinsic_energy_lt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : OpenPartialHomeomorph plateauCoordinateSpace M)
    (hsource : plateauClosedCube ⊆ ψ.source)
    (hψ : ContMDiffOn 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ∞ ψ ψ.source)
    (hψinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, plateauCoordinateSpace) ∞ ψ.symm ψ.target)
    {m R : ℝ} (hm : 0 < m) (hR : 0 < R) (hR1 : R < 1)
    (hlower : ∀ y ∈ plateauOpenCube, ∀ ξ : plateauCoordinateSpace,
      m * ‖ξ‖ ^ 2 ≤ g.inner (ψ y)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ))
    {γ : ℝ → M} {K : ℝ≥0}
    (hγ : ∀ s t, riemannianEDistOf g (γ s) (γ t) ≤ (K : ℝ≥0∞) * edist s t)
    (hstart : γ 0 = ψ 0)
    (henergy : IntegrableOn (fun t => (riemannianCurveSpeed g γ t) ^ 2) (Icc 0 1))
    (hsmall : (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g γ t) ^ 2) < m * R ^ 2) :
    MapsTo γ (Icc 0 1) (ψ '' ball (0 : plateauCoordinateSpace) R) ∧
      (∃ L : ℝ≥0, LipschitzOnWith L (ψ.symm ∘ γ) (Icc 0 1)) ∧
      IntegrableOn (fun t => ‖deriv (ψ.symm ∘ γ) t‖ ^ 2) (Icc (0 : ℝ) 1) ∧
      m * (∫ t in Icc (0 : ℝ) 1, ‖deriv (ψ.symm ∘ γ) t‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g γ t) ^ 2 := by
  have hmaps := (mapsTo_chart_ball_of_lipschitz_curve_energy_lt
    g ψ hsource hψ hψinv hm hR hR1 hlower hγ hstart henergy hsmall).1
  have hball : ball (0 : plateauCoordinateSpace) R ⊆ plateauOpenCube := by
    intro y hy i
    have hn : ‖y‖ < R := by simpa only [mem_ball, dist_zero_right] using hy
    have hi : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    exact hi.trans_lt (hn.trans hR1)
  have hsrc : ball (0 : plateauCoordinateSpace) R ⊆ ψ.source :=
    fun y hy => hsource (fun i => (hball hy i).le)
  have htarget : MapsTo γ (Icc 0 1) ψ.target := by
    intro t ht
    obtain ⟨y, hy, hyt⟩ := hmaps ht
    exact hyt ▸ ψ.map_source (hsrc hy)
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_comp_of_contMDiffOn_of_isCompact
    g ψ.open_target (hψinv.of_le (by simp)) hγ isCompact_Icc htarget
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hdm : MemLp (deriv (ψ.symm ∘ γ)) 2 μ := by
    apply MemLp.of_bound (aestronglyMeasurable_deriv _ _) L
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ‖deriv (ψ.symm ∘ γ) t‖ ≤ L
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hL
  have hi : IntegrableOn (fun t => ‖deriv (ψ.symm ∘ γ) t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    hdm.norm.integrable_sq
  refine ⟨hmaps, ⟨L, hL⟩, hi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae (hi.const_mul m) henergy
    (ae_mul_norm_deriv_symm_comp_sq_le g ψ (hψ.of_le (by simp))
      (hψinv.of_le (by simp)) hsrc (fun y hy => hlower y (hball hy))
      hγ measurableSet_Icc hmaps)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/HomogeneousChart.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartFilling.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem diskMapEnergyDensity_comp_le_of_mfderiv_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ψ : V → M} {f : ℂ → V} {z : ℂ}
    {A : ℝ} (hψ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (f z))
    (hf : DifferentiableAt ℝ f z)
    (hA : ∀ ξ : V, g.inner (ψ (f z))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (f z) ξ)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (f z) ξ) ≤ A * ‖ξ‖ ^ 2) :
    diskMapEnergyDensity g (ψ ∘ f) z ≤
      A * ((‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2) / 2) := by
  have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (ψ ∘ f) z =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (f z)).comp (fderiv ℝ f z) := by
    rw [mfderiv_comp z hψ hf.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  have hdir (ξ : ℂ) : diskMapPartial (ψ ∘ f) z ξ =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (f z) (fderiv ℝ f z ξ) := by
    unfold diskMapPartial
    rw [hchain]
    rfl
  have h1 := hA (fderiv ℝ f z 1)
  have hI := hA (fderiv ℝ f z Complex.I)
  unfold diskMapEnergyDensity
  simp only [Function.comp_apply, hdir]
  nlinarith

theorem diskMapEnergyDensity_comp_chart_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : OpenPartialHomeomorph plateauCoordinateSpace M)
    (hsource : plateauClosedCube ⊆ ψ.source)
    (hψ : ContMDiffOn 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ∞ ψ ψ.source)
    {A : ℝ} (hA : ∀ y ∈ plateauOpenCube, ∀ ξ : plateauCoordinateSpace,
      g.inner (ψ y)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ) ≤ A * ‖ξ‖ ^ 2)
    {f : ℂ → plateauCoordinateSpace} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : f z ∈ plateauOpenCube) :
    diskMapEnergyDensity g (ψ ∘ f) z ≤
      A * ((‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2) / 2) := by
  have hzsource : f z ∈ ψ.source := hsource (fun i => (hz i).le)
  apply diskMapEnergyDensity_comp_le_of_mfderiv_bound g
    ((hψ.contMDiffAt (ψ.open_source.mem_nhds hzsource)).mdifferentiableAt (by simp)) hf
  exact hA (f z) hz

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

private theorem closedBall_half_subset_plateauOpenCube :
    closedBall (0 : plateauCoordinateSpace) (1 / 2) ⊆ plateauOpenCube := by
  intro x hx i
  have hn : ‖x‖ ≤ (1 / 2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact hi.trans_lt (hn.trans_lt (by norm_num))

private theorem integrable_plane_column_energy_of_lipschitz
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : ℂ → F} {C : ℝ≥0} (hf : LipschitzWith C f) :
    IntegrableOn (fun z => (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2) / 2)
      (closedBall (0 : ℂ) 1) := by
  borelize F
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) 1)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
  have hm (ξ : ℂ) : MemLp (fun z => fderiv ℝ f z ξ) 2
      (volume.restrict (closedBall (0 : ℂ) 1)) :=
    MemLp.of_bound (measurable_fderiv_apply_const ℝ f ξ).aestronglyMeasurable
      ((C : ℝ) * ‖ξ‖) (Eventually.of_forall fun z =>
        ((fderiv ℝ f z).le_opNorm ξ).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg ξ)))
  exact ((hm 1).norm.integrable_sq.add (hm Complex.I).norm.integrable_sq).div_const 2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_disk_filling_in_chart_of_boundary_norm_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : OpenPartialHomeomorph plateauCoordinateSpace M)
    (hsource : plateauClosedCube ⊆ ψ.source)
    (hψ : ContMDiffOn 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ∞ ψ ψ.source)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ y ∈ plateauOpenCube, ∀ ξ : plateauCoordinateSpace,
      g.inner (ψ y)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ) ≤ A * ‖ξ‖ ^ 2)
    {u : ℂ → plateauCoordinateSpace} {K : ℝ≥0} (hu : LipschitzWith K u)
    (hboundary : ∀ z : ℂ, ‖z‖ = 1 → ‖u z‖ ≤ 1 / 2) :
    ∃ w : C(closedDisk, M),
      (∃ C : ℝ≥0, ∀ z z', riemannianEDistOf g (w z) (w z') ≤ (C : ℝ≥0∞) * edist z z') ∧
      (∀ z : closedDisk, ‖(z : ℂ)‖ = 1 → w z = ψ (u z)) ∧
      (∀ z : closedDisk, ‖(z : ℂ)‖ ≤ 1 / 2 → w z = ψ 0) ∧
      IsCompact (ψ '' closedBall (0 : plateauCoordinateSpace) (1 / 2)) ∧
      MapsTo w univ (ψ '' closedBall (0 : plateauCoordinateSpace) (1 / 2)) ∧
      (∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension w) z) ≤
        (2 * Real.pi) * A * ((∫ t in Icc (0 : ℝ) 1,
          ‖u (circleMap 0 1 (2 * Real.pi * t - Real.pi))‖ ^ 2) +
          (1 / 4) * ∫ t in Icc (0 : ℝ) 1,
            ‖deriv (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t‖ ^ 2) := by
  have huK : ∀ z : ℂ, ‖z‖ = 1 → u z ∈ closedBall (0 : plateauCoordinateSpace) (1 / 2) := by
    intro z hz
    simpa only [mem_closedBall, dist_zero_right] using hboundary z hz
  have hp : (0 : plateauCoordinateSpace) ∈ closedBall 0 (1 / 2) :=
    mem_closedBall_self (by norm_num)
  have hseg : ∀ z : ℂ, ‖z‖ = 1 → segment ℝ (0 : plateauCoordinateSpace) (u z) ⊆
      closedBall 0 (1 / 2) :=
    fun z hz => (convex_closedBall 0 (1 / 2)).segment_subset hp (huK z hz)
  obtain ⟨f, ⟨Cf, hf⟩, houter, hinner, htarget, henergy⟩ :=
    Analysis.exists_lipschitz_retracted_disk_filling_energy_le hu 0 hp huK hseg
      (id : plateauCoordinateSpace → plateauCoordinateSpace)
      differentiable_id (L := 1) (by intro x; simp) (fun x hx => hx) (fun _ _ => rfl)
  have hmax : max (1 : ℝ) (((2 * Real.pi) ^ 2 * (1 / 2))⁻¹) = 1 := by
    apply max_eq_left
    apply inv_le_one_of_one_le₀
    nlinarith [Real.pi_gt_three]
  simp only [hmax, one_pow, mul_one, sub_zero] at henergy
  have hsub : closedBall (0 : plateauCoordinateSpace) (1 / 2) ⊆ ψ.source :=
    fun x hx => hsource (fun i => (closedBall_half_subset_plateauOpenCube hx i).le)
  have hψLip (x) (hx : x ∈ closedBall (0 : plateauCoordinateSpace) (1 / 2))
      (y) (hy : y ∈ closedBall (0 : plateauCoordinateSpace) (1 / 2)) :
      riemannianEDistOf g (ψ x) (ψ y) ≤ (Real.nnabs (Real.sqrt A) : ℝ≥0∞) * edist x y := by
    apply riemannian_edist_le_on_convex_source g ψ.open_source (hψ.of_le (by simp)) hsub
      (convex_closedBall 0 (1 / 2)) ?_ hx hy
    intro q hq ξ
    have hbound := hA q (closedBall_half_subset_plateauOpenCube hq) ξ
    have hs := Real.sqrt_le_sqrt hbound
    simpa only [Real.sqrt_mul hA0, Real.sqrt_sq_eq_abs, abs_norm,
      Real.coe_nnabs, abs_of_nonneg (Real.sqrt_nonneg A)] using hs
  let w : C(closedDisk, M) := ⟨fun z => ψ (f z),
    (hψ.continuousOn.comp_continuous (hf.continuous.comp continuous_subtype_val)
      (fun z => hsub (htarget z.property)))⟩
  have hwLip : ∀ z z' : closedDisk,
      riemannianEDistOf g (w z) (w z') ≤
        ((Real.nnabs (Real.sqrt A) * Cf : ℝ≥0) : ℝ≥0∞) * edist z z' := by
    intro z z'
    exact (hψLip (f z) (htarget z.property) (f z') (htarget z'.property)).trans
      ((mul_le_mul_right (hf z z') (Real.nnabs (Real.sqrt A) : ℝ≥0∞)).trans_eq (by
        rw [ENNReal.coe_mul, mul_assoc]
        rfl))
  have hE (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      diskExtension w =ᶠ[𝓝 z] (ψ ∘ f) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    change diskExtension w y = ψ (f y)
    exact diskExtension_coe w ⟨y, ball_subset_closedBall hy⟩
  refine ⟨w, ⟨_, hwLip⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change ψ (f z) = ψ (u z)
    rw [houter z hz.ge]
  · intro z hz
    change ψ (f z) = ψ 0
    rw [hinner z hz]
  · exact (isCompact_closedBall (0 : plateauCoordinateSpace) (1 / 2)).image_of_continuousOn
      (hψ.continuousOn.mono hsub)
  · intro z _
    exact mem_image_of_mem ψ (htarget z.property)
  · have hi := integrable_diskMapEnergyDensity g hwLip
    have hiE := integrable_plane_column_energy_of_lipschitz hf
    have hle : (∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension w) z) ≤
        A * ∫ z in closedBall (0 : ℂ) 1,
          (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2) / 2 := by
      rw [← integral_const_mul]
      apply integral_mono_ae hi (hiE.const_mul A)
      filter_upwards [ae_disk_interior, ae_restrict_of_ae hf.ae_differentiableAt] with z hz hd
      have heq := hE z hz
      have hed : diskMapEnergyDensity g (diskExtension w) z =
          diskMapEnergyDensity g (ψ ∘ f) z := by
        unfold diskMapEnergyDensity diskMapPartial
        rw [heq.mfderiv_eq, heq.eq_of_nhds]
        rfl
      rw [hed]
      exact diskMapEnergyDensity_comp_chart_le g ψ hsource hψ hA hd
        (closedBall_half_subset_plateauOpenCube (htarget (ball_subset_closedBall hz)))
    exact hle.trans ((mul_le_mul_of_nonneg_left henergy hA0).trans_eq (by ring))

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Filter Set MeasureTheory Metric Manifold
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_disk_filling_in_chart_of_intrinsic_boundary_energy_lt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : OpenPartialHomeomorph plateauCoordinateSpace M)
    (hsource : plateauClosedCube ⊆ ψ.source)
    (hψ : ContMDiffOn 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ∞ ψ ψ.source)
    (hψinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, plateauCoordinateSpace) ∞ ψ.symm ψ.target)
    {m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    (hlower : ∀ y ∈ plateauOpenCube, ∀ ξ : plateauCoordinateSpace,
      m * ‖ξ‖ ^ 2 ≤ g.inner (ψ y)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ))
    (hupper : ∀ y ∈ plateauOpenCube, ∀ ξ : plateauCoordinateSpace,
      g.inner (ψ y)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ)
        (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y ξ) ≤ A * ‖ξ‖ ^ 2)
    {u : ℂ → M} {K : ℝ≥0}
    (hu : ∀ z z', riemannianEDistOf g (u z) (u z') ≤ (K : ℝ≥0∞) * edist z z')
    (hanchor : u (circleMap 0 1 (-Real.pi)) = ψ 0)
    (henergy : IntegrableOn (fun t => (riemannianCurveSpeed g
      (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t) ^ 2) (Icc 0 1))
    (hsmall : (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
      (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t) ^ 2) < m / 4) :
    ∃ w : C(closedDisk, M),
      (∃ C : ℝ≥0, ∀ z z', riemannianEDistOf g (w z) (w z') ≤ (C : ℝ≥0∞) * edist z z') ∧
      (∀ z : closedDisk, ‖(z : ℂ)‖ = 1 → w z = u z) ∧
      (∀ z : closedDisk, ‖(z : ℂ)‖ ≤ 1 / 2 → w z = ψ 0) ∧
      IsCompact (ψ '' closedBall (0 : plateauCoordinateSpace) (1 / 2)) ∧
      MapsTo w univ (ψ '' closedBall (0 : plateauCoordinateSpace) (1 / 2)) ∧
      (∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension w) z) ≤
        (5 * Real.pi / 2) * (A / m) * ∫ t in Icc (0 : ℝ) 1,
          (riemannianCurveSpeed g
            (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t) ^ 2 := by
  let c : ℝ → ℂ := fun t => circleMap 0 1 (2 * Real.pi * t - Real.pi)
  let γ : ℝ → M := u ∘ c
  let P : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩
  have hc : LipschitzWith P c := by
    have hd (t : ℝ) : HasDerivAt c
        ((2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * t - Real.pi) * Complex.I)) t := by
      have ht : HasDerivAt (fun t : ℝ => 2 * Real.pi * t - Real.pi) (2 * Real.pi) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sub_const Real.pi
      exact (hasDerivAt_circleMap 0 1 (2 * Real.pi * t - Real.pi)).scomp
        (h := fun t : ℝ => 2 * Real.pi * t - Real.pi) t ht
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd t).differentiableAt)
    intro t
    change ‖deriv c t‖ ≤ 2 * Real.pi
    rw [(hd t).deriv]
    simp [abs_of_pos Real.pi_pos]
  have hγ : ∀ s t, riemannianEDistOf g (γ s) (γ t) ≤
      ((K * P : ℝ≥0) : ℝ≥0∞) * edist s t := by
    intro s t
    exact (hu (c s) (c t)).trans ((mul_le_mul_right (hc s t) (K : ℝ≥0∞)).trans_eq (by
      rw [ENNReal.coe_mul, mul_assoc]))
  have hstart : γ 0 = ψ 0 := by
    simpa only [γ, c, Function.comp_apply, mul_zero, zero_sub] using hanchor
  obtain ⟨hmaps, _, _, hcoordenergy⟩ := chart_curve_energy_le_of_intrinsic_energy_lt
    g ψ hsource hψ hψinv hm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hlower hγ hstart henergy (by
        norm_num only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
        change (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g γ t) ^ 2) < m * (1 / 4)
        simpa only [γ, c, Function.comp_def, div_eq_mul_inv, one_mul] using hsmall)
  have hcover (z : ℂ) (hz : ‖z‖ = 1) : ∃ t ∈ Icc (0 : ℝ) 1, c t = z := by
    have hmem : z ∈ range (circleMap 0 1) := by
      rw [range_circleMap, mem_sphere, dist_zero_right]
      simpa using hz
    rw [← (periodic_circleMap 0 1).image_Ioc Real.two_pi_pos (-Real.pi)] at hmem
    obtain ⟨θ, hθ, hθz⟩ := hmem
    refine ⟨(θ + Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [hθ.1]) (by positivity)
    · exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [hθ.2])
    · have heq : 2 * Real.pi * ((θ + Real.pi) / (2 * Real.pi)) - Real.pi = θ := by
        field_simp
        ring
      simpa only [c, heq] using hθz
  have hboundary : MapsTo u (sphere (0 : ℂ) 1) ψ.target := by
    intro z hz
    obtain ⟨t, ht, htz⟩ := hcover z (by simpa only [mem_sphere, dist_zero_right] using hz)
    obtain ⟨y, hy, hyt⟩ := hmaps ht
    have hs : y ∈ ψ.source := hsource (fun i => by
      have hi : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have hn : ‖y‖ < (1 / 2 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hy
      exact hi.trans (by linarith))
    have htarg : γ t ∈ ψ.target := hyt ▸ ψ.map_source hs
    simpa only [γ, Function.comp_apply, htz] using htarg
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_comp_of_contMDiffOn_of_isCompact
    g ψ.open_target (hψinv.of_le (by simp)) hu (isCompact_sphere (0 : ℂ) 1) hboundary
  obtain ⟨v, Kv, hv, hveq⟩ := hL.exists_lipschitz_extension
  have hvc : (fun t => v (c t)) = ψ.symm ∘ γ := by
    funext t
    exact (hveq (by simp only [mem_sphere, dist_zero_right, c, norm_circleMap_zero,
      abs_one])).symm
  have hvanchor : v (circleMap 0 1 (-Real.pi)) = 0 := by
    have he := congrFun hvc 0
    have h0 : (0 : plateauCoordinateSpace) ∈ ψ.source := hsource (fun _ => by simp)
    simpa only [c, mul_zero, zero_sub, Function.comp_apply, hstart, ψ.left_inv h0] using he
  have hvsmall : (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun s => v (c s)) t‖ ^ 2) < 1 / 4 := by
    rw [hvc]
    have hlt := hcoordenergy.trans_lt hsmall
    nlinarith
  have hvnorm (z : ℂ) (hz : ‖z‖ = 1) : ‖v z‖ ≤ 1 / 2 := by
    have h := Analysis.norm_sq_le_boundary_energy_of_circle_anchor hv 0 hvanchor hz
    simp only [sub_zero] at h
    nlinarith [norm_nonneg (v z)]
  obtain ⟨w, hwLip, hwtrace, hwinner, hwcompact, hwtarget, hwenergy⟩ :=
    exists_disk_filling_in_chart_of_boundary_norm_le g ψ hsource hψ hA hupper hv hvnorm
  refine ⟨w, hwLip, ?_, hwinner, hwcompact, hwtarget, ?_⟩
  · intro z hz
    rw [hwtrace z hz, ← hveq (by simpa only [mem_sphere, dist_zero_right] using hz)]
    exact ψ.right_inv (hboundary (by simpa only [mem_sphere, dist_zero_right] using hz))
  · have hgap := Analysis.integral_norm_sq_le_boundary_energy_of_circle_anchor hv 0 hvanchor
    simp only [sub_zero] at hgap
    have hscaled : (5 * Real.pi / 2) * A *
        (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun s => v (c s)) t‖ ^ 2) ≤
          (5 * Real.pi / 2) * (A / m) *
            ∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g γ t) ^ 2 := by
      have hcoord : (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun s => v (c s)) t‖ ^ 2) ≤
          (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g γ t) ^ 2) / m := by
        rw [hvc]
        exact (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hcoordenergy)
      apply (mul_le_mul_of_nonneg_left hcoord (mul_nonneg (by positivity) hA)).trans_eq
      ring
    apply (hwenergy.trans ?_).trans hscaled
    calc
      _ ≤ (2 * Real.pi) * A *
          ((∫ t in Icc (0 : ℝ) 1, ‖deriv (fun s => v (c s)) t‖ ^ 2) +
            (1 / 4) * ∫ t in Icc (0 : ℝ) 1, ‖deriv (fun s => v (c s)) t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hgap le_rfl)
          (mul_nonneg (by positivity) hA)
      _ = _ := by ring

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_uniform_disk_filling_of_intrinsic_boundary_energy_lt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (u : ℂ → M) (K : ℝ≥0),
        (∀ z z', riemannianEDistOf g (u z) (u z') ≤ (K : ℝ≥0∞) * edist z z') →
        IntegrableOn (fun t => (riemannianCurveSpeed g
          (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t) ^ 2) (Icc 0 1) →
        (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
          (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t) ^ 2) < ε →
        ∃ w : C(closedDisk, M),
          (∃ L : ℝ≥0, ∀ z z',
            riemannianEDistOf g (w z) (w z') ≤ (L : ℝ≥0∞) * edist z z') ∧
          (∀ z : closedDisk, ‖(z : ℂ)‖ = 1 → w z = u z) ∧
          (∀ z : closedDisk, ‖(z : ℂ)‖ ≤ 1 / 2 → w z = u (circleMap 0 1 (-Real.pi))) ∧
          ∃ S : Set M, IsCompact S ∧ MapsTo w univ S ∧
            (∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension w) z) ≤
              C * ∫ t in Icc (0 : ℝ) 1,
                (riemannianCurveSpeed g
                  (fun s => u (circleMap 0 1 (2 * Real.pi * s - Real.pi))) t) ^ 2 := by
  obtain ⟨m, A, hm, hmA, ψ, hψ, _⟩ := hregular
  have hA : 0 < A := hm.trans_le hmA
  refine ⟨m / 4, (5 * Real.pi / 2) * (A / m), by positivity, by positivity, ?_⟩
  intro u K hu henergy hsmall
  let p := u (circleMap 0 1 (-Real.pi))
  obtain ⟨w, hLip, htrace, hinner, hcompact, htarget, hbound⟩ :=
    exists_disk_filling_in_chart_of_intrinsic_boundary_energy_lt g (ψ p)
      (hψ p).1 (hψ p).2.2.1 (hψ p).2.2.2.1 hm hA.le
      (fun y hy ξ => ((hψ p).2.2.2.2 y hy ξ).1)
      (fun y hy ξ => ((hψ p).2.2.2.2 y hy ξ).2) hu (hψ p).2.1.symm henergy hsmall
  refine ⟨w, hLip, htrace, ?_, _, hcompact, htarget, hbound⟩
  intro z hz
  exact (hinner z hz).trans (hψ p).2.1

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartFilling.lean ======
