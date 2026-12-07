import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.PartialChart
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FrameConnection

open Set Filter Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (SurfaceFrame frameConnection partialChartField_apply fderiv_comp_partialChart)

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

set_option backward.isDefEq.respectTransparency false in
lemma hasDerivAt_partialChart_circle {f : M → ℝ} (θ : ℝ)
    (hp : (Real.cos θ, Real.sin θ) ∈ φ.source)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (φ (Real.cos θ, Real.sin θ))) :
    HasDerivAt (fun t => f (φ (Real.cos t, Real.sin t)))
      (mvfderiv I f (φ (Real.cos θ, Real.sin θ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ))) θ := by
  have hφ := (φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hc : HasDerivAt (fun t => (Real.cos t, Real.sin t)) (-Real.sin θ, Real.cos θ) θ :=
    (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)
  have h := (hf.comp _ hφ).differentiableAt.hasFDerivAt.comp_hasDerivAt θ hc
  have he := fderiv_comp_partialChart φ hp hf (-Real.sin θ, Real.cos θ)
  rw [partialChartField_apply φ hp] at he
  exact he ▸ h

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

set_option backward.isDefEq.respectTransparency false in
theorem SurfaceFrame.hasDerivAt_circle_coordinates (s : SurfaceFrame (I := I) φ.target)
    (hdim : Module.finrank ℝ E = 2) (hmet : IsMetricCompatible cov)
    {W : (x : M) → TangentSpace I x}
    (hW : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (W x)) φ.target)
    (θ : ℝ) (hp : (Real.cos θ, Real.sin θ) ∈ φ.source) :
    let x := φ (Real.cos θ, Real.sin θ)
    let T := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ)
    HasDerivAt (fun t => inner ℝ (s.first (φ (Real.cos t, Real.sin t)))
      (W (φ (Real.cos t, Real.sin t))))
      (inner ℝ (s.first x) (cov W x T) + frameConnection cov s x T * inner ℝ (s.second x) (W x)) θ ∧
    HasDerivAt (fun t => inner ℝ (s.second (φ (Real.cos t, Real.sin t)))
      (W (φ (Real.cos t, Real.sin t))))
      (inner ℝ (s.second x) (cov W x T) - frameConnection cov s x T * inner ℝ (s.first x) (W x)) θ := by
  intro x T
  have hx := φ.map_source hp
  have h1 := contMDiffOn_inner_fields φ.open_target s.smooth_first hW
  have h2 := contMDiffOn_inner_fields φ.open_target s.smooth_second hW
  have hd1 := hasDerivAt_partialChart_circle φ θ hp
    ((h1.contMDiffAt (φ.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
  have hd2 := hasDerivAt_partialChart_circle φ θ hp
    ((h2.contMDiffAt (φ.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
  have hm1 := metricCompatible_on cov hmet φ.open_target s.smooth_first hW hx T
  have hm2 := metricCompatible_on cov hmet φ.open_target s.smooth_second hW hx T
  have hs := s.cov_first_second cov hdim hmet φ.open_target hx T
  rw [hs.1, real_inner_smul_left] at hm1
  rw [hs.2, real_inner_smul_left] at hm2
  constructor
  · convert hd1 using 1
    rw [hm1]
    ring
  · convert hd2 using 1
    rw [hm2]
    ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
