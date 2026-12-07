import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.BoundaryRotation

open Set Filter Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Comparing the disk chart with any chart containing its boundary leaves an
integer multiple of `4*pi` in the corrected connection integral. -/
theorem diskArea_mod_four_pi_connection (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {k : ℝ} (hP : PoissonFrameEquation cov v k)
    (φ ψ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
    (hD : parameterDisk ⊆ φ.source)
    (hψ : ∀ t, φ (Real.cos t, Real.sin t) ∈ ψ.target) :
    ∃ (δ : ℝ) (n : ℤ), (δ = 1 ∨ δ = -1) ∧
      k * diskArea (RiemannianBundle.g (E := TangentSpace I)) φ =
        δ * correctedFramePeriod cov (partialChartFrame ψ) v (partialChartRotation φ)
          (fun t => φ (Real.cos t, Real.sin t)) + 4 * Real.pi * (n : ℝ) := by
  let U : Set M := φ.target ∩ ψ.target
  have hU : IsOpen U := φ.open_target.inter ψ.open_target
  let s : SurfaceFrame (I := I) U := (partialChartFrame φ).restrict inter_subset_left
  let r : SurfaceFrame (I := I) U := (partialChartFrame ψ).restrict inter_subset_right
  let Z := partialChartRotation φ
  let γ : ℝ → M := fun t => φ (Real.cos t, Real.sin t)
  have hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U :=
    (contMDiffOn_partialChartRotation φ).mono inter_subset_left
  have hγ : ContMDiff 𝓘(ℝ) I ∞ γ := contMDiff_partialChartBoundary φ hD
  have hφ (t : ℝ) : γ t ∈ φ.target :=
    φ.map_source (hD (by simp [parameterDisk, Real.cos_sq_add_sin_sq]))
  have hγU (t : ℝ) : γ t ∈ U := ⟨hφ t, hψ t⟩
  have hp : Function.Periodic γ (2 * Real.pi) := by
    intro t
    simp only [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hvel (t : ℝ) : mfderiv 𝓘(ℝ) I γ t 1 = Z (γ t) :=
    partialChartRotation_boundary_velocity φ hD t
  have hne (t : ℝ) : Z (γ t) ≠ 0 := partialChartRotation_boundary_ne_zero φ hD t
  have hchord (t ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) Real.pi) : γ (t + ε) ≠ γ t :=
    diskBoundary_chords_ne (φ.toPartialEquiv.injOn.mono hD) t ε hε
  have hs := chart_frameLoop_turning_odd φ hγ hφ hp hvel hne hchord
    (contDiff_frameLoop hU s hZ hγ hγU)
  have hr := chart_frameLoop_turning_odd ψ hγ hψ hp hvel hne hchord
    (contDiff_frameLoop hU r hZ hγ hγU)
  obtain ⟨δ, n, hδ, he⟩ := correctedFramePeriod_mod_four_pi cov hdim hmet hU s r hZ hv
    hγ hγU hvel hne hs hr
  refine ⟨δ, n, hδ, ?_⟩
  rw [diskArea_eq_correctedFramePeriod φ cov hdim htor hmet hv hP hD]
  exact he

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
