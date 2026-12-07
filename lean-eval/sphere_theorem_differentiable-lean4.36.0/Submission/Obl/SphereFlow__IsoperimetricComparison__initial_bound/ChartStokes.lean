import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ChartFrame
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FramePoisson
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.DiskStokes

open Set Filter Bundle VectorField CovariantDerivative LeanEval.Geometry.SphereTheorem MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

noncomputable def chartDualCoeff (Z : (x : M) → TangentSpace I x)
    (a p : ℝ × ℝ) : ℝ :=
  inner ℝ (Z (φ p)) (partialChartField φ a (φ p))

theorem contDiffOn_chartDualCoeff {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) φ.target)
    (a : ℝ × ℝ) : ContDiffOn ℝ ∞ (chartDualCoeff φ Z a) φ.source := by
  exact ((contMDiffOn_inner_fields φ.open_target hZ (contMDiffOn_partialChartField φ a)).comp
    φ.contMDiffOn (fun _ hp => φ.map_source hp)).contDiffOn

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

theorem chartDualCoeff_curl (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) φ.target)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    fderiv ℝ (chartDualCoeff φ Z (0, 1)) p (1, 0) -
      fderiv ℝ (chartDualCoeff φ Z (1, 0)) p (0, 1) =
      metricCurl cov Z (φ p) (partialChartField φ (1, 0) (φ p))
        (partialChartField φ (0, 1) (φ p)) := by
  have hd (a : ℝ × ℝ) : MDifferentiableAt I 𝓘(ℝ)
      (fun x => inner ℝ (Z x) (partialChartField φ a x)) (φ p) :=
    ((contMDiffOn_inner_fields φ.open_target hZ (contMDiffOn_partialChartField φ a)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hp))).mdifferentiableAt (by simp)
  change fderiv ℝ ((fun x => inner ℝ (Z x) (partialChartField φ (0, 1) x)) ∘ φ) p (1, 0) -
    fderiv ℝ ((fun x => inner ℝ (Z x) (partialChartField φ (1, 0) x)) ∘ φ) p (0, 1) = _
  rw [fderiv_comp_partialChart φ hp (hd (0, 1)), fderiv_comp_partialChart φ hp (hd (1, 0))]
  have h := metricCurl_eq_exterior cov htor hmet φ.open_target hZ
    (contMDiffOn_partialChartField φ (1, 0)) (contMDiffOn_partialChartField φ (0, 1))
    (φ.map_source hp)
  rw [partialChartField_commute φ _ _ (φ.map_source hp), inner_zero_right, sub_zero] at h
  exact h

theorem chartPoisson_curl (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {k : ℝ} (hP : PoissonFrameEquation cov v k)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    fderiv ℝ (chartDualCoeff φ (poissonDual cov (partialChartFrame φ) v) (0, 1)) p (1, 0) -
      fderiv ℝ (chartDualCoeff φ (poissonDual cov (partialChartFrame φ) v) (1, 0)) p (0, 1) =
      k * Real.sqrt (diskGram (RiemannianBundle.g (E := TangentSpace I)) φ p (1, 0) (1, 0) *
        diskGram (RiemannianBundle.g (E := TangentSpace I)) φ p (0, 1) (0, 1) -
        diskGram (RiemannianBundle.g (E := TangentSpace I)) φ p (1, 0) (0, 1) ^ 2) := by
  rw [chartDualCoeff_curl φ cov htor hmet
    (contMDiffOn_poissonDual cov φ.open_target (partialChartFrame φ) hv) hp,
    metricCurl_poissonDual cov hdim htor hmet hv hP φ.open_target _ (φ.map_source hp),
    partialChartField_apply φ hp, partialChartField_apply φ hp, partialChartFrame_det φ hp]

/-- Stokes for the corrected connection form, with exactly the disk area in
the frozen comparison. -/
theorem diskArea_eq_chartPoisson_period (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {k : ℝ} (hP : PoissonFrameEquation cov v k)
    (hD : parameterDisk ⊆ φ.source) :
    k * diskArea (RiemannianBundle.g (E := TangentSpace I)) φ =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        chartDualCoeff φ (poissonDual cov (partialChartFrame φ) v) (1, 0)
          (Real.cos t, Real.sin t) * (-Real.sin t) +
        chartDualCoeff φ (poissonDual cov (partialChartFrame φ) v) (0, 1)
          (Real.cos t, Real.sin t) * Real.cos t := by
  have hs := contMDiffOn_poissonDual cov φ.open_target (partialChartFrame φ) hv
  have h := integral_disk_curl_local φ.open_source hD
    ((contDiffOn_chartDualCoeff φ hs (1, 0)).of_le (by simp))
    ((contDiffOn_chartDualCoeff φ hs (0, 1)).of_le (by simp))
  rw [← h]
  unfold diskArea
  rw [← integral_const_mul]
  apply setIntegral_congr_fun isCompact_parameterDisk.measurableSet
  intro p hp
  exact (chartPoisson_curl φ cov hdim htor hmet hv hP (hD hp)).symm

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
