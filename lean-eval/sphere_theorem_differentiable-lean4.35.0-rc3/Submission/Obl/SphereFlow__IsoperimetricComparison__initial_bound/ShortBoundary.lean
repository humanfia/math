import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.QuantizedBoundary

open Set Metric Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Compactness, quadratic normal charts, and the quantized corrected
connection period give the short-boundary comparison. -/
theorem shortBoundaryEstimate_of_poisson
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((RiemannianBundle.g (E := (TangentSpace I : M → Type _))).inner x)))
    (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {k : ℝ} (hk : 0 < k)
    (hP : PoissonFrameEquation cov v k) :
    ShortBoundaryEstimate (RiemannianBundle.g (E := (TangentSpace I : M → Type _))) k := by
  obtain ⟨R₀, C, hR₀, hC, hcharts⟩ := exists_uniform_normalCharts (I := I) (M := M) hdim
  let R : ℝ := min R₀ (1/(2*(C+1)))
  have hR : 0 < R := lt_min hR₀ (by positivity)
  have hRbound : R ≤ 1/(2*(C+1)) := min_le_right _ _
  have hprod : R*(2*(C+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hRbound
  have hRone : R ≤ 1 := by nlinarith [mul_nonneg hC hR.le]
  have hCR : C*R ≤ 1/2 := by nlinarith
  have hsmall : C*R^2 ≤ 1/2 := calc
    C*R^2 = (C*R)*R := by ring
    _ ≤ (1/2)*1 := mul_le_mul hCR hRone hR.le (by norm_num)
    _ = 1/2 := by norm_num
  have hnormal (x : M) : NormalChartAt (I := I) R C x :=
    (hcharts x).mono (min_le_left _ _) le_rfl
  apply shortBoundaryEstimate_of_quantized_flux _
    (C := 2*C*2^2 + 2*(4*Real.pi*(3*C))*2^3) (r := R/2) hk (by positivity) (by positivity)
  intro F hF hlength
  exact quantized_short_disk_area cov hg hdim htor hmet hv hk hP hR hC hsmall hnormal hF
    (by linarith)

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
