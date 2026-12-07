import Submission.Obl.SphereFlow__PoissonSurface__green_identity

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

open Submission.Obl.SphereFlow__PoissonSurface__green_identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The accepted Green identity makes the constant in the Poisson equation
the average curvature. The topological total-curvature value is a separate input. -/
theorem poisson_normalization_integral
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov)
    {μ : Measure M} [IsFiniteMeasure μ]
    (hchart : ∀ x₀ : M, ∃ (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E),
      ChartDatum I g x₀ ρ Q ∧
      Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
        ((Measure.addHaar : Measure E).restrict (extChartAt I x₀).target).withDensity
          (fun y => ENNReal.ofReal (ρ y)))
    {v K : M → ℝ} {k : ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hK : Integrable K μ)
    (hpoisson : LapPred I g cov v (fun x => K x - k)) :
    k * μ.real univ = ∫ x, K x ∂μ := by
  have hpair : PairPred I g (fun _ : M => (1 : ℝ)) v (fun _ => 0) := by
    intro x e₁ e₂ _ _ _
    simp [mvfderiv_const]
  have h := global_green hdim g hg cov htor hmet hchart contMDiff_const hv hpoisson hpair
  simp only [one_mul, integral_zero, neg_zero] at h
  rw [integral_sub hK (integrable_const k), integral_const] at h
  simpa only [smul_eq_mul, mul_comm] using (sub_eq_zero.mp h).symm

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
