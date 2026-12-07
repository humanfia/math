import Submission.Obl.SphereFlow__surface_rounding.Complex.Transition
import Submission.Obl.SphereFlow__surface_rounding.Complex.ChartScale

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The metric scale of an isothermal chart determines the norm of its differential. -/
theorem IsothermalChart.norm_mvfderiv_sq (hdim : Module.finrank ℝ E = 2) {x : M}
    (C : IsothermalChart g₀ cov x) {y : M} (hy : y ∈ C.chart.source)
    (w : TangentSpace I y) :
    ‖mvfderiv I C.chart y w‖ ^ 2 = Real.exp (2 * C.conf y) * g₀.inner y w w := by
  obtain ⟨h11, h22, h12⟩ := C.f_orthonormal hy
  have hp := metric_parseval g₀ hdim h11 h22 h12 w w
  rw [C.mvfderiv_eq_frame hy, norm_sq_exp_complex_pair, ← hp]

/-- The logarithmic scale in the derivative of a holomorphic isothermal transition. -/
theorem isothermal_transition_scale (hdim : Module.finrank ℝ E = 2) {x₁ x₂ : M}
    (C₁ : IsothermalChart g₀ cov x₁) (C₂ : IsothermalChart g₀ cov x₂) {y : M}
    (hy₁ : y ∈ C₁.chart.source) (hy₂ : y ∈ C₂.chart.source)
    (hτ : DifferentiableAt ℂ (C₂.chart ∘ C₁.chart.symm) (C₁.chart y)) :
    deriv (C₂.chart ∘ C₁.chart.symm) (C₁.chart y) ≠ 0 ∧
    Real.log ‖deriv (C₂.chart ∘ C₁.chart.symm) (C₁.chart y)‖ = C₂.conf y - C₁.conf y := by
  obtain ⟨h11, h22, h12⟩ := C₁.f_orthonormal hy₁
  have hC₁ : mvfderiv I C₁.chart y (C₁.f₁ y) = (Real.exp (C₁.conf y) : ℂ) := by
    rw [C₁.mvfderiv_eq_frame hy₁, h11, h12]
    simp
  have hn : ‖mvfderiv I C₂.chart y (C₁.f₁ y)‖ ^ 2 = Real.exp (2 * C₂.conf y) := by
    rw [C₂.norm_mvfderiv_sq hdim hy₂, h11, mul_one]
  exact log_deriv_transition_of_scale C₁.chart C₂.chart hy₁
    (C₁.conf y) (C₂.conf y) (C₁.f₁ y) hC₁ hn hτ

end Submission.Obl.SphereFlow__surface_rounding.Complex
