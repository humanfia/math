import Submission.Obl.SphereFlow__surface_rounding.Complex.Atlas
import Submission.Obl.SphereFlow__surface_rounding.Complex.IsothermalScale

open scoped Manifold ContDiff Topology ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Oppositely oriented isothermal charts give a holomorphic transition after conjugating
one coordinate, with logarithmic derivative equal to the difference of conformal scales. -/
theorem isothermal_anti_transition_scale (hdim : Module.finrank ℝ E = 2) {x₁ x₂ : M}
    (C₁ : IsothermalChart g₀ cov x₁) (C₂ : IsothermalChart g₀ cov x₂) {y : M}
    (hy₁ : y ∈ C₁.chart.source) (hy₂ : y ∈ C₂.chart.source)
    (hor : orientDet C₁ C₂ y < 0) :
    let τ : ℂ → ℂ := fun z => C₂.chart (C₁.chart.symm (conj z))
    DifferentiableAt ℂ τ (conj (C₁.chart y)) ∧
      deriv τ (conj (C₁.chart y)) ≠ 0 ∧
      Real.log ‖deriv τ (conj (C₁.chart y))‖ = C₂.conf y - C₁.conf y := by
  have hpos : 0 < orientDet C₁.conj C₂ y := by
    rw [orientDet_conj_left]
    exact neg_pos.mpr hor
  have hd := transition_differentiableAt hdim C₁.conj C₂ hy₁ hy₂ hpos
  exact ⟨hd, isothermal_transition_scale hdim C₁.conj C₂ hy₁ hy₂ hd⟩

end Submission.Obl.SphereFlow__surface_rounding.Complex
