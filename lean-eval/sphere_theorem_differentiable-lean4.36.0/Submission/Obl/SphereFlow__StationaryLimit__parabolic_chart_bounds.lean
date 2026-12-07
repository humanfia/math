import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.ScalarGradient

set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.StationaryLimit.parabolic_chart_bounds`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__StationaryLimit__parabolic_chart_bounds/`
belong to this obligation.
-/

open Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds in
theorem Submission.SphereFlow.StationaryLimit.parabolic_chart_bounds : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ (k : ℝ) (w : ℝ → M → ℝ), ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1} → (∀ t : ℝ, 0 < t → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) * (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) - mvfderiv I (w t) x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) - mvfderiv I (w t) x (cov Y x (Y x)))) - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t) → (∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x : M, |w t x| ≤ C) → (∀ x₀ : M, ∃ U ∈ nhds x₀, ∀ m : ℕ, ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ y ∈ U, ‖iteratedFDeriv ℝ m (fun z : E => w t ((extChartAt I x₀).symm z)) (extChartAt I x₀ y)‖ ≤ B ∧ ‖iteratedFDeriv ℝ m (fun z : E => deriv (fun s : ℝ => w s ((extChartAt I x₀).symm z)) t) (extChartAt I x₀ y)‖ ≤ B) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hcov _ _ k w hw hflow hbound
  let _ := hcov
  obtain ⟨e⟩ : Nonempty (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simpa using hdim.symm)
  have hscalar : ScalarInteriorEstimate E := scalarInteriorEstimate_transport e
    (scalarInteriorEstimate_of_gradientEstimate scalarGradientEstimate_R2)
  exact chart_bounds_of_scalarInteriorEstimate hscalar g₀ hg hdim cov k w hw hflow hbound
