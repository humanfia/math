import ChallengeDeps
import Submission.Helpers
import Submission.Obl.ricci_flow_constant_curvature
import Submission.Obl.constant_curvature_sphere
import Submission.Obl.Root.MetricRegularity
open LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff Set VectorField CovariantDerivative Metric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]

namespace Submission

theorem differentiable_sphere_theorem [I.Boundaryless] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (_htor : cov.torsion = 0) (_hmet : IsMetricCompatible cov)
    (_hpinch : QuarterPinched cov) :
    Nonempty
      (M ≃ₘ⟮I, 𝓡 (Module.finrank ℝ E)⟯
        (sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1)) := by
  let g₀ : RiemannianMetric (fun x : M ↦ TangentSpace I x) := RiemannianBundle.g
  have hg₀ : ∀ (X Y : (x : M) → TangentSpace I x), CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      CMDiff ∞ (fun x : M ↦ g₀.inner x (X x) (Y x)) := by
    intro X Y hX hY
    have h : CMDiff ∞ (fun x : M ↦ inner ℝ (X x) (Y x)) := ContMDiff.inner_bundle hX hY
    exact h
  obtain ⟨g, cov', hg, hcov', htor', hmet', hK⟩ :=
    ricci_flow_constant_curvature g₀ hdim hg₀ cov inferInstance _htor _hmet _hpinch
  exact constant_curvature_sphere g hdim hg cov' hcov' htor' hmet' hK

end Submission
