import ChallengeDeps
import Submission.Helpers
import Submission.SphereTheorem.MorseDetour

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

theorem sphere_theorem [I.Boundaryless] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (_htor : cov.torsion = 0) (_hmet : IsMetricCompatible cov)
    (_hpinch : QuarterPinched cov) :
    Nonempty
      (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  let connected : ConnectedSpace M :=
    Submission.SphereTheorem.connectedSpace_of_simplyConnected
  let simplyConnected : SimplyConnectedSpace M := inferInstance
  letI : ConnectedSpace M := connected
  letI : MetricSpace M := Submission.SphereTheorem.metricSpace I M
  letI : IsRiemannianManifold I M :=
    Submission.SphereTheorem.isRiemannianManifold_metricSpace I M
  letI : SimplyConnectedSpace M := simplyConnected
  exact
    Submission.SphereTheorem.MorseDetour.DisconnectedCriticalOrbitData.sphereHomeomorph_of_two_le
      (I := I) (M := M) hdim cov _htor _hmet _hpinch

end Submission
