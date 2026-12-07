import ChallengeDeps
import Submission.Helpers

open LeanEval.Geometry
open scoped Manifold ENNReal ContDiff
open Bundle

namespace Submission

theorem hopf_rinow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless]
    (M : Type*) [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [LocallyCompactSpace M] [ConnectedSpace M] :
    IsGeodesicallyComplete M ↔ CompleteSpace M := by
  constructor
  · intro hcomplete
    letI : MetricSpace M := Submission.Metric.metricSpaceOfConnected M
    let hglobal := Submission.Exponential.localOrbit_global_extension (I := I) hcomplete
    letI : ProperSpace M :=
      Submission.Properness.properSpaceOfGeodesicallyComplete hcomplete hglobal
    infer_instance
  · intro hcomplete
    letI : CompleteSpace M := hcomplete
    exact Submission.GeodesicExtension.completeSpace_isGeodesicallyComplete (I := I)

end Submission
