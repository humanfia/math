import ChallengeDeps
import Submission.HopfRinowExt.Compatibility
import Submission.HopfRinowExt.Metric

open scoped Bundle ContDiff Manifold
open Bundle Metric

namespace Submission.SphereTheorem

theorem nonempty_of_simplyConnected
    {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M] : Nonempty M :=
  inferInstance

theorem connectedSpace_of_simplyConnected
    {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M] : ConnectedSpace M :=
  inferInstance

theorem isContinuousRiemannianBundle_of_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := by
  rcases (inferInstance : IsContMDiffRiemannianBundle I ∞ E
    (fun x : M ↦ TangentSpace I x)).exists_contMDiff with ⟨metric, hsmooth, hmetric⟩
  exact ⟨metric, hsmooth.continuous, hmetric⟩

@[reducible]
noncomputable def metricSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    MetricSpace M := by
  let connected : ConnectedSpace M := inferInstance
  let continuousMetric := isContinuousRiemannianBundle_of_contMDiff (I := I) (M := M)
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    continuousMetric
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  letI : ConnectedSpace M := connected
  exact Submission.Metric.metricSpaceOfConnected M

theorem isRiemannianManifold_metricSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    letI : MetricSpace M := metricSpace I M
    IsRiemannianManifold I M := by
  letI : MetricSpace M := metricSpace I M
  exact ⟨fun _ _ ↦ rfl⟩

end Submission.SphereTheorem
