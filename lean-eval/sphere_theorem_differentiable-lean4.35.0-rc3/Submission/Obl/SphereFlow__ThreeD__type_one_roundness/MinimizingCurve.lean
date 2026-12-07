import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GeodesicAssembly
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.SegmentRegularity

/-!
# The frozen statement of o121 at our manifold

`MinimizingCurveExists I M` (o121 `SphereFlow.Geodesic.minimizing_curve_exists` at `I, M`) holds
for compact connected Hausdorff boundaryless smooth manifolds: unit-speed metric segments are
regular (`SegmentRegularity.segmentRegular`), and the assembly `minimizingCurveExists_of_segmentRegular`
turns them into smooth unit-speed minimizing curves.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Manifold
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- o121's frozen statement at `I, M`. -/
theorem minimizingCurveExists : GeodesicInterfaces.MinimizingCurveExists I M :=
  minimizingCurveExists_of_segmentRegular (fun g hg => SegmentRegularity.segmentRegular g hg)

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
