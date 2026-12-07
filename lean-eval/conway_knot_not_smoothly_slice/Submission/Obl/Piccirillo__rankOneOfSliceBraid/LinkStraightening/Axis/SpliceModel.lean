-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SpliceModel.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarSplice
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.IntervalModel

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter Function LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- Realize an injective finite-affine clock on any bounded interval of the
vertical axis, with its original scalar parameter. -/
theorem realize_axial_interval (γ : ℝ → R3) {l r : ℝ} (lr : l < r) (cγ : Continuous γ)
    (inj : InjOn γ (Icc l r)) (poly : TraceFormulasOn γ (Icc l r)) :
    ∃ P : R3 ≃ₜ R3, AffineCharts P ∧ ∀ t ∈ Icc l r, P (axialPoint t) = γ t :=
  interval_trace_model lr γ cγ.continuousOn poly inj

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
