-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/Localization.lean.
import Submission.Lib.FramedHeatColumns
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.WeightedKernel

/-! # The public localization and its chart cutoffs -/

noncomputable section

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedHeatColumns
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {c : BoxCover I M} {f : Frame I M}

/-- Read the outer radius and the support condition of a localization in centered coordinates. -/
def chartCutoffsOfLocalization (L : Localization f c) : ChartCutoffs c f where
  inner := L.radius
  outer := L.target_support.choose
  inner_lt := L.radius_lt_one
  outer_lt := L.target_support.choose_spec.1
  χ i := ⟨L.weight i,(L.smooth_weight i).continuous⟩
  weights_smooth := L.smooth_weight
  weights_support := L.weight_support
  weights_range := L.weight_range
  weights_one := L.sum_sq
  κ := L.cutoff
  room i p hp z hz := by
    have hpbox : p ∈ box := box_ball ▸ mem_ball_zero_iff.mpr (hp.trans_lt L.radius_lt_one)
    apply mem_closedBall_zero_iff.mpr (L.target_support.choose_spec.2 i p _ hp ?_)
    change displacement f (c.chart i) p (chartPlace f (c.chart i) p z) ∈ tsupport ⇑L.cutoff
    simpa only [displacement_place f (c.smooth i) hpbox] using hz

theorem localization_kernel (L : Localization f c) (Q : OneForm I (M := M))
    (G : TwoForm I (M := M)) (i : Fin c.size) (t : ℝ) (x y : M) :
    Submission.Lib.FramedHeatColumns.kernel L Q G i t x y = (chartCutoffsOfLocalization L).kernel i Q G t x y := rfl

end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
