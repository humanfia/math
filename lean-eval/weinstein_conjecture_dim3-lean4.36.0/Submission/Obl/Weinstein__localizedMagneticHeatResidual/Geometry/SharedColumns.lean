-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/SharedColumns.lean.
import Submission.Lib.FramedHeatColumns
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.WeightedKernel

/-! # Identification of chart-localized columns with the shared heat kernel -/

noncomputable section
namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {c : BoxCover I M} {f : Frame I M}

theorem shared_displacement (e : OpenPartialHomeomorph BoxSpace M) (p q : BoxSpace) :
    Submission.Lib.FramedHeatColumns.displacement f e p q = displacement f e p q := rfl

def ChartCutoffs.toLocalization (l : ChartCutoffs c f) (h : 0 < l.inner) :
    Submission.Lib.FramedHeatColumns.Localization f c where
  radius := l.inner
  radius_pos := h
  radius_lt_one := l.inner_lt
  cutoff := l.κ
  weight i := l.χ i
  smooth_weight := l.weights_smooth
  weight_range := l.weights_range
  weight_support := l.weights_support
  sum_sq := l.weights_one
  target_support := by
    refine ⟨l.outer,l.outer_lt,?_⟩
    intro i p q hp hq
    have hpbox : p ∈ box := box_ball ▸ mem_ball_zero_iff.mpr (hp.trans_lt l.inner_lt)
    have hplace := place_displacement f (c.smooth i) hpbox q
    exact hplace ▸ mem_closedBall_zero_iff.mp (l.room i p hp hq)

theorem ChartCutoffs.toLocalization_kernel (l : ChartCutoffs c f) (h : 0 < l.inner)
    (Q : OneForm I (M := M)) (G : TwoForm I (M := M)) (i : Fin c.size) (u : ℝ) (x y : M) :
    Submission.Lib.FramedHeatColumns.kernel (l.toLocalization h) Q G i u x y =
      l.kernel i Q G u x y := rfl

end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
