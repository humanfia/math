-- Adapted from: here:o082
import Submission.Lib.KirbyPants

/-! Local secant estimates and planar markings used in smoothing embedded pairs of pants. -/

namespace Submission.Lib.PantsSmoothing

open LeanEval.KnotTheory
open Submission.Lib.KirbyPants

/-- On a ball about a fold, every chord is controlled by the two adjacent linear
parts, and every convex combination of those parts has full rank. -/
def RegularSecantsAt (f : RealPlane → R3) (p : RealPlane) : Prop :=
  ∃ (r : ℝ) (L M : RealPlane →L[ℝ] R3), 0 < r ∧
    (∀ N ∈ segment ℝ L M, Function.Injective N) ∧
    ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
      f y - f x ∈ segment ℝ (L (y - x)) (M (y - x))

/-- The inner squares have half-side 1/4 at the two cuff centers. The outer
square has half-side 5. The map carries these closed regions to the labelled
rectangles of the PL model, hence also carries their rims. -/
def MatchesRectangles (e : RealPlane ≃ₜ RealPlane) : Prop :=
  e '' realRectangle (-9/4) (-7/4) (-1/4) (1/4) = realRectangle 1 2 1 2 ∧
  e '' realRectangle (7/4) (9/4) (-1/4) (1/4) = realRectangle 3 4 1 2 ∧
  e '' realRectangle (-5) 5 (-5) 5 = realRectangle 0 5 0 3

end Submission.Lib.PantsSmoothing
