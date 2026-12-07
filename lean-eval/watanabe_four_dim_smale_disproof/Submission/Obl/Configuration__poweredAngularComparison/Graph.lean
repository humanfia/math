import Submission.Obl.Configuration__poweredAngularComparison.PhysicalTraces
import Submission.Obl.Configuration__poweredAngularComparison.GraphCoordinates

/-! The eighteen-form of the interpolation in physical coordinates. -/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Submission.Lib TetrahedronIntegral TetrahedronDegree CubicalGraphStokes DiskGraphCalculus
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter NormedSpace
open scoped Topology ContDiff

noncomputable section

variable {p : SmoothLoop} (G : DirectionMap p) (w : Propagator p)

def graph := cylinderGraphForm (physicalForm G w) graphEdge

theorem graph_regular {x : Coords 19} (hx : (x 1,x 2) ∈ square) (hn : regular 3 x) :
    ContDiffAt ℝ ∞ (graph G w) x ∧ extDeriv (graph G w) x = 0 := by
  let a (e : Fin 6) := pull (graphEdge e) (ClutchingCylinder.pairForm (physicalForm G w))
  have h (e : Fin 6) := physicalForm_regular G w (z := graphEdge e x) hx (sub_ne_zero.mp (hn e)).symm
  have hs (e : Fin 6) : ContDiffAt ℝ ∞ (a e) x :=
    smoothAt_pull (h e).1 (smooth_graphEdge e).contDiffAt
  constructor
  · exact smooth_numbered finProdFinEquiv a hs
  · apply extDeriv_numberedEdgeWedge (n := 17) finProdFinEquiv a (fun e ↦ (hs e).differentiableAt (by simp))
    intro e
    exact closed_pull (smooth_graphEdge e).contDiffAt (h e).1 (h e).2

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem graph_comp (f : X → Coords 19) {x : X} (hf : DifferentiableAt ℝ f x) :
    (graph G w (f x)).compContinuousLinearMap (fderiv ℝ f x) =
      cylinderGraphForm (physicalForm G w) (fun j ↦ graphEdge j ∘ f) x := by
  exact (cylinderGraph_comp _ hf (fun j ↦ (smooth_graphEdge j).differentiable (by simp) _)).symm

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
