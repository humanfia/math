-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/PlaneFacts.lean.
-- Adapted from: here:o022
import Submission.Lib.LiftedPolyhedra

open Set Function Topology
open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

/-- The two planar facts used by the recognition proof. They can be supplied
by planar invariance of domain and the connectedness of punctured plane balls. -/
class PlaneFacts : Prop where
  openDisk {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
      {U : Set (EuclideanSpace ℝ (Fin 2))} (ho : IsOpen U) (f : U → M) :
      Continuous f → Injective f → IsOpen (range f)
  punctured (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} :
      0 < r → IsPreconnected (Metric.ball x r \ {x})

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
