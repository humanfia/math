import Submission.P2M.Sol_ea23ccb404d94bb0af037f30c52f4311
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.directLimit_hausdorff_secondCountable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Countable ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, SecondCountableTopology (X i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h)) :
    T2Space (DirectLimit X f) ∧ SecondCountableTopology (DirectLimit X f) := by
  first
    | (revert ι X f hf; exact @_root_.P2M_Sol_ea23ccb404d94bb0af037f30c52f4311.solution)
    | (revert ι X f hf; exact no_implicit_lambda% _root_.P2M_Sol_ea23ccb404d94bb0af037f30c52f4311.solution)
    | (revert ι X f hf; exact _root_.P2M_Sol_ea23ccb404d94bb0af037f30c52f4311.solution)
    | (apply _root_.P2M_Sol_ea23ccb404d94bb0af037f30c52f4311.solution <;> assumption)
    | exact _root_.P2M_Sol_ea23ccb404d94bb0af037f30c52f4311.solution
    | (intros; apply _root_.P2M_Sol_ea23ccb404d94bb0af037f30c52f4311.solution <;> assumption)
