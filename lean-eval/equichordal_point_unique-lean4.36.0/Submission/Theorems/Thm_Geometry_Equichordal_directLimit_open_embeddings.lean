import Submission.P2M.Sol_dcaabf173cb8486987568c17867c8f51
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.directLimit_open_embeddings {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h)) :
    ∀ i, IsOpenEmbedding (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) := by
  first
    | (revert ι X f hf; exact @_root_.P2M_Sol_dcaabf173cb8486987568c17867c8f51.solution)
    | (revert ι X f hf; exact no_implicit_lambda% _root_.P2M_Sol_dcaabf173cb8486987568c17867c8f51.solution)
    | (revert ι X f hf; exact _root_.P2M_Sol_dcaabf173cb8486987568c17867c8f51.solution)
    | (apply _root_.P2M_Sol_dcaabf173cb8486987568c17867c8f51.solution <;> assumption)
    | exact _root_.P2M_Sol_dcaabf173cb8486987568c17867c8f51.solution
    | (intros; apply _root_.P2M_Sol_dcaabf173cb8486987568c17867c8f51.solution <;> assumption)
