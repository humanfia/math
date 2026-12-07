import Submission.P2M.Sol_565c76f384cb4d31b8ad5c14c2cbf6f0
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Compactness.Compact

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.directLimit_compact_subset_lifts {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (K : Set (DirectLimit X f)) (hK : IsCompact K) :
    ∃ i, ∃ L : Set (X i), IsCompact L ∧
      (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) '' L = K := by
  first
    | (revert ι X f hf K hK; exact @_root_.P2M_Sol_565c76f384cb4d31b8ad5c14c2cbf6f0.solution)
    | (revert ι X f hf K hK; exact no_implicit_lambda% _root_.P2M_Sol_565c76f384cb4d31b8ad5c14c2cbf6f0.solution)
    | (revert ι X f hf K hK; exact _root_.P2M_Sol_565c76f384cb4d31b8ad5c14c2cbf6f0.solution)
    | (apply _root_.P2M_Sol_565c76f384cb4d31b8ad5c14c2cbf6f0.solution <;> assumption)
    | exact _root_.P2M_Sol_565c76f384cb4d31b8ad5c14c2cbf6f0.solution
    | (intros; apply _root_.P2M_Sol_565c76f384cb4d31b8ad5c14c2cbf6f0.solution <;> assumption)
