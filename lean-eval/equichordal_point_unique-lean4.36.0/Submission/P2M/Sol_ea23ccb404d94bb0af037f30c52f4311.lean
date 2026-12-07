import Submission.P2M.Context_68d8578ec7854d87838ec1fece041fd5
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff
                                                                    
                             
                                            

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_ea23ccb404d94bb0af037f30c52f4311.solution {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Countable ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, SecondCountableTopology (X i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h)) :
    T2Space (DirectLimit X f) ∧ SecondCountableTopology (DirectLimit X f) := by
  have hq := directLimit_open_embeddings X f hf
  constructor
  · constructor
    intro a b hab
    obtain ⟨i, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ f a b
    exact separated_by_isOpenEmbedding (hq i) (fun h => hab (congrArg (fun t : X i => (⟦⟨i, t⟩⟧ : DirectLimit X f)) h))
  · exact TopologicalSpace.Quotient.secondCountableTopology
      (isOpenMap_sigma.mpr fun i => (hq i).isOpenMap)

