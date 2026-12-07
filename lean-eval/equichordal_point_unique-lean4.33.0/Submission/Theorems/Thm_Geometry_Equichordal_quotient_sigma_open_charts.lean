import Submission.P2M.Sol_fc217c4373094855b44b006cd8d7b7e1
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Bases

open Topology TopologicalSpace Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.quotient_sigma_open_charts {H I : Type*} [TopologicalSpace H]
    (U : I → Set H) (hU : ∀ i, IsOpen (U i))
    (R : Setoid (Σ i, U i))
    (hinj : ∀ i (z w : U i), R.r ⟨i, z⟩ ⟨i, w⟩ → z = w)
    (hlocal : ∀ (p q : Σ i, U i), R.r p q →
      ∃ e : OpenPartialHomeomorph H H,
        p.2.1 ∈ e.source ∧ e p.2.1 = q.2.1 ∧
        ∃ hs : e.source ⊆ U p.1, ∃ ht : e.target ⊆ U q.1,
          ∀ z (hz : z ∈ e.source),
            R.r ⟨p.1, ⟨z, hs hz⟩⟩ ⟨q.1, ⟨e z, ht (e.map_source hz)⟩⟩) :
    IsOpenMap (Quotient.mk R) ∧
      (∀ i, IsOpenEmbedding (fun z : U i => Quotient.mk R ⟨i, z⟩)) ∧
      (T2Space (Quotient R) ↔
        IsClosed {p : (Σ i, U i) × (Σ i, U i) | R.r p.1 p.2}) ∧
      (SecondCountableTopology (Σ i, U i) → SecondCountableTopology (Quotient R)) := by
  first
    | (revert H I U hU R hinj hlocal; exact @_root_.P2M_Sol_fc217c4373094855b44b006cd8d7b7e1.solution)
    | (revert H I U hU R hinj hlocal; exact no_implicit_lambda% _root_.P2M_Sol_fc217c4373094855b44b006cd8d7b7e1.solution)
    | (revert H I U hU R hinj hlocal; exact _root_.P2M_Sol_fc217c4373094855b44b006cd8d7b7e1.solution)
    | (apply _root_.P2M_Sol_fc217c4373094855b44b006cd8d7b7e1.solution <;> assumption)
    | exact _root_.P2M_Sol_fc217c4373094855b44b006cd8d7b7e1.solution
    | (intros; apply _root_.P2M_Sol_fc217c4373094855b44b006cd8d7b7e1.solution <;> assumption)
