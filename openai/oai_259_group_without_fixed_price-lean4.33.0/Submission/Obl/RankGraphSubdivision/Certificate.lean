import Submission.Obl.RankGraphSubdivision.Admissible

namespace Submission.Obl.RankGraphSubdivision

open Submission.Obl.RankMinimalGraph

noncomputable section

variable {α : Type} {v m : ℕ}

def Certificate (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (K : Graph α) (l : K.E → α × Bool) (i : Fin v ↪ K.V)
    (arcs : Fin m → List K.E) : Prop :=
  ((List.ofFn arcs).flatten).Nodup ∧
    (∀ f : K.E, f ∈ (List.ofFn arcs).flatten) ∧
    ∀ e : Fin m,
      K.Trace (i (s e)) ((arcs e).map (fun f => (f,true))) (i (t e)) ∧
      (arcs e).map l = w e ∧
      (((arcs e).dropLast).map K.t).Nodup ∧
      (∀ z ∈ ((arcs e).dropLast).map K.t, ∀ u : Fin v, z ≠ i u) ∧
      ∀ f : Fin m, e ≠ f → ∀ z : K.V,
        z ∈ ((arcs e).dropLast).map K.t → z ∉ ((arcs f).dropLast).map K.t

def oldEmbedding (w : Fin m → List (α × Bool)) : Fin v ↪ Vertex v w :=
  ⟨Sum.inl, Sum.inl_injective⟩

theorem unit_certificate (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (p : Fin v) (hne : ∀ e, w e ≠ []) :
    Certificate s t w (unitGraph s t w p) (letter w) (oldEmbedding w) (arc w) := by
  refine ⟨(arcs_partition w).1, (arcs_partition w).2, ?_⟩
  intro e
  exact ⟨arc_trace s t w p e (hne e), arc_labels w e,
    arc_interiors_nodup s t w p e,
    arc_interiors_fresh s t w p e, arc_interiors_disjoint s t w p e⟩

end
end Submission.Obl.RankGraphSubdivision
