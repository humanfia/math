import Submission.Obl.RankMinimalGraph.Degree

namespace Submission.Obl.RankMinimalGraph

noncomputable section

variable {α G : Type} [Group G]

namespace Graph

def enumerate (H : Graph α) : Graph α where
  V := Fin H.vertices
  E := Fin H.edges
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  s := fun e => Fintype.equivFin H.V (H.s ((Fintype.equivFin H.E).symm e))
  t := fun e => Fintype.equivFin H.V (H.t ((Fintype.equivFin H.E).symm e))
  word := fun e => H.word ((Fintype.equivFin H.E).symm e)
  point := Fintype.equivFin H.V H.point

@[simp] theorem enumerate_edges (H : Graph α) : H.enumerate.edges = H.edges := by
  exact Fintype.card_fin _

@[simp] theorem enumerate_vertices (H : Graph α) : H.enumerate.vertices = H.vertices := by
  exact Fintype.card_fin _

@[simp] theorem enumerate_cost (H : Graph α) : H.enumerate.cost = H.cost := by
  unfold cost
  apply Fintype.sum_equiv (Fintype.equivFin H.E).symm
  intro e
  rfl

theorem enumerate_admissible {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.Admissible x k) : H.enumerate.Admissible x k := by
  let f := Fintype.equivFin H.V
  have he : ∀ e : H.E, H.enumerate.Path x (f (H.s e)) (f (H.t e))
      (wordValue x (H.word e)) := by
    intro e
    simpa [enumerate, f] using
      Path.edge (H := H.enumerate) (x := x) (Fintype.equivFin H.E e)
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    obtain ⟨a,rfl⟩ := f.surjective a
    obtain ⟨b,rfl⟩ := f.surjective b
    obtain ⟨g,P⟩ := hH.1 a b
    exact ⟨g, Path.map_plain (H := H) (K := H.enumerate) f he P⟩
  · simpa using hH.2.1
  · intro g
    exact Path.map_plain (H := H) (K := H.enumerate) f he (hH.2.2 g)

theorem IsMinimal.enumerate {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.IsMinimal x k) : H.enumerate.IsMinimal x k := by
  refine ⟨enumerate_admissible hH.admissible, ?_, ?_⟩
  · intro K hK
    simpa using hH.cost_le K hK
  · intro K hK hc
    simpa using hH.edges_le K hK (by simpa using hc)

def ofFin {v m : ℕ} (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (p : Fin v) : Graph α where
  V := Fin v
  E := Fin m
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  s := s
  t := t
  word := w
  point := p

@[simp] theorem ofFin_edges {v m : ℕ} (s t : Fin m → Fin v)
    (w : Fin m → List (α × Bool)) (p : Fin v) : (ofFin s t w p).edges = m := by
  exact Fintype.card_fin _

@[simp] theorem ofFin_vertices {v m : ℕ} (s t : Fin m → Fin v)
    (w : Fin m → List (α × Bool)) (p : Fin v) : (ofFin s t w p).vertices = v := by
  exact Fintype.card_fin _

theorem dart_pair (H : Graph α) (d : H.E × Bool) : (H.dartStart d, H.dartEnd d) =
    if d.2 then (H.s d.1, H.t d.1) else (H.t d.1, H.s d.1) := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

theorem trace_iff (H : Graph α) (a b : H.V) (P : List (H.E × Bool)) : H.Trace a P b ↔
    List.IsChain (fun u z : H.V × H.V => u.2 = z.1)
      ([(a,a)] ++ P.map (fun d => if d.2 then (H.s d.1, H.t d.1) else (H.t d.1,H.s d.1)) ++ [(b,b)]) := by
  unfold Trace
  simp only [dart_pair]

theorem admissible_iff (H : Graph α) (x : α → G) (k : ℕ) : H.Admissible x k ↔
    (∀ a b : H.V, Relation.EqvGen (fun u z => ∃ e : H.E, H.s e = u ∧ H.t e = z) a b) ∧
    H.edges + 1 ≤ H.vertices + k ∧
    (∀ g : G, ∃ P : List (H.E × Bool), H.Trace H.point P H.point ∧
      wordValue x (H.pathWord P) = g) := by
  rw [Admissible, connected_iff_eqvGen]
  constructor
  · rintro ⟨hc,hr,hs⟩
    exact ⟨hc,hr,fun g => (hs g).exists_trace⟩
  · rintro ⟨hc,hr,hs⟩
    refine ⟨hc,hr,?_⟩
    intro g
    obtain ⟨P,hP,rfl⟩ := hs g
    exact hP.path x

end Graph
end
end Submission.Obl.RankMinimalGraph
