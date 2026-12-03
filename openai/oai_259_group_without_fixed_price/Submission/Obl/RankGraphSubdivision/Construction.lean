import Submission.Obl.RankGraphSubdivision.Trace

namespace Submission.Obl.RankGraphSubdivision

open Submission.Obl.RankMinimalGraph

noncomputable section

variable {α : Type} {v m : ℕ}

abbrev Edge (w : Fin m → List (α × Bool)) := Σ e : Fin m, Fin (w e).length

abbrev Interior (w : Fin m → List (α × Bool)) := Σ e : Fin m, Fin ((w e).length - 1)

abbrev Vertex (v : ℕ) (w : Fin m → List (α × Bool)) := Fin v ⊕ Interior w

def node (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (e : Fin m) (j : ℕ) : Vertex v w :=
  if h0 : j = 0 then Sum.inl (s e)
  else if h1 : j < (w e).length then Sum.inr ⟨e, ⟨j - 1, by omega⟩⟩
  else Sum.inl (t e)

@[simp] theorem node_zero (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (e : Fin m) : node s t w e 0 = Sum.inl (s e) := by
  simp [node]

theorem node_length (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (e : Fin m) (hne : w e ≠ []) :
    node s t w e (w e).length = Sum.inl (t e) := by
  have hlen : (w e).length ≠ 0 := by simpa using hne
  simp [node, hlen]

theorem node_interior (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (e : Fin m) (j : Fin ((w e).length - 1)) :
    node s t w e (j.val + 1) = Sum.inr ⟨e, j⟩ := by
  have hj := j.isLt
  have h1 : j.val + 1 < (w e).length := by omega
  simp [node, h1]

def letter (w : Fin m → List (α × Bool)) (f : Edge w) : α × Bool :=
  (w f.1).get f.2

abbrev unitGraph (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (p : Fin v) : Graph α where
  V := Vertex v w
  E := Edge w
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  s := fun f => node s t w f.1 f.2.val
  t := fun f => node s t w f.1 (f.2.val + 1)
  word := fun f => [letter w f]
  point := Sum.inl p

def arc (w : Fin m → List (α × Bool)) (e : Fin m) : List (Edge w) :=
  List.ofFn (fun j : Fin (w e).length => (⟨e, j⟩ : Edge w))

@[simp] theorem arc_labels (w : Fin m → List (α × Bool)) (e : Fin m) :
    (arc w e).map (letter w) = w e := by
  unfold arc
  rw [List.map_ofFn]
  change List.ofFn (w e).get = w e
  exact List.ofFn_get _

theorem arc_trace (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (p : Fin v) (e : Fin m) (hne : w e ≠ []) :
    (unitGraph s t w p).Trace (Sum.inl (s e))
      ((arc w e).map (fun f => (f, true))) (Sum.inl (t e)) := by
  have h := trace_ofFn (unitGraph s t w p)
    (fun j : Fin (w e).length => ((⟨e,j⟩ : Edge w), true)) (node s t w e)
    (by intro j; rfl) (by intro j; rfl)
  unfold arc
  rw [List.map_ofFn]
  simpa only [Function.comp_def, node_zero, node_length s t w e hne] using h

end
end Submission.Obl.RankGraphSubdivision
