import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Graphs

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open LeanEval.KnotTheory Set
open scoped unitInterval

noncomputable section

def arc (f : ℝ → Plane) (d : ℝ → ℝ) (a b : ℝ) : Set R3 :=
  (fun s => atPage (f s) (d s)) '' Icc a b

theorem graph_arcs {α} (f : Plot α) (d : ℝ → ℝ) (a b : ℝ) :
    graph f d a b = ⋃ i, arc (f i) d a b := by ext x; simp [graph,arc]

theorem arc_single (f : ℝ → Plane) (d : ℝ → ℝ) {a b} (ab : a < b)
    (hf : ∀ u : I, f (blend a b u) = planeBlend (f a) (f b) u)
    (hd : ∀ u : I, d (blend a b u) = blend (d a) (d b) u) :
    arc f d a b = segment ℝ (atPage (f a) (d a)) (atPage (f b) (d b)) := by
  simpa only [graph_arcs,iUnion_const] using graph_single (fun _ : Unit => f) d ab (fun _ => hf) hd

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
