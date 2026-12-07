import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.PolygonStages

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

/-- The directed cycles and their positions suffice for slicing. Several
vertices may lie in the same height plane, as happens at the rows and columns
of a two-level grid presentation. Each edge crosses at least one level. -/
structure CycleMovie (V : Type*) where
  next : Equiv.Perm V
  next_long : ∀ v, next (next v) ≠ v
  point : unitInterval → V → R3
  continuous_point : ∀ v, Continuous (fun t => point t v)
  distinct : ∀ t, Function.Injective (fun u : V × Ico (0:ℝ) 1 =>
    lineMap (point t u.1) (point t (next u.1)) u.2.val)
  height : R3 →L[ℝ] ℝ
  transverse : height depthAxis ≠ 0
  stationary : ∀ t v, height (point t v) = height (point 1 v)
  sloped : ∀ v, height (point 1 (next v)) ≠ height (point 1 v)

namespace CycleMovie

variable {V : Type*} (M : CycleMovie V)

noncomputable def edge (t : unitInterval) (v : V) (s : ℝ) : R3 :=
  lineMap (M.point t v) (M.point t (M.next v)) s

theorem edge_injective (t : unitInterval) :
    Function.Injective (fun u : V × Ico (0:ℝ) 1 => M.edge t u.1 u.2.val) := M.distinct t

end CycleMovie

def PolygonStages.cycles {I : Type*} (M : PolygonStages I) : CycleMovie M.Vertex where
  next := M.next
  next_long := M.next_long
  point := M.point
  continuous_point v := M.continuous_pos v.1 v.2
  distinct := M.edge_injective
  height := M.height
  transverse := M.transverse
  stationary t v := M.stationary t v.1 v.2
  sloped v eq := by
    have h := M.height_injective eq
    exact M.next_long v (by rw [h,h])

theorem PolygonStages.has_vertex {I : Type*} [Nonempty I] (M : PolygonStages I) : Nonempty M.Vertex := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have hn : 0 < M.arity i := by have h := M.length 0 i; have := (M.poly 0 i).three_le; omega
  exact ⟨i,0,hn⟩

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
