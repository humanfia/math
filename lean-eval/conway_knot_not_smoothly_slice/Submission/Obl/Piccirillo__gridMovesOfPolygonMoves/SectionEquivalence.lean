import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SweepGrids
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.RankedCorner

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

/-- An isomorphism of cyclic vertex labels that preserves all assigned heights. -/
structure LevelEquiv {V W : Type*} (D : SlicedCycle V) (E : SlicedCycle W) where
  labels : V ≃ W
  next : ∀ v, E.next (labels v) = labels (D.next v)
  level : ∀ v, E.level (labels v) = D.level v

namespace LevelEquiv

variable {V W : Type*} {D : SlicedCycle V} {E : SlicedCycle W} (e : LevelEquiv D E)

theorem width (v : V) : E.width (e.labels v) = D.width v := by
  simp only [SlicedCycle.width,e.next,e.level]

def nodes : D.Node ≃ E.Node := e.labels.sigmaCongr (fun v => finCongr (e.width v).symm)

theorem fst (p : D.Node) : (e.nodes p).1 = e.labels p.1 := rfl
theorem index (p : D.Node) : (e.nodes p).2.val = p.2.val := rfl
theorem start (v : V) : e.nodes (D.start v) = E.start (e.labels v) := rfl

theorem perm (p : D.Node) : E.perm (e.nodes p) = e.nodes (D.perm p) := by
  change E.advance (e.nodes p) = e.nodes (D.advance p)
  by_cases h : p.2.val+1 < D.width p.1
  · rw [D.advance_inside h,E.advance_inside (by rwa [e.index,e.fst,e.width])]
    rfl
  · rw [D.advance_end h,E.advance_end (by rwa [e.index,e.fst,e.width]),e.fst,e.next,e.start]

theorem slice (p : D.Node) : E.slice (e.nodes p) = D.slice p := by
  simp only [SlicedCycle.slice,e.fst,e.index,e.next,e.level]

def cols : D.Columns ≃ E.Columns := e.nodes.subtypeEquiv (fun p => by rw [e.slice])

def rows : D.Rows ≃ E.Rows := e.nodes.subtypeEquiv (fun p => by rw [e.slice])

theorem row_of_col (s : Bool) (a : D.Columns) :
    E.incidence.markRow s (e.cols a) = e.rows (D.incidence.markRow s a) := by
  apply Subtype.ext
  cases s
  · change E.perm.symm (e.nodes a.val) = e.nodes (D.perm.symm a.val)
    apply E.perm.symm_apply_eq.mpr
    rw [e.perm,D.perm.apply_symm_apply]
  · exact e.perm a.val

theorem grid_relabel {n : ℕ+} (c : E.Columns ≃ Fin n.val) (r : E.Rows ≃ Fin n.val) :
    D.incidence.grid (e.cols.trans c) (e.rows.trans r) = E.incidence.grid c r :=
  (MarkEquiv.mk e.cols e.rows e.row_of_col).grid c r

end LevelEquiv

/-- Two coarse sectionings have the same transverse points in the same cyclic
order. This condition is independent of the input polygon vertex labels. -/
structure SectionMatch {V W : Type*} {M : CycleMovie V} {K : CycleMovie W} (r : HeightRuler M)
    (q : HeightRuler K) (t u : unitInterval) where
  nodes : r.cycle.Node ≃ q.cycle.Node
  perm : ∀ p, q.cycle.perm (nodes p) = nodes (r.cycle.perm p)
  level : ∀ p, q.ordinal (nodes p) = r.ordinal p
  transverse : ∀ p, screen (q.sample u (nodes p)) = screen (r.sample t p)

namespace SectionMatch

variable {V W : Type*} {M : CycleMovie V} {K : CycleMovie W} {r : HeightRuler M} {q : HeightRuler K}
  {t u : unitInterval} (h : SectionMatch r q t u)

def fine (N : ℕ+) : LevelEquiv (r.mesh N) (q.mesh N) where
  labels := h.nodes
  next := h.perm
  level p := congrArg (·*N.val) (h.level p)

theorem fine_points (N : ℕ+) (p : (r.mesh N).Node) :
    q.meshPoint N u ((h.fine N).nodes p) = r.meshPoint N t p := by
  simp only [HeightRuler.meshPoint,HeightRuler.subedge,AffineMap.lineMap_apply_module,map_add,map_smul,
    LevelEquiv.fst,LevelEquiv.index,fine,h.perm,h.transverse]

theorem col_score (N : ℕ+) (b : Bool) (p : (r.mesh N).Columns) :
    (q.sampling N).col.score b u ((h.fine N).cols p) = (r.sampling N).col.score b t p := by
  change sliceScore ((q.mesh N).slice ((h.fine N).nodes p.val)) (axis b (q.meshPoint N u ((h.fine N).nodes p.val))) = _
  rw [(h.fine N).slice,h.fine_points]
  rfl

theorem row_score (N : ℕ+) (b : Bool) (p : (r.mesh N).Rows) :
    (q.sampling N).row.score b u ((h.fine N).rows p) = (r.sampling N).row.score b t p := by
  change sliceScore ((q.mesh N).slice ((h.fine N).nodes p.val)) (axis b (q.meshPoint N u ((h.fine N).nodes p.val))) = _
  rw [(h.fine N).slice,h.fine_points]
  rfl

include h in
/-- Equivalent coarse sections may independently resolve coordinate ties on
every sufficiently fine mesh and still give equivalent rectangular diagrams. -/
theorem fine_grids [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] :
    ∃ ε > (0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε → ∀ s, Relation.EqvGen Move (r.grid N t s) (q.grid N u s) := by
  obtain ⟨ε,pos,clear⟩ := r.tracks_clearance
  refine ⟨ε,pos,fun N small s => ?_⟩
  obtain ⟨n,c,a,hc,ha,src⟩ := r.grid_ranks N t s
  obtain ⟨m,d,b,hd,hb,dst⟩ := q.grid_ranks N u s
  let e := h.fine N
  obtain rfl : n=m := by simpa using Fintype.card_congr (c.symm.trans (e.cols.trans d))
  rw [src,dst,← e.grid_relabel]
  refine (r.sampling N).grid_moves (t := t) (u := t) clear (r.sampling_fine N small) s hc ?_ ha ?_
  · intro v w lt
    exact hd ((h.fine N).cols v) ((h.fine N).cols w) (by rwa [h.col_score,h.col_score])
  · intro v w lt
    exact hb ((h.fine N).rows v) ((h.fine N).rows w) (by rwa [h.row_score,h.row_score])

end SectionMatch

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
