import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.ChartCollapse

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

/-- Equal cyclic readings of two charts, with no assumption on ties. -/
structure ChartEquiv {V W : Type*} (A : SectionChart V) (B : SectionChart W) where
  nodes : A.cycle.Node ≃ B.cycle.Node
  perm : ∀ p, B.cycle.perm (nodes p)=nodes (A.cycle.perm p)
  slice : ∀ p, B.cycle.slice (nodes p)=A.cycle.slice p
  point : ∀ p, B.point (nodes p)=A.point p

namespace ChartEquiv

variable {V W : Type*} {A : SectionChart V} {B : SectionChart W} (e : ChartEquiv A B)

def symm : ChartEquiv B A where
  nodes := e.nodes.symm
  perm p := by apply e.nodes.injective; rw [← e.perm,e.nodes.apply_symm_apply,e.nodes.apply_symm_apply]
  slice p := by rw [← e.slice,e.nodes.apply_symm_apply]
  point p := by rw [← e.point,e.nodes.apply_symm_apply]

def columns := e.nodes.subtypeEquiv (p := fun i => A.cycle.slice i%2=1)
  (q := fun i => B.cycle.slice i%2=1) (fun p => by rw [e.slice])
def rows := e.nodes.subtypeEquiv (p := fun i => A.cycle.slice i%2=0)
  (q := fun i => B.cycle.slice i%2=0) (fun p => by rw [e.slice])

def marks : MarkEquiv A.cycle.incidence B.cycle.incidence where
  col := e.columns
  row := e.rows
  mark := by
    intro s a
    apply Subtype.ext
    cases s
    · change B.cycle.perm.symm (e.nodes a.val)=e.nodes (A.cycle.perm.symm a.val)
      apply B.cycle.perm.symm_apply_eq.mpr
      rw [e.perm,A.cycle.perm.apply_symm_apply]
    · exact e.perm a.val

theorem score (b : Bool) (p : A.cycle.Node) : B.score b (e.nodes p)=A.score b p := by
  rw [SectionChart.score,e.slice,e.point]
  rfl

include e in
theorem reads_back {b : Bool} {G : Grid} (g : B.reads b G) : A.reads b G := by
  obtain ⟨n,c,r,hc,hr,eq⟩ := g
  refine ⟨n,e.columns.trans c,e.rows.trans r,?_,?_,eq.trans (e.marks.grid c r).symm⟩
  · intro i j lt
    apply hc
    change B.score b (e.nodes i.val)<B.score b (e.nodes j.val)
    rwa [e.score,e.score]
  · intro i j lt
    apply hr
    change B.score (!b) (e.nodes i.val)<B.score (!b) (e.nodes j.val)
    rwa [e.score,e.score]

include e in
theorem reads_iff (b : Bool) (G : Grid) : A.reads b G ↔ B.reads b G :=
  ⟨e.symm.reads_back,e.reads_back⟩

end ChartEquiv

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
