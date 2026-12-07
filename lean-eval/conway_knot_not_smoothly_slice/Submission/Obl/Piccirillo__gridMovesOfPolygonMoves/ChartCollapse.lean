import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.CapScores
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.CapStretch

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

/-- A transverse position for every point of a sectioned directed cycle.
Different points are allowed to coincide at a critical parameter. -/
structure SectionChart (V : Type*) where
  cycle : SlicedCycle V
  point : cycle.Node → ℝ × ℝ

namespace SectionChart

variable {V : Type*} (A : SectionChart V)

noncomputable def score (b : Bool) (p : A.cycle.Node) := sliceScore (A.cycle.slice p) (axis b (A.point p))

def reads (b : Bool) (G : Grid) : Prop :=
  RankedAt A.cycle.incidence (fun p => A.score b p.val) (fun p => A.score (!b) p.val) G

/-- Equal readings on one axis in the same plane come only from identical
transverse positions. Coincident section points may still have different labels. -/
def Generic : Prop := ∀ b p q, A.cycle.slice p=A.cycle.slice q →
  axis b (A.point p)=axis b (A.point q) → A.point p=A.point q

def Embedded : Prop := ∀ p q, A.cycle.slice p=A.cycle.slice q → A.point p=A.point q → p=q

theorem score_eq_iff (gen : A.Generic) (b : Bool) (p q : A.cycle.Node) :
    A.score b p=A.score b q ↔ A.cycle.slice p=A.cycle.slice q ∧ A.point p=A.point q := by
  rw [score,score,sliceScore_eq_iff]
  exact ⟨fun ⟨h,k⟩ => ⟨h,gen b p q h k⟩,fun ⟨h,k⟩ => ⟨h,congrArg (axis b) k⟩⟩

theorem unique (gen : A.Generic) (emb : A.Embedded) {b : Bool} {G H : Grid}
    (g : A.reads b G) (h : A.reads b H) : G=H := by
  have inj (s : Bool) : Function.Injective (A.score s) := fun i j hit =>
    let ⟨lev,eq⟩ := (A.score_eq_iff gen s i j).mp hit
    emb _ _ lev eq
  apply g.unique h
  · exact (inj b).comp Subtype.val_injective
  · exact (inj (!b)).comp Subtype.val_injective

end SectionChart

/-- At the wall, the two section points on the former cap plane coincide.
All other section positions are retained. -/
structure CollapsedCap {V : Type*} (A B : SectionChart V) (p : A.cycle.Node) where
  splice : SectionSplice A.cycle B.cycle p
  kept : ∀ i, B.point (splice.keep i) = A.point i
  plane : B.cycle.slice splice.first = A.cycle.slice (A.cycle.perm p)
  position : B.point splice.first = A.point (A.cycle.perm p)
  fiber : ∀ i, B.cycle.slice i = B.cycle.slice splice.first → B.point i=B.point splice.first →
    i=splice.first ∨ i=splice.keep (A.cycle.perm p)

namespace CollapsedCap

variable {V : Type*} {A B : SectionChart V} {p : A.cycle.Node} (C : CollapsedCap A B p)

theorem kept_score (b : Bool) (i : A.cycle.Node) : B.score b (C.splice.keep i)=A.score b i := by
  rw [SectionChart.score,C.splice.slice,C.kept]
  rfl

private theorem first_score (b : Bool) :
    B.score b C.splice.first=B.score b (C.splice.keep (A.cycle.perm p)) := by
  rw [C.kept_score,SectionChart.score,C.plane,C.position]
  rfl

private theorem col_first (a : A.cycle.Columns) (ha : a.val=A.cycle.perm p) :
    (C.splice.columns none).val=C.splice.first := by
  have parity := a.property
  rw [ha] at parity
  have next := A.cycle.slice_step p
  rw [C.splice.column_added,ite_eq_right (by omega)]

private theorem row_first (a : A.cycle.Rows) (ha : a.val=A.cycle.perm p) :
    (C.splice.rows none).val=C.splice.first := by
  have parity := a.property
  rw [ha] at parity
  have next := A.cycle.slice_step p
  rw [C.splice.row_added,ite_eq_right (by omega)]

private theorem lift_reading (b : Bool) (G : Grid) :
    RankedAt A.cycle.incidence (fun i => B.score b (C.splice.columns (some i)).val)
      (fun j => B.score (!b) (C.splice.rows (some j)).val) G ↔ A.reads b G := by
  simp only [C.splice.column_kept,C.splice.row_kept,C.kept_score,SectionChart.reads]

include C in
theorem extend (b : Bool) {G : Grid} (g : A.reads b G) :
    ∃ H, B.reads b H ∧ Relation.EqvGen Move G H := by
  apply C.splice.extend_at_tie _ _ ((C.lift_reading b G).mpr g)
  · intro a ha
    rw [C.col_first a ha,C.splice.column_kept,ha,C.first_score]
  · intro a ha
    rw [C.row_first a ha,C.splice.row_kept,ha,C.first_score]

include C in
/-- At a generic transverse coordinate choice, every reading of the longer
cap contracts by grid moves to a reading of the shorter cap. -/
theorem retract [Fintype V] [Nonempty A.cycle.Columns] (b : Bool) (gen : B.Generic)
    {H : Grid} (h : B.reads b H) : ∃ G, A.reads b G ∧ Relation.EqvGen Move G H := by
  have pair (s : Bool) (i : B.cycle.Node) : B.score s i=B.score s C.splice.first ↔
      i=C.splice.first ∨ i=C.splice.keep (A.cycle.perm p) := by
    constructor
    · intro eq
      obtain ⟨lev,pos⟩ := (B.score_eq_iff gen s _ _).mp eq
      exact C.fiber i lev pos
    · rintro (rfl|rfl)
      · rfl
      · exact (C.first_score s).symm
  have col (a : A.cycle.Columns) (ha : a.val=A.cycle.perm p) (i : B.cycle.Columns) :
      B.score b i.val=B.score b (C.splice.columns none).val ↔
      i=C.splice.columns none ∨ i=C.splice.columns (some a) := by
    rw [C.col_first a ha,pair,Subtype.ext_iff,Subtype.ext_iff,C.col_first a ha,C.splice.column_kept,ha]
  have row (a : A.cycle.Rows) (ha : a.val=A.cycle.perm p) (i : B.cycle.Rows) :
      B.score (!b) i.val=B.score (!b) (C.splice.rows none).val ↔
      i=C.splice.rows none ∨ i=C.splice.rows (some a) := by
    rw [C.row_first a ha,pair,Subtype.ext_iff,Subtype.ext_iff,C.row_first a ha,C.splice.row_kept,ha]
  obtain ⟨G,atG,moves⟩ := C.splice.retract_at_pair _ _ h col row
  exact ⟨G,(C.lift_reading b G).mp atG,moves⟩

end CollapsedCap

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
