import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.ChartEquivalence

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

namespace SectionChart

variable {V W : Type*} {A : SectionChart V} {B : SectionChart W}

/-- Relabeling may change the coordinates without disturbing their orders
within each equal-height plane. -/
def WithinOrder (A : SectionChart V) (B : SectionChart W) (f : A.cycle.Node → B.cycle.Node) : Prop :=
  ∀ b p q, A.cycle.slice p=A.cycle.slice q → axis b (A.point p)<axis b (A.point q) →
    axis b (B.point (f p))<axis b (B.point (f q))

theorem score_order {f : A.cycle.Node → B.cycle.Node}
    (plane : ∀ p, B.cycle.slice (f p)=A.cycle.slice p) (order : A.WithinOrder B f)
    (b : Bool) (i j : A.cycle.Node) (lt : A.score b i<A.score b j) : B.score b (f i)<B.score b (f j) := by
  unfold score at lt ⊢
  rw [plane,plane]
  rcases lt_trichotomy (A.cycle.slice i) (A.cycle.slice j) with low|eq|high
  · exact sliceScore_lt_of_level_lt low
  · rw [← eq,sliceScore_lt_iff] at lt ⊢
    by_cases pos : A.cycle.slice i%4<2
    · simp only [pos,ite_true] at lt ⊢
      exact order b i j eq lt
    · simp only [pos,ite_false] at lt ⊢
      exact order b j i eq.symm lt
  · exact (lt.asymm (sliceScore_lt_of_level_lt high)).elim

end SectionChart

def SlicedCycle.blank {V : Type*} (D : SlicedCycle V) : SectionChart V := ⟨D,fun _ => 0⟩

/-- A cyclic relabeling preserving levels and within-level orders transports
all row and column rankings. -/
theorem reads_of_word {V W : Type*} {A : SectionChart V} {B : SectionChart W}
    (word : ChartEquiv A.cycle.blank B.cycle.blank) (order : A.WithinOrder B word.nodes)
    {b : Bool} {G : Grid} (h : B.reads b G) : A.reads b G := by
  obtain ⟨n,c,r,hc,hr,eq⟩ := h
  refine ⟨n,word.columns.trans c,word.rows.trans r,?_,?_,eq.trans (word.marks.grid c r).symm⟩
  · intro i j lt
    exact hc _ _ (SectionChart.score_order (A := A) (B := B) (f := word.nodes) word.slice order b i.val j.val lt)
  · intro i j lt
    exact hr _ _ (SectionChart.score_order (A := A) (B := B) (f := word.nodes) word.slice order (!b) i.val j.val lt)

private theorem coordinate_interval {k j : ℤ} {x y z : ℝ}
    (h : sliceScore k z∈uIcc (sliceScore j x) (sliceScore j y)) : k=j ∧ z∈uIcc x y := by
  have same : k=j := by
    rcases lt_trichotomy k j with lo|eq|hi
    · rcases mem_uIcc.mp h with p|p <;> exact ((sliceScore_lt_of_level_lt lo).not_ge p.1).elim
    · exact eq
    · rcases mem_uIcc.mp h with p|p <;> exact ((sliceScore_lt_of_level_lt hi).not_ge p.2).elim
  refine ⟨same,?_⟩
  subst k
  have mono (a b : ℝ) : sliceScore j a ≤ sliceScore j b ↔ if j%4<2 then a≤b else b≤a := by
    rw [← not_lt,sliceScore_lt_iff]
    split <;> simp
  simp only [mem_uIcc,mono] at h ⊢
  split at h <;> tauto

namespace SectionSplice

variable {V W : Type*} {A : SectionChart V} {B : SectionChart W} {p : A.cycle.Node}
  (S : SectionSplice A.cycle B.cycle p)

/-- The two ranks deleted by a cap contraction may enclose a nonzero
coordinate interval, provided no other label occupies that interval. -/
theorem retract_chart [Fintype V] [Nonempty A.cycle.Columns] (b : Bool)
    (order : A.WithinOrder B S.keep)
    (level : B.cycle.slice S.first=A.cycle.slice (A.cycle.perm p))
    (empty : ∀ t i, B.cycle.slice i=B.cycle.slice S.first →
      axis t (B.point i)∈uIcc (axis t (B.point S.first)) (axis t (B.point (S.keep (A.cycle.perm p)))) →
      i=S.first ∨ i=S.keep (A.cycle.perm p)) {H : Grid} (h : B.reads b H) :
    ∃ G, A.reads b G ∧ Relation.EqvGen Move G H := by
  have endlev := (S.slice (A.cycle.perm p)).trans level.symm
  have pair (t : Bool) (i : B.cycle.Node) (mem : B.score t i∈uIcc (B.score t S.first)
      (B.score t (S.keep (A.cycle.perm p)))) : i=S.first ∨ i=S.keep (A.cycle.perm p) := by
    unfold SectionChart.score at mem
    rw [endlev] at mem
    obtain ⟨plane,val⟩ := coordinate_interval mem
    exact empty t i plane val
  obtain ⟨G,read,go⟩ := S.retract_at_interval _ _ h (fun a ha i hi => by
    have color := a.property
    rw [ha] at color
    have step := A.cycle.slice_step p
    have first : (S.columns none).val=S.first := by rw [S.column_added,ite_eq_right (by omega)]
    change B.score b i.val∈uIcc (B.score b (S.columns none).val) (B.score b (S.columns (some a)).val) at hi
    rw [first,S.column_kept,ha] at hi
    rcases pair _ _ hi with e|e
    · exact .inl (Subtype.ext (e.trans first.symm))
    · exact .inr (Subtype.ext (by rw [S.column_kept,ha]; exact e))) (fun a ha i hi => by
    have color := a.property
    rw [ha] at color
    have step := A.cycle.slice_step p
    have first : (S.rows none).val=S.first := by rw [S.row_added,ite_eq_right (by omega)]
    change B.score (!b) i.val∈uIcc (B.score (!b) (S.rows none).val) (B.score (!b) (S.rows (some a)).val) at hi
    rw [first,S.row_kept,ha] at hi
    rcases pair _ _ hi with e|e
    · exact .inl (Subtype.ext (e.trans first.symm))
    · exact .inr (Subtype.ext (by rw [S.row_kept,ha]; exact e)))
  obtain ⟨n,c,r,hc,hr,eq⟩ := read
  exact ⟨G,⟨n,c,r,fun i j lt => hc _ _ (SectionChart.score_order (A := A) (B := B) (f := S.keep) S.slice order _ _ _ lt),
    fun i j lt => hr _ _ (SectionChart.score_order (A := A) (B := B) (f := S.keep) S.slice order _ _ _ lt),eq⟩,go⟩

end SectionSplice

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
