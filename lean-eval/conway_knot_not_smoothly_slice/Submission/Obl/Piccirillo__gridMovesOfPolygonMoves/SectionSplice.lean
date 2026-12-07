import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SlicedCycle
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.RankedCorner

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

/-- A single directed edge is replaced by a directed path through two new
points. The original section points retain their assigned planes. -/
structure SectionSplice {V W : Type*} (D : SlicedCycle V) (E : SlicedCycle W) (p : D.Node) where
  labels : D.Node ⊕ Bool ≃ E.Node
  slice : ∀ i, E.slice (labels (.inl i)) = D.slice i
  start : E.perm (labels (.inl p)) = labels (.inr false)
  middle : E.perm (labels (.inr false)) = labels (.inr true)
  finish : E.perm (labels (.inr true)) = labels (.inl (D.perm p))
  other : ∀ i, i≠p → E.perm (labels (.inl i)) = labels (.inl (D.perm i))

namespace SectionSplice

variable {V W : Type*} {D : SlicedCycle V} {E : SlicedCycle W} {p : D.Node}
  (S : SectionSplice D E p)

abbrev keep (i : D.Node) : E.Node := S.labels (.inl i)
abbrev first : E.Node := S.labels (.inr false)
abbrev second : E.Node := S.labels (.inr true)

private theorem parities :
    E.slice S.first % 2 = 1 - D.slice p % 2 ∧ E.slice S.second % 2 = D.slice p % 2 := by
  have h := E.slice_step (S.keep p)
  have k := E.slice_step S.first
  rw [S.start,S.slice] at h
  rw [S.middle] at k
  dsimp only [first,second] at *
  omega

private def extra (j : ℤ) := if D.slice p % 2 = j then S.second else S.first

private theorem extra_color (j : ℤ) (hj : j=0 ∨ j=1) : E.slice (S.extra j) % 2=j := by
  obtain ⟨ha,hb⟩ := S.parities
  dsimp [extra]
  split <;> omega

private def toSide (j : ℤ) (hj : j=0 ∨ j=1) :
    Option {w // D.slice w % 2 = j} → {w // E.slice w % 2=j}
  | none => ⟨S.extra j,S.extra_color j hj⟩
  | some v => ⟨S.keep v.val,by rw [S.slice,v.property]⟩

private theorem toSide_bijective (j : ℤ) (hj : j=0 ∨ j=1) : Function.Bijective (S.toSide j hj) := by
  constructor
  · rintro (_|a) (_|b) h
    · rfl
    · have bad : S.extra j = S.keep b.val := congrArg Subtype.val h
      unfold extra at bad
      split at bad <;> exact (Sum.inr_ne_inl (S.labels.injective bad)).elim
    · have bad : S.extra j = S.keep a.val := congrArg Subtype.val h.symm
      unfold extra at bad
      split at bad <;> exact (Sum.inr_ne_inl (S.labels.injective bad)).elim
    · exact congrArg some (Subtype.ext (Sum.inl.inj (S.labels.injective (congrArg Subtype.val h))))
  · intro a
    obtain ⟨w,hw⟩ := S.labels.surjective a.val
    rcases w with old|b
    · have color : D.slice old % 2=j := by rw [← S.slice,hw,a.property]
      exact ⟨some ⟨old,color⟩,Subtype.ext hw⟩
    · refine ⟨none,Subtype.ext ?_⟩
      change S.extra j=a.val
      obtain ⟨ha,hb⟩ := S.parities
      have hc : E.slice (S.labels (.inr b)) % 2=j := hw ▸ a.property
      cases b with
      | false =>
        change E.slice S.first % 2=j at hc
        simpa [extra,show D.slice p % 2≠j by omega] using hw
      | true =>
        change E.slice S.second % 2=j at hc
        simpa [extra,show D.slice p % 2=j by omega] using hw

noncomputable def columns : Option D.Columns ≃ E.Columns :=
  Equiv.ofBijective (S.toSide 1 (.inr rfl)) (S.toSide_bijective 1 (.inr rfl))
noncomputable def rows : Option D.Rows ≃ E.Rows :=
  Equiv.ofBijective (S.toSide 0 (.inl rfl)) (S.toSide_bijective 0 (.inl rfl))

theorem column_kept (a : D.Columns) : (S.columns (some a)).val = S.keep a.val := rfl
theorem row_kept (a : D.Rows) : (S.rows (some a)).val = S.keep a.val := rfl
theorem column_added : (S.columns none).val = if D.slice p % 2=1 then S.second else S.first := rfl
theorem row_added : (S.rows none).val = if D.slice p % 2=0 then S.second else S.first := rfl

private theorem col_mark (F : SlicedCycle V) (b : Bool) (i : F.Columns) (j : F.Rows) :
    F.incidence.markRow b i = j ↔ if b then F.perm i.val=j.val else F.perm j.val=i.val := by
  cases b
  · change (⟨F.perm.symm i.val,_⟩ : F.Rows)=j ↔ F.perm j.val=i.val
    rw [Subtype.ext_iff]
    exact F.perm.symm_apply_eq.trans eq_comm
  · exact Subtype.ext_iff

private theorem special_none {C R : Type*} [DecidableEq C] (F : Incidence C R) (b : Bool) (a : C) :
    (F.split b a).markRow b none = some (F.markRow b a) := by
  simp [Incidence.mark_split]

private theorem special_at {C R : Type*} [DecidableEq C] (F : Incidence C R) (b : Bool) (a : C) :
    (F.split b a).markRow b (some a) = none := by
  simp [Incidence.mark_split]

private theorem special_other {C R : Type*} [DecidableEq C] (F : Incidence C R) (b : Bool) (a i : C)
    (ne : i≠a) : (F.split b a).markRow b (some i) = some (F.markRow b i) := by
  simp [Incidence.mark_split,Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none i) (mt Option.some.inj ne)]

/-- Starting at a column splits its X mark. -/
noncomputable def from_column [DecidableEq D.Columns] (hp : D.slice p % 2 = 1) :
    MarkEquiv (D.incidence.split true ⟨p,hp⟩) E.incidence where
  col := S.columns
  row := S.rows
  mark := by
    let a : D.Columns := ⟨p,hp⟩
    have hc : (S.columns none).val=S.second := by rw [S.column_added,ite_eq_left hp]
    have hr : (S.rows none).val=S.first := by rw [S.row_added,ite_eq_right (by omega)]
    intro b c
    apply (col_mark E b _ _).2
    cases b with
    | true =>
      change E.perm (S.columns c).val=(S.rows ((D.incidence.split true a).markRow true c)).val
      cases c with
      | none =>
        rw [special_none,S.row_kept,hc]
        exact S.finish
      | some v =>
        by_cases eq : v=a
        · subst v
          rw [special_at,hr,S.column_kept]
          exact S.start
        · rw [special_other _ _ _ _ eq,S.column_kept,S.row_kept]
          exact S.other _ (fun e => eq (Subtype.ext e))
    | false =>
      rw [show false = !true from rfl,Incidence.mark_split_other]
      cases c with
      | none =>
        change E.perm (S.rows none).val=(S.columns none).val
        rw [hr,hc,S.middle]
      | some v =>
        change E.perm (S.keep (D.perm.symm v.val))=S.keep v.val
        have ne : D.perm.symm v.val≠p := by
          intro eq
          have h := (D.incidence.o v).property
          change D.slice (D.perm.symm v.val) % 2=0 at h
          rw [eq,hp] at h
          contradiction
        rw [S.other _ ne,D.perm.apply_symm_apply]

/-- Starting at a row splits the O mark of its next column. -/
noncomputable def from_row [DecidableEq D.Columns] (hp : D.slice p % 2 = 0) :
    MarkEquiv (D.incidence.split false ⟨D.perm p,by have := D.slice_step p; omega⟩) E.incidence where
  col := S.columns
  row := S.rows
  mark := by
    let a : D.Columns := ⟨D.perm p,by have := D.slice_step p; omega⟩
    have hc : (S.columns none).val=S.first := by rw [S.column_added,ite_eq_right (by omega)]
    have hr : (S.rows none).val=S.second := by rw [S.row_added,ite_eq_left hp]
    intro b c
    apply (col_mark E b _ _).2
    cases b with
    | false =>
      change E.perm (S.rows ((D.incidence.split false a).markRow false c)).val=(S.columns c).val
      cases c with
      | none =>
        rw [special_none,S.row_kept,hc]
        change E.perm (S.keep (D.perm.symm (D.perm p)))=S.first
        rw [D.perm.symm_apply_apply,S.start]
      | some v =>
        by_cases eq : v=a
        · subst v
          rw [special_at,hr,S.column_kept]
          exact S.finish
        · have ne : D.perm.symm v.val≠p := fun e => eq (Subtype.ext (D.perm.symm_apply_eq.mp e))
          rw [special_other _ _ _ _ eq,S.column_kept,S.row_kept]
          change E.perm (S.keep (D.perm.symm v.val))=S.keep v.val
          rw [S.other _ ne,D.perm.apply_symm_apply]
    | true =>
      rw [show true = !false from rfl,Incidence.mark_split_other]
      cases c with
      | none =>
        change E.perm (S.columns none).val=(S.rows none).val
        rw [hc,hr,S.middle]
      | some v =>
        change E.perm (S.keep v.val)=S.keep (D.perm v.val)
        exact S.other _ (fun e => by have h := v.property; rw [e,hp] at h; contradiction)

/-- Lengthening a small cap by a section amounts to one corner split. Its
two points on the old end plane occupy consecutive ranks. -/
theorem cap_moves {n m : ℕ+} (c : D.Columns ≃ Fin n.val) (r : D.Rows ≃ Fin n.val)
    (d : E.Columns ≃ Fin m.val) (s : E.Rows ≃ Fin m.val)
    (cols : ∀ i j, c i<c j → d (S.columns (some i))<d (S.columns (some j)))
    (rows : ∀ i j, r i<r j → s (S.rows (some i))<s (S.rows (some j)))
    (colCap : ∀ a : D.Columns, a.val=D.perm p →
      consecutiveRanks (d (S.columns none)) (d (S.columns (some a))))
    (rowCap : ∀ a : D.Rows, a.val=D.perm p →
      consecutiveRanks (s (S.rows none)) (s (S.rows (some a)))) :
    Relation.EqvGen Move (D.incidence.grid c r) (E.incidence.grid d s) := by
  classical
  by_cases h : D.slice p % 2=1
  · exact moves_of_ranked_corner D.incidence E.incidence true ⟨p,h⟩ (S.from_column h)
      c r d s cols rows (.inr (rowCap _ rfl))
  · have h0 : D.slice p % 2=0 := by omega
    exact moves_of_ranked_corner D.incidence E.incidence false
      ⟨D.perm p,by have := D.slice_step p; omega⟩ (S.from_row h0)
      c r d s cols rows (.inl (colCap _ rfl))

end SectionSplice

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
