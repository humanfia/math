import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SectionSplice

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

/-- Move a local maximum up by one section, or a local minimum down by one.
Every other vertex of the oriented cycle keeps its level. -/
structure CapStretch {V : Type*} (D E : SlicedCycle V) (v : V) : Prop where
  next : E.next=D.next
  fixed : ∀ w, w≠v → E.level w=D.level w
  extremum :
    (D.level (D.next.symm v)<D.level v ∧ D.level (D.next v)<D.level v ∧ E.level v=D.level v+1) ∨
    (D.level v<D.level (D.next.symm v) ∧ D.level v<D.level (D.next v) ∧ D.level v=E.level v+1)

namespace CapStretch

variable {V : Type*} [DecidableEq V] {D E : SlicedCycle V} {v : V} (h : CapStretch D E v)

omit [DecidableEq V] in
private theorem next_ne (w : V) : D.next w≠w := fun e => D.long w (by rw [e,e])

omit [DecidableEq V] in
private theorem back_ne : D.next.symm v≠v := by
  intro e
  exact next_ne v (D.next.symm_apply_eq.mp e).symm

omit [DecidableEq V] in
include h in
theorem rising (w : V) :
    (E.level w < E.level (E.next w)) ↔ D.level w < D.level (D.next w) := by
  rw [h.next]
  by_cases atV : w=v
  · subst w
    rw [h.fixed _ (next_ne v)]
    rcases h.extremum with e|e <;> omega
  · rw [h.fixed w atV]
    by_cases following : D.next w=v
    · obtain rfl : w=D.next.symm v := D.next.eq_symm_apply.mpr following
      rw [following]
      rcases h.extremum with e|e <;> omega
    · rw [h.fixed _ following]

include h in
theorem width (w : V) : E.width w =
    D.width w + if w=v ∨ D.next w=v then 1 else 0 := by
  unfold SlicedCycle.width
  rw [if_congr (h.rising w) rfl rfl,h.next]
  by_cases atV : w=v
  · subst w
    rw [h.fixed _ (next_ne v)]
    simp only [true_or,ite_true]
    rcases h.extremum with e|e <;> split <;> omega
  · rw [h.fixed w atV]
    by_cases following : D.next w=v
    · obtain rfl : w=D.next.symm v := D.next.eq_symm_apply.mpr following
      rw [following]
      simp only [or_true,ite_true]
      rcases h.extremum with e|e <;> split <;> omega
    · simp [following,atV,h.fixed _ following]

/-- Retain the old section point on each edge. On the edge out of the cap
the old label now occurs one step after the new tip. -/
def keep (p : D.Node) : E.Node :=
  ⟨p.1,p.2.val+(if p.1=v then 1 else 0),by
    rw [h.width]
    by_cases a : p.1=v
    · simpa [a] using p.2.isLt
    · simp [a]
      have := p.2.isLt
      split <;> omega⟩

private theorem keep_edge (p : D.Node) : (h.keep p).1=p.1 := rfl
private theorem keep_index (p : D.Node) : (h.keep p).2.val=p.2.val+if p.1=v then 1 else 0 := rfl

theorem keep_slice (p : D.Node) : E.slice (h.keep p)=D.slice p := by
  rcases p with ⟨w,i⟩
  change (if E.level w < E.level (E.next w) then (E.level w:ℤ)+(i.val+(if w=v then 1 else 0):ℕ)
    else (E.level w:ℤ)-(i.val+(if w=v then 1 else 0):ℕ))=_
  rw [if_congr (h.rising w) rfl rfl]
  unfold SlicedCycle.slice
  by_cases a : w=v
  · subst w
    rcases h.extremum with e|e
    · simp [e.2.1.not_gt,e.2.2]
    · simp [e.2.2]
      omega
  · simp [a,h.fixed w a]

def incoming (D : SlicedCycle V) (v : V) : D.Node :=
  ⟨D.next.symm v,D.width (D.next.symm v)-1,by have := D.width_pos (D.next.symm v); omega⟩

omit [DecidableEq V] in
theorem incoming_end : D.perm (incoming D v)=D.start v := by
  change D.advance _=_
  rw [D.advance_end]
  · exact congrArg D.start (D.next.apply_symm_apply v)
  · change ¬D.width (D.next.symm v)-1+1 < D.width (D.next.symm v)
    have := D.width_pos (D.next.symm v)
    omega

/-- The last point on the incoming edge lies at the old cap height. -/
def first : E.Node := ⟨D.next.symm v,D.width (D.next.symm v),by
  rw [h.width,D.next.apply_symm_apply]
  simp⟩

theorem first_slice : E.slice h.first=D.level v := by
  let w := D.next.symm v
  have next : D.next w=v := D.next.apply_symm_apply v
  change (if E.level w<E.level (E.next w) then (E.level w:ℤ)+D.width w else
    (E.level w:ℤ)-D.width w) = _
  rw [if_congr (h.rising w) rfl rfl,h.fixed w back_ne]
  unfold SlicedCycle.width
  rw [next]
  split_ifs <;> omega

private theorem keep_injective : Function.Injective h.keep := by
  rintro ⟨w,i⟩ ⟨u,j⟩ eq
  obtain rfl : w=u := congrArg Sigma.fst eq
  apply congrArg (Sigma.mk w)
  apply Fin.ext
  have idx := congrArg (fun a : E.Node => a.2.val) eq
  exact Nat.add_right_cancel idx

private theorem keep_ne_first (p : D.Node) : h.keep p≠h.first := by
  intro eq
  have ew : p.1=D.next.symm v := congrArg Sigma.fst eq
  have en := congrArg (fun a : E.Node => a.2.val) eq
  change p.2.val+(if p.1=v then 1 else 0)=D.width (D.next.symm v) at en
  have bound := p.2.isLt
  have nw : p.1≠v := ew ▸ back_ne
  rw [ite_eq_right nw,add_zero] at en
  exact bound.ne (en.trans (congrArg D.width ew.symm))

private theorem keep_ne_tip (p : D.Node) : h.keep p≠E.start v := by
  intro eq
  have ew : p.1=v := congrArg Sigma.fst eq
  have en := congrArg (fun a : E.Node => a.2.val) eq
  change p.2.val+(if p.1=v then 1 else 0)=0 at en
  simp [ew] at en

private theorem first_ne_tip : h.first≠E.start v :=
  fun e => back_ne (congrArg Sigma.fst e)

private def label : D.Node ⊕ Bool → E.Node
  | .inl p => h.keep p
  | .inr false => h.first
  | .inr true => E.start v

private theorem label_injective : Function.Injective h.label := by
  rintro (a|(_|_)) (b|(_|_)) e
  · exact congrArg Sum.inl (h.keep_injective e)
  · exact (h.keep_ne_first a e).elim
  · exact (h.keep_ne_tip a e).elim
  · exact (h.keep_ne_first b e.symm).elim
  · rfl
  · exact (h.first_ne_tip e).elim
  · exact (h.keep_ne_tip b e.symm).elim
  · exact (h.first_ne_tip e.symm).elim
  · rfl

private theorem label_surjective : Function.Surjective h.label := by
  rintro ⟨w,⟨j,hj⟩⟩
  rw [h.width] at hj
  by_cases atV : w=v
  · subst w
    by_cases z : j=0
    · subst j
      exact ⟨.inr true,rfl⟩
    · have hi : j-1<D.width v := by simp at hj; omega
      refine ⟨.inl ⟨v,j-1,hi⟩,congrArg (Sigma.mk v) (Fin.ext ?_)⟩
      change j-1+(if v=v then 1 else 0)=j
      simp
      omega
  · by_cases small : j<D.width w
    · refine ⟨.inl ⟨w,j,small⟩,congrArg (Sigma.mk w) (Fin.ext ?_)⟩
      exact (show j+(if w=v then 1 else 0)=j by simp [atV])
    · have endAt : D.next w=v := by
        by_contra ne
        simp [atV,ne] at hj
        omega
      obtain rfl : w=D.next.symm v := D.next.eq_symm_apply.mpr endAt
      simp [endAt] at hj
      exact ⟨.inr false,congrArg (Sigma.mk _) (Fin.ext (by change D.width _=j; omega))⟩

private theorem first_step : E.perm (h.keep (incoming D v))=h.first := by
  let w := D.next.symm v
  have wv : D.next w=v := D.next.apply_symm_apply v
  have nw : w≠v := back_ne
  have width : E.width w = D.width w+1 := by simp [h.width,wv]
  have pos := D.width_pos w
  have idx : (h.keep (incoming D v)).2.val+1 = D.width w := by
    change D.width w-1+(if w=v then 1 else 0)+1=D.width w
    rw [ite_eq_right nw,add_zero]
    omega
  change E.advance _=_
  rw [E.advance_inside (by change _ < E.width w; rw [idx,width]; omega)]
  exact congrArg (Sigma.mk w) (Fin.ext idx)

private theorem tip_step : E.perm h.first=E.start v := by
  change E.advance _=_
  rw [E.advance_end]
  · exact congrArg E.start ((Equiv.congr_fun h.next _).trans (D.next.apply_symm_apply v))
  · change ¬D.width (D.next.symm v)+1<E.width (D.next.symm v)
    simp [h.width]

private theorem last_step : E.perm (E.start v)=h.keep (D.perm (incoming D v)) := by
  rw [incoming_end]
  change E.advance (E.start v)=h.keep (D.start v)
  rw [E.advance_inside (by change 1 < E.width v; simp [h.width,D.width_pos v])]
  exact congrArg (Sigma.mk v) (Fin.ext (by change 1=0+(if v=v then 1 else 0); simp))

private theorem other_step (p : D.Node) (ne : p≠incoming D v) :
    E.perm (h.keep p)=h.keep (D.perm p) := by
  rcases p with ⟨w,i⟩
  let p : D.Node := ⟨w,i⟩
  have idx : (h.keep p).2.val = i.val+(if w=v then 1 else 0) := rfl
  have bound := i.isLt
  change E.advance (h.keep p)=h.keep (D.advance p)
  by_cases inside : i.val+1<D.width w
  · rw [D.advance_inside (p := p) inside]
    have room : (h.keep p).2.val+1<E.width (h.keep p).1 := by
      change _ < E.width w
      rw [idx,h.width]
      by_cases eq : w=v
      · rw [ite_eq_left eq,ite_eq_left (Or.inl eq)]
        omega
      · rw [ite_eq_right eq]
        split <;> omega
    rw [E.advance_inside room]
    apply congrArg (Sigma.mk w)
    apply Fin.ext
    change i.val+(if w=v then 1 else 0)+1=i.val+1+(if w=v then 1 else 0)
    omega
  · have last : i.val+1=D.width w := by omega
    have nextAway : D.next w≠v := by
      intro e
      obtain rfl : w=D.next.symm v := D.next.eq_symm_apply.mpr e
      apply ne
      apply congrArg (Sigma.mk (D.next.symm v))
      exact Fin.ext (by change i.val=D.width (D.next.symm v)-1; omega)
    rw [D.advance_end (p := p) inside]
    have stop : ¬(h.keep p).2.val+1<E.width (h.keep p).1 := by
      change ¬_ < E.width w
      rw [idx,h.width]
      by_cases eq : w=v
      · rw [ite_eq_left eq,ite_eq_left (Or.inl eq)]
        omega
      · rw [ite_eq_right eq,ite_eq_right (not_or.mpr ⟨eq,nextAway⟩)]
        omega
    rw [E.advance_end stop]
    change E.start (E.next w)=h.keep (D.start (D.next w))
    rw [h.next]
    exact congrArg (Sigma.mk (D.next w)) (Fin.ext (by
      change 0=0+(if D.next w=v then 1 else 0)
      simp [nextAway]))

/-- Raising or lowering a cap introduces exactly two consecutive section
points, with the positive traversal and every other slice preserved. -/
noncomputable def splice : SectionSplice D E (incoming D v) where
  labels := Equiv.ofBijective h.label ⟨h.label_injective,h.label_surjective⟩
  slice := h.keep_slice
  start := h.first_step
  middle := h.tip_step
  finish := h.last_step
  other := h.other_step

theorem splice_site : E.slice h.splice.first=D.slice (D.perm (incoming D v)) := by
  rw [incoming_end,D.start_slice]
  exact h.first_slice

end CapStretch

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
