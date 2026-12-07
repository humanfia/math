import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.LaneReadings

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.FlatLanes

open Set

variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] (P : FlatLanes V) {D E : SlicedCycle V}

/-- Moving either endpoint of the horizontal edge one section at a time is
a cap move or a relabeling until it reaches the other endpoint. -/
theorem lower (sep : P.Separated) (v : V) (next : E.next=D.next)
    (fixed : ∀ w, w≠v → E.level w=D.level w) (down : D.level v=E.level v+1)
    (adj : P.incident (D.next.symm v) v) (old : (D.level v:ℤ)∈P.band)
    (new : (E.level v:ℤ)∈P.band) : P.Moves D E := by
  have lt := D.sloped (D.next.symm v)
  have rt := D.sloped v
  rw [D.next.apply_symm_apply] at lt
  have left : E.level (E.next.symm v)=D.level (D.next.symm v) := by
    rw [next,fixed _ UnitFlip.left_ne]
  have right : E.level (E.next v)=D.level (D.next v) := by rw [next,fixed _ (UnitFlip.next_ne v)]
  have el := E.sloped (E.next.symm v)
  rw [E.next.apply_symm_apply,left] at el
  have er := E.sloped v
  rw [right] at er
  have back (w : V) (ne : w≠v) := (fixed w ne).symm
  have other : P.incident (E.next.symm v) v := next ▸ adj
  by_cases prev : D.level (D.next.symm v)<D.level v
  · by_cases following : D.level (D.next v)<D.level v
    · apply Moves.symm (P.cap sep (v := v) (D := E) (E := D) ⟨next.symm,back,.inl ?_⟩ other new)
      exact ⟨by omega,by omega,down⟩
    · apply Moves.symm (P.through_vertex sep (v := v) (D := E) (E := D) ⟨next.symm,back,.inl ?_⟩ other new)
      exact ⟨by omega,by omega,down⟩
  · by_cases following : D.level (D.next v)<D.level v
    · exact P.through_vertex sep ⟨next,fixed,.inr ⟨by omega,following,down⟩⟩ adj old
    · exact P.cap sep ⟨next,fixed,.inr ⟨by omega,by omega,down⟩⟩ adj old

/-- When neighboring endpoints occupy consecutive planes, reversing their
order inserts one corner on a monotone arc or relabels an existing cap. -/
theorem unit_flip (sep : P.Separated) {a : V} (h : UnitFlip D E a)
    (left : D.next.symm a=P.left) (mid : a=P.mid) (right : D.next a=P.right)
    (first : (D.level a:ℤ)∈P.band) (last : (D.level (D.next a):ℤ)∈P.band) : P.Moves D E := by
  have ranked : (P.chart D).WithinOrder (P.chart E) h.keep := by
    apply P.order_of_shift _ h.keep_injective h.keep_slice
    · intro p
      rcases h.keep_edges p with eq|⟨x,j,y⟩|⟨x,j,y⟩
      · exact .inl eq
      · exact .inr ⟨j ▸ first,.inr (.inl (x.trans mid)),.inl (y.trans left)⟩
      · exact .inr ⟨j ▸ last,.inr (.inr (x.trans right)),.inr (.inl (y.trans mid))⟩
    · apply Or.inl
      intro p _
      rcases h.keep_edges p with eq|⟨x,_,y⟩|⟨x,_,y⟩
      · rw [eq]; omega
      · rw [y,left,x,mid]
        simp
      · rw [y,mid,x,right]
        simp
  classical
  by_cases g : UnitFlip.through D a
  · let S := h.splice g
    have dst : D.perm (D.start a)=D.start (D.next a) := by
      change D.advance _=_
      rw [D.advance_end (by change ¬0+1<D.width a; rw [h.middle_width.1]; omega)]
      rfl
    have e0 : S.first=E.start a := rfl
    have e1 : (S.keep (D.perm (D.start a))).1=D.next a := by
      change (h.keep (D.perm (D.start a))).1=D.next a
      rw [dst]
      exact (h.keep_right_grow rfl g).1
    have jl : E.slice S.first=D.level (D.next a) := by rw [e0,E.start_slice,h.a_level]
    have lev : E.slice S.first=D.slice (D.perm (D.start a)) := by rw [dst,D.start_slice,jl]
    apply P.moves_of_splice sep S ranked lev (jl ▸ last) (.inr (.inl mid)) (.inr (.inr (e1.trans right))) (.inl ?_)
    change P.index a+1=P.index (S.keep (D.perm (D.start a))).1
    rw [e1,right,mid]
    simp
  · let word : ChartEquiv D.blank E.blank :=
      ⟨h.equalLabels g,fun p => h.keep_next (fun e => g e.1),h.keep_slice,fun _ => rfl⟩
    intro b G H src tgt
    have eq := P.unique sep D src (reads_of_word (A := P.chart D) (B := P.chart E) word ranked tgt)
    exact eq ▸ .refl _

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.FlatLanes
