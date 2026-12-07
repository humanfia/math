import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.UnitFlipLabels

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.UnitFlip

open Classical

variable {V : Type*} [DecidableEq V] {D E : SlicedCycle V} {a : V} (h : UnitFlip D E a)

include h in
private theorem tick_address {x : V} {i : ℕ} (hi : i<D.width x) :
    E.tick (address D a x i).1 (address D a x i).2 =
      if through D a ∧ x=a then (a,0) else address D a (D.tick x i).1 (D.tick x i).2 := by
  classical
  by_cases xa : x=a
  · subst x
    have z : i=0 := by have := h.middle_width.1; omega
    subst i
    by_cases g : through D a <;>
      simp [SlicedCycle.tick,address,h.left_width,h.middle_width.1,h.next,D.next.apply_symm_apply,g,next_ne a]
  by_cases xb : x=D.next a
  · subst x
    have ena : D.next (D.next a)≠a := D.long a
    have enb := next_ne (D := D) (D.next a)
    by_cases g : through D a
    · have size := h.right_grows g
      by_cases interior : i+1<D.width (D.next a)
      · have new : i+1+1<E.width (D.next a) := by omega
        simp [SlicedCycle.tick,address,g,next_ne a,interior,new]
      · have new : ¬i+1+1<E.width (D.next a) := by omega
        simp [SlicedCycle.tick,address,g,next_ne a,interior,new,h.next,ena,enb]
    · have size := h.right_shrinks g
      by_cases z : i=0
      · subst i
        have inner : 1<D.width (D.next a) := by have := E.width_pos (D.next a); omega
        simp [SlicedCycle.tick,address,g,next_ne a,inner,h.middle_width.2,h.next]
      by_cases interior : i+1<D.width (D.next a)
      · have new : i<E.width (D.next a) := by omega
        simp [SlicedCycle.tick,address,g,next_ne a,interior,new,z,Nat.sub_add_cancel (by omega : 1 ≤ i)]
      · have new : ¬i-1+1<E.width (D.next a) := by omega
        simp [SlicedCycle.tick,address,g,next_ne a,interior,new,z,h.next,ena,enb]
  by_cases xl : x=D.next.symm a
  · subst x
    have new : i+1<E.width (D.next.symm a) := by rw [h.left_width]; omega
    by_cases interior : i+1<D.width (D.next.symm a)
    · simp [SlicedCycle.tick,address,left_ne,left_ne_right,interior,new]
    · have ends : i+1=D.width (D.next.symm a) := by omega
      simp [SlicedCycle.tick,address,left_ne,left_ne_right,h.left_width,D.next.apply_symm_apply,ends]
  · have size := h.other_width x xl xa xb
    have ya : D.next x≠a := fun eq => xl (D.next.eq_symm_apply.mpr eq)
    have yb : D.next x≠D.next a := D.next.injective.ne xa
    by_cases interior : i+1<D.width x <;>
      simp [SlicedCycle.tick,address,xa,xb,h.next,size,interior,ya,yb]

theorem keep_next {p : D.Node} (same : ¬(through D a ∧ p.1=a)) :
    E.perm (h.keep p)=h.keep (D.perm p) := by
  apply E.address_injective
  rw [E.address_perm,h.address_keep]
  change E.tick (address D a p.1 p.2.val).1 (address D a p.1 p.2.val).2=
    address D a (D.addressOf (D.perm p)).1 (D.addressOf (D.perm p)).2
  rw [D.address_perm,h.tick_address p.2.isLt,ite_eq_right same]

theorem split_first (g : through D a) : E.perm (h.keep (D.start a))=E.start a := by
  apply E.address_injective
  rw [E.address_perm]
  exact (h.tick_address (D.start a).2.isLt).trans (ite_eq_left ⟨g,rfl⟩)

omit [DecidableEq V] in
include h in
theorem split_second : E.perm (E.start a)=E.start (D.next a) := by
  change E.advance _=_
  rw [E.advance_end (by change ¬0+1<E.width a; rw [h.middle_width.2]; omega),h.next]
  rfl

theorem split_finish (g : through D a) : E.perm (E.start (D.next a))=h.keep (D.perm (D.start a)) := by
  have base : D.perm (D.start a)=D.start (D.next a) := by
    change D.advance _=_
    rw [D.advance_end (by change ¬0+1<D.width a; rw [h.middle_width.1]; omega)]
    rfl
  have long : 1<E.width (D.next a) := by rw [h.right_grows g]; have := D.width_pos (D.next a); omega
  rw [base]
  apply E.address_injective
  rw [E.address_perm,h.address_keep]
  simp [SlicedCycle.tick,address,SlicedCycle.start,next_ne a,g,long]

omit [DecidableEq V] in
include h in
theorem eq_start {p : D.Node} (hit : p.1=a) : p=D.start a := by
  rcases p with ⟨x,⟨i,hi⟩⟩
  change x=a at hit
  subst x
  apply D.address_injective
  refine Prod.ext ?_ ?_
  · rfl
  change i=0
  have := h.middle_width.1
  omega

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.UnitFlip
