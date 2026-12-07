import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.EdgeLocations
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SectionSplice

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open CapStretch

namespace SlicedCycle

variable {V : Type*} (D : SlicedCycle V)

def addressOf (p : D.Node) : V × ℕ := (p.1,p.2.val)

theorem address_injective : Function.Injective D.addressOf := by
  rintro ⟨v,i⟩ ⟨w,j⟩ eq
  obtain rfl : v=w := congrArg Prod.fst eq
  exact congrArg (Sigma.mk v) (Fin.ext (congrArg Prod.snd eq))

def tick (x : V) (i : ℕ) : V × ℕ := if i+1<D.width x then (x,i+1) else (D.next x,0)

theorem address_perm (p : D.Node) : D.addressOf (D.perm p)=D.tick p.1 p.2.val := by
  change D.addressOf (D.advance p)=_
  by_cases h : p.2.val+1<D.width p.1
  · rw [D.advance_inside h,tick,ite_eq_left h]
    rfl
  · rw [D.advance_end h,tick,ite_eq_right h]
    rfl

end SlicedCycle

/-- Swap the neighboring heights of the two ends of a single edge.
The incoming edge reaches one section farther after the swap. -/
structure UnitFlip {V : Type*} (D E : SlicedCycle V) (a : V) : Prop where
  next : E.next=D.next
  a_level : E.level a=D.level (D.next a)
  b_level : E.level (D.next a)=D.level a
  fixed : ∀ x, x≠a → x≠D.next a → E.level x=D.level x
  left : (D.level (D.next.symm a)<D.level a ∧ D.level (D.next a)=D.level a+1) ∨
    (D.level a<D.level (D.next.symm a) ∧ D.level a=D.level (D.next a)+1)

namespace UnitFlip

variable {V : Type*} {D E : SlicedCycle V} {a : V} (h : UnitFlip D E a)

theorem next_ne (v : V) : D.next v≠v := fun eq => D.long v (by rw [eq,eq])

theorem left_ne : D.next.symm a≠a := fun eq => next_ne a (D.next.symm_apply_eq.mp eq).symm

theorem left_ne_right : D.next.symm a≠D.next a := fun eq => D.long a (D.next.symm_apply_eq.mp eq).symm

theorem next_right_ne : D.next (D.next a)≠a := D.long a

include h in
private theorem end_fixed : E.level (D.next (D.next a))=D.level (D.next (D.next a)) :=
  h.fixed _ (next_right_ne (a := a)) (next_ne (D.next a))

include h in
private theorem left_fixed : E.level (D.next.symm a)=D.level (D.next.symm a) :=
  h.fixed _ left_ne left_ne_right

include h in
theorem middle_width : D.width a=1 ∧ E.width a=1 := by
  unfold SlicedCycle.width
  rw [h.next,h.a_level,h.b_level]
  rcases h.left with h|h <;> split_ifs <;> omega

include h in
theorem left_width : E.width (D.next.symm a)=D.width (D.next.symm a)+1 := by
  unfold SlicedCycle.width
  rw [h.next,D.next.apply_symm_apply,h.left_fixed,h.a_level]
  rcases h.left with h|h <;> split_ifs <;> omega

include h in
theorem other_width (x : V) (xl : x≠D.next.symm a) (xa : x≠a) (xb : x≠D.next a) :
    E.width x=D.width x := by
  have y1 : D.next x≠a := fun eq => xl (D.next.eq_symm_apply.mpr eq)
  have y2 : D.next x≠D.next a := D.next.injective.ne xa
  simp only [SlicedCycle.width,h.next,h.fixed x xa xb,h.fixed _ y1 y2]

/-- The second endpoint is a through vertex on the old diagram. -/
def through (D : SlicedCycle V) (a : V) : Prop :=
  (D.level a<D.level (D.next a) ∧ D.level (D.next a)<D.level (D.next (D.next a))) ∨
  (D.level (D.next a)<D.level a ∧ D.level (D.next (D.next a))<D.level (D.next a))

include h in
theorem right_grows (hR : through D a) : E.width (D.next a)=D.width (D.next a)+1 := by
  unfold through at hR
  unfold SlicedCycle.width
  rw [h.next,h.b_level,h.end_fixed]
  rcases h.left with h|h <;> rcases hR with hr|hr <;> split_ifs <;> omega

include h in
theorem right_shrinks (hR : ¬through D a) : D.width (D.next a)=E.width (D.next a)+1 := by
  unfold through at hR
  have ne := D.sloped (D.next a)
  have other := E.sloped (D.next a)
  rw [h.next,h.b_level,h.end_fixed] at other
  unfold SlicedCycle.width
  rw [h.next,h.b_level,h.end_fixed]
  rcases h.left with h|h <;> split_ifs <;> omega

open Classical in
/-- Relabel the three-edge word around the swap. -/
noncomputable def address [DecidableEq V] (D : SlicedCycle V) (a x : V) (i : ℕ) : V × ℕ :=
  if x=a then (D.next.symm a,D.width (D.next.symm a))
  else if x=D.next a then
    if through D a then (D.next a,i+1) else if i=0 then (a,0) else (D.next a,i-1)
  else (x,i)

include h in
private theorem address_bound [DecidableEq V] {x : V} {i : ℕ} (bound : i<D.width x) :
    (address D a x i).2<E.width (address D a x i).1 := by
  classical
  by_cases middle : x=a
  · simp [address,middle,h.left_width]
  by_cases right : x=D.next a
  · subst x
    by_cases g : through D a
    · simpa [address,next_ne a,g,h.right_grows g] using bound
    by_cases z : i=0
    · simpa [address,next_ne a,g,z] using E.width_pos a
    · have size := h.right_shrinks g
      simp [address,next_ne a,g,z]
      omega
  · simp only [address,ite_eq_right middle,ite_eq_right right]
    by_cases prev : x=D.next.symm a
    · subst x
      rw [h.left_width]
      omega
    · exact bound.trans_eq (h.other_width _ prev middle right).symm

noncomputable def keep [DecidableEq V] (p : D.Node) : E.Node :=
  ⟨(address D a p.1 p.2.val).1,(address D a p.1 p.2.val).2,h.address_bound p.2.isLt⟩

theorem keep_middle [DecidableEq V] {p : D.Node} (hp : p.1=a) :
    (h.keep p).1=D.next.symm a ∧ (h.keep p).2.val=D.width (D.next.symm a) := by simp [keep,address,hp]

theorem keep_right_grow [DecidableEq V] {p : D.Node} (hp : p.1=D.next a) (g : through D a) :
    (h.keep p).1=D.next a ∧ (h.keep p).2.val=p.2.val+1 := by simp [keep,address,hp,next_ne a,g]

theorem keep_right_zero [DecidableEq V] {p : D.Node} (hp : p.1=D.next a) (g : ¬through D a) (z : p.2.val=0) :
    h.keep p=E.start a := by
  apply E.address_injective
  simp [SlicedCycle.addressOf,keep,address,hp,next_ne a,g,z,SlicedCycle.start]

theorem keep_right_pred [DecidableEq V] {p : D.Node} (hp : p.1=D.next a) (g : ¬through D a) (z : p.2.val≠0) :
    (h.keep p).1=D.next a ∧ (h.keep p).2.val=p.2.val-1 := by simp [keep,address,hp,next_ne a,g,z]

theorem keep_other [DecidableEq V] {p : D.Node} (ha : p.1≠a) (hb : p.1≠D.next a) :
    (h.keep p).1=p.1 ∧ (h.keep p).2.val=p.2.val := by simp [keep,address,ha,hb]

end UnitFlip

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
