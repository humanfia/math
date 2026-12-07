import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.UnitFlipWord

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

namespace SlicedCycle

variable {V : Type*} (D : SlicedCycle V)

def planeAt (x : V) (i : ℕ) : ℤ :=
  if D.level x<D.level (D.next x) then (D.level x:ℤ)+i else (D.level x:ℤ)-i

theorem slice_address (p : D.Node) : D.slice p=D.planeAt p.1 p.2.val := rfl

end SlicedCycle

namespace UnitFlip

variable {V : Type*} [DecidableEq V] {D E : SlicedCycle V} {a : V} (h : UnitFlip D E a)

include h in
private theorem right_plane {i : ℕ} (valid : i<D.width (D.next a)) :
    E.planeAt (address D a (D.next a) i).1 (address D a (D.next a) i).2=D.planeAt (D.next a) i := by
  classical
  have fixed := h.fixed _ (D.long a) (next_ne (D.next a))
  have ne := D.sloped (D.next a)
  have other := E.sloped (D.next a)
  rw [h.next,h.b_level,fixed] at other
  by_cases g : through D a
  · simp only [address,ite_eq_right (next_ne a),ite_true,ite_eq_left g,SlicedCycle.planeAt,h.next,h.b_level,fixed]
    unfold through at g
    rcases h.left with l|l <;> rcases g with r|r <;> split_ifs <;> omega
  by_cases z : i=0
  · subst i
    simp [address,next_ne a,g,SlicedCycle.planeAt,h.a_level]
  · simp only [address,ite_eq_right (next_ne a),ite_true,ite_eq_right g,ite_eq_right z,SlicedCycle.planeAt,h.next,h.b_level,fixed]
    unfold through at g
    rcases h.left with l|l <;> split_ifs <;> omega

theorem keep_slice (p : D.Node) : E.slice (h.keep p)=D.slice p := by
  classical
  rcases p with ⟨x,⟨i,hi⟩⟩
  change E.planeAt (address D a x i).1 (address D a x i).2=D.planeAt x i
  by_cases xa : x=a
  · subst x
    have z : i=0 := by have := h.middle_width.1; omega
    subst i
    have fixed := h.fixed _ (left_ne (D := D) (a := a)) left_ne_right
    simp only [address,ite_true,SlicedCycle.planeAt,h.next,D.next.apply_symm_apply,fixed,
      h.a_level,SlicedCycle.width,Nat.cast_zero,add_zero,sub_zero,ite_self]
    rcases h.left with l|l <;> split_ifs <;> omega
  by_cases xb : x=D.next a
  · subst x
    exact h.right_plane hi
  simp only [address,ite_eq_right xa,ite_eq_right xb,SlicedCycle.planeAt,h.next,h.fixed x xa xb]
  by_cases xl : x=D.next.symm a
  · subst x
    rw [D.next.apply_symm_apply,h.a_level]
    rcases h.left with l|l <;> split_ifs <;> omega
  · rw [h.fixed _ (fun eq => xl (D.next.eq_symm_apply.mpr eq)) (D.next.injective.ne xa)]

theorem keep_edges (p : D.Node) :
    (h.keep p).1=p.1 ∨
    (p.1=a ∧ D.slice p=D.level a ∧ (h.keep p).1=D.next.symm a) ∨
    (p.1=D.next a ∧ D.slice p=D.level (D.next a) ∧ (h.keep p).1=a) := by
  by_cases xa : p.1=a
  · exact .inr (.inl ⟨xa,(congrArg D.slice (h.eq_start xa)).trans (D.start_slice a),(h.keep_middle xa).1⟩)
  by_cases xb : p.1=D.next a
  · by_cases g : through D a
    · exact .inl ((h.keep_right_grow xb g).1.trans xb.symm)
    by_cases z : p.2.val=0
    · have eq : p=D.start (D.next a) := D.address_injective (Prod.ext xb z)
      exact .inr (.inr ⟨xb,(congrArg D.slice eq).trans (D.start_slice _),congrArg Sigma.fst (h.keep_right_zero xb g z)⟩)
    · exact .inl ((h.keep_right_pred xb g z).1.trans xb.symm)
  · exact .inl (h.keep_other xa xb).1

noncomputable def splice (g : through D a) : SectionSplice D E (D.start a) where
  labels := h.splitLabels g
  slice := h.keep_slice
  start := h.split_first g
  middle := h.split_second
  finish := h.split_finish g
  other _ ne := h.keep_next (fun ⟨_,eq⟩ => ne (h.eq_start eq))

end UnitFlip

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
