import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.UnitFlip

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.UnitFlip

variable {V : Type*} [DecidableEq V] {D E : SlicedCycle V} {a : V} (h : UnitFlip D E a)

open Classical in
private noncomputable def oldAddress (D : SlicedCycle V) (a y : V) (j : ℕ) : V × ℕ :=
  if y=D.next.symm a ∧ j=D.width (D.next.symm a) then (a,0)
  else if y=a then (D.next a,0)
  else if y=D.next a then (y,if through D a then j-1 else j+1)
  else (y,j)

theorem address_keep (p : D.Node) : E.addressOf (h.keep p)=address D a p.1 p.2.val := rfl

include h in
private theorem old_address {x : V} {i : ℕ} (valid : i<D.width x) :
    oldAddress D a (address D a x i).1 (address D a x i).2=(x,i) := by
  classical
  by_cases xa : x=a
  · subst x
    have z : i=0 := by have := h.middle_width.1; omega
    simp [address,oldAddress,z]
  by_cases xb : x=D.next a
  · subst x
    have lr := (left_ne_right (D := D) (a := a)).symm
    by_cases grow : through D a
    · simp [address,oldAddress,next_ne a,lr,grow]
    by_cases z : i=0
    · simp [address,oldAddress,next_ne a,left_ne.symm,grow,z]
    · simp [address,oldAddress,next_ne a,lr,grow,z,Nat.sub_add_cancel (by omega : 1 ≤ i)]
  · have notLast : ¬(x=D.next.symm a ∧ i=D.width (D.next.symm a)) := by
      rintro ⟨rfl,rfl⟩
      exact valid.false
    simp [address,oldAddress,xa,xb,notLast]

theorem keep_injective : Function.Injective h.keep := by
  intro p q eq
  apply D.address_injective
  exact (h.old_address p.2.isLt).symm.trans ((congrArg (fun z : E.Node =>
    oldAddress D a z.1 z.2.val) eq).trans (h.old_address q.2.isLt))

private theorem old_of_address {q : E.Node} (x : V) (i : ℕ) (hi : i<D.width x)
    (back : address D a x i=E.addressOf q) : ∃ p, h.keep p=q :=
  ⟨⟨x,i,hi⟩,E.address_injective back⟩

include h in
private theorem reached (q : E.Node) :
    (∃ p, h.keep p=q) ∨ (through D a ∧ (q=E.start a ∨ q=E.start (D.next a))) := by
  classical
  rcases q with ⟨y,⟨j,hj⟩⟩
  by_cases yl : y=D.next.symm a
  · subst y
    by_cases last : j=D.width (D.next.symm a)
    · subst j
      exact .inl (h.old_of_address a 0 (D.width_pos a) (by simp [address,SlicedCycle.addressOf]))
    · have prior : j<D.width (D.next.symm a) := by rw [h.left_width] at hj; omega
      exact .inl (h.old_of_address _ j prior (by simp [address,SlicedCycle.addressOf,left_ne,left_ne_right]))
  by_cases ya : y=a
  · subst y
    obtain rfl : j=0 := by have := h.middle_width.2; omega
    by_cases grow : through D a
    · exact .inr ⟨grow,.inl rfl⟩
    · exact .inl (h.old_of_address (D.next a) 0 (D.width_pos _) (by simp [address, next_ne a,grow,SlicedCycle.addressOf]))
  by_cases yb : y=D.next a
  · subst y
    by_cases grow : through D a
    · by_cases z : j=0
      · subst j
        exact .inr ⟨grow,.inr rfl⟩
      · have oldSize := h.right_grows grow
        apply Or.inl (h.old_of_address (D.next a) (j-1) (by omega) ?_)
        simp [address,next_ne a,grow,Nat.sub_add_cancel (by omega : 1≤j),SlicedCycle.addressOf]
    · have oldSize := h.right_shrinks grow
      exact .inl (h.old_of_address (D.next a) (j+1) (by omega) (by simp [address,next_ne a,grow,SlicedCycle.addressOf]))
  · exact .inl (h.old_of_address y j (hj.trans_eq (h.other_width _ yl ya yb)) (by simp [address,ya,yb,SlicedCycle.addressOf]))

private theorem image_excludes (g : through D a) (p : D.Node) :
    h.keep p≠E.start a ∧ h.keep p≠E.start (D.next a) := by
  rcases p with ⟨x,⟨i,hi⟩⟩
  have no {v : V} (ne : address D a x i≠(v,0)) : h.keep ⟨x,⟨i,hi⟩⟩≠E.start v :=
    fun hit => ne (congrArg E.addressOf hit)
  constructor
  · apply no
    by_cases xa : x=a
    · simp [address,xa,left_ne]
    by_cases xb : x=D.next a
    · simp [address,xb,g,next_ne a]
    · simp [address,xa,xb]
  · apply no
    by_cases xa : x=a
    · simp [address,xa,left_ne_right]
    by_cases xb : x=D.next a
    · simp [address,xb,g,next_ne a]
    · simp [address,xa,xb]

noncomputable def equalLabels (g : ¬through D a) : D.Node ≃ E.Node :=
  Equiv.ofBijective h.keep ⟨h.keep_injective,fun q => (h.reached q).resolve_right (fun no => g no.1)⟩

noncomputable def splitLabels (g : through D a) : D.Node ⊕ Bool ≃ E.Node := by
  let f : D.Node ⊕ Bool → E.Node := Sum.elim h.keep (fun b => if b then E.start (D.next a) else E.start a)
  apply Equiv.ofBijective f
  constructor
  · rintro (p|b) (q|c) eq
    · exact congrArg Sum.inl (h.keep_injective eq)
    · cases c
      · exact ((h.image_excludes g p).1 eq).elim
      · exact ((h.image_excludes g p).2 eq).elim
    · cases b
      · exact ((h.image_excludes g q).1 eq.symm).elim
      · exact ((h.image_excludes g q).2 eq.symm).elim
    · cases b <;> cases c
      · rfl
      · exact (next_ne a (congrArg Sigma.fst eq.symm)).elim
      · exact (next_ne a (congrArg Sigma.fst eq)).elim
      · rfl
  · intro q
    rcases h.reached q with ⟨p,hp⟩|⟨_,rfl|rfl⟩
    · exact ⟨.inl p,hp⟩
    · exact ⟨.inr false,rfl⟩
    · exact ⟨.inr true,rfl⟩

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.UnitFlip
