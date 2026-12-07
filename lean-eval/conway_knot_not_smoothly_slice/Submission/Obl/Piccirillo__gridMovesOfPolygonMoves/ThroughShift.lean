import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallFrame
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.ChartEquivalence

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set

/-- Shift the index of a vertex lying strictly between its neighbors by one
plane in the forward direction of traversal. -/
structure ThroughShift {V : Type*} (D E : SlicedCycle V) (v : V) : Prop where
  next : E.next=D.next
  fixed : ∀ w, w≠v → E.level w=D.level w
  shift :
    (D.level (D.next.symm v)<D.level v ∧ D.level v<D.level (D.next v) ∧ E.level v=D.level v+1) ∨
    (D.level v<D.level (D.next.symm v) ∧ D.level (D.next v)<D.level v ∧ D.level v=E.level v+1)

namespace ThroughShift

variable {V : Type*} [DecidableEq V] {D E : SlicedCycle V} {v : V} (h : ThroughShift D E v)

omit [DecidableEq V] in
private theorem next_ne (w : V) : D.next w≠w := fun e => D.long w (by rw [e,e])

omit [DecidableEq V] in
private theorem back_ne : D.next.symm v≠v := fun e => next_ne v (D.next.symm_apply_eq.mp e).symm

omit [DecidableEq V] in
include h in
private theorem next_level_ne : D.level (D.next v)≠E.level v := by
  simpa only [h.next,h.fixed _ (next_ne v)] using E.sloped v

omit [DecidableEq V] in
include h in
theorem rising (w : V) : (E.level w<E.level (E.next w)) ↔ D.level w<D.level (D.next w) := by
  rw [h.next]
  by_cases e : w=v
  · subst w
    rw [h.fixed _ (next_ne v)]
    have := h.next_level_ne
    rcases h.shift with a|a <;> omega
  · rw [h.fixed _ e]
    by_cases f : D.next w=v
    · obtain rfl : w=D.next.symm v := D.next.eq_symm_apply.mpr f
      rw [f]
      rcases h.shift with a|a <;> omega
    · rw [h.fixed _ f]

include h in
theorem widths (w : V) : E.width w + (if w=v then 1 else 0) =
    D.width w + if D.next w=v then 1 else 0 := by
  unfold SlicedCycle.width
  rw [if_congr (h.rising w) rfl rfl,h.next]
  by_cases e : w=v
  · subst w
    rw [h.fixed _ (next_ne v),ite_eq_right (next_ne v)]
    simp only [ite_true,add_zero]
    have := h.next_level_ne
    rcases h.shift with a|a <;> split <;> omega
  · rw [h.fixed _ e,ite_eq_right e,add_zero]
    by_cases f : D.next w=v
    · obtain rfl : w=D.next.symm v := D.next.eq_symm_apply.mpr f
      rw [f]
      simp only [ite_true]
      rcases h.shift with a|a <;> split <;> omega
    · simp [f,h.fixed _ f]

include h in
theorem in_width : E.width (D.next.symm v)=D.width (D.next.symm v)+1 := by
  simpa only [ite_eq_right back_ne,D.next.apply_symm_apply,ite_true,add_zero] using h.widths (D.next.symm v)

include h in
theorem out_width : E.width v+1=D.width v := by
  simpa only [ite_true,ite_eq_right (next_ne v),add_zero] using h.widths v

/-- The old labeled vertex moves to the last sample on its incoming edge. -/
def transferred : E.Node := ⟨D.next.symm v,D.width (D.next.symm v),by rw [h.in_width]; omega⟩

private def keep (p : D.Node) (notTip : ¬(p.1=v ∧ p.2.val=0)) : E.Node :=
  ⟨p.1,p.2.val-(if p.1=v then 1 else 0),by
    have width := h.widths p.1
    have bound := p.2.isLt
    by_cases e : p.1=v
    · have f : D.next p.1≠v := fun a => next_ne v ((congrArg D.next e).symm.trans a)
      rw [ite_eq_left e,ite_eq_right f] at width
      rw [ite_eq_left e]
      have := not_and.mp notTip e
      omega
    · rw [ite_eq_right e] at width ⊢
      split at width <;> omega⟩

def map (p : D.Node) : E.Node :=
  if e : p.1=v ∧ p.2.val=0 then h.transferred else h.keep p e

theorem tip_map : h.map (D.start v)=h.transferred := by
  rw [map,dite_eq_left ⟨rfl,rfl⟩]

private theorem retained {p : D.Node} (ne : ¬(p.1=v ∧ p.2.val=0)) : h.map p=h.keep p ne := by
  rw [map,dite_eq_right ne]

private theorem kept_ne_transfer (p : D.Node) (ne : ¬(p.1=v ∧ p.2.val=0)) : h.keep p ne≠h.transferred := by
  intro eq
  have ew : p.1=D.next.symm v := congrArg Sigma.fst eq
  have en := congrArg (fun a : E.Node => a.2.val) eq
  change p.2.val-(if p.1=v then 1 else 0)=D.width (D.next.symm v) at en
  have nw : p.1≠v := ew ▸ back_ne
  rw [ite_eq_right nw,Nat.sub_zero] at en
  exact p.2.isLt.ne (en.trans (congrArg D.width ew.symm))

omit [DecidableEq V] in
private theorem old_tip {p : D.Node} (atTip : p.1=v ∧ p.2.val=0) : p=D.start v := by
  rcases p with ⟨w,i⟩
  obtain ⟨rfl,eq⟩ := atTip
  exact congrArg (Sigma.mk w) (Fin.ext eq)

theorem map_edge (p : D.Node) : (h.map p).1=
    if p.1=v ∧ p.2.val=0 then D.next.symm v else p.1 := by
  by_cases tip : p.1=v ∧ p.2.val=0
  · rw [ite_eq_left tip,old_tip tip,h.tip_map]
    rfl
  · rw [ite_eq_right tip,h.retained tip]
    rfl

theorem map_injective : Function.Injective h.map := by
  intro a b eq
  by_cases x : a.1=v ∧ a.2.val=0
  · rw [old_tip x,h.tip_map] at eq
    by_cases y : b.1=v ∧ b.2.val=0
    · exact (old_tip x).trans (old_tip y).symm
    · exact (h.kept_ne_transfer _ y ((h.retained y).symm.trans eq.symm)).elim
  · rw [h.retained x] at eq
    by_cases y : b.1=v ∧ b.2.val=0
    · rw [old_tip y,h.tip_map] at eq
      exact (h.kept_ne_transfer _ x eq).elim
    · rw [h.retained y] at eq
      rcases a with ⟨w,i⟩
      rcases b with ⟨u,j⟩
      obtain rfl : w=u := congrArg Sigma.fst eq
      apply congrArg (Sigma.mk w)
      apply Fin.ext
      have hidx := congrArg (fun a : E.Node => a.2.val) eq
      change i.val-(if w=v then 1 else 0)=j.val-(if w=v then 1 else 0) at hidx
      change ¬(w=v ∧ i.val=0) at x
      change ¬(w=v ∧ j.val=0) at y
      by_cases eq : w=v
      · rw [ite_eq_left eq] at hidx
        have := not_and.mp x eq
        have := not_and.mp y eq
        omega
      · simpa [eq] using hidx

theorem map_surjective : Function.Surjective h.map := by
  rintro ⟨w,⟨j,hj⟩⟩
  by_cases e : w=v
  · subst w
    have width := h.out_width
    let p : D.Node := ⟨v,j+1,by omega⟩
    have ne : ¬(p.1=v ∧ p.2.val=0) := by simp [p]
    refine ⟨p,?_⟩
    rw [h.retained ne]
    exact congrArg (Sigma.mk v) (Fin.ext (by change j+1-(if v=v then 1 else 0)=j; simp))
  · by_cases small : j<D.width w
    · let p : D.Node := ⟨w,j,small⟩
      have ne : ¬(p.1=v ∧ p.2.val=0) := fun b => e b.1
      refine ⟨p,?_⟩
      rw [h.retained ne]
      exact congrArg (Sigma.mk w) (Fin.ext (by change j-(if w=v then 1 else 0)=j; simp [e]))
    · have width := h.widths w
      rw [ite_eq_right e,add_zero] at width
      have f : D.next w=v := by by_contra ne; rw [ite_eq_right ne] at width; omega
      obtain rfl : w=D.next.symm v := D.next.eq_symm_apply.mpr f
      rw [ite_eq_left f] at width
      exact ⟨D.start v,h.tip_map.trans (congrArg (Sigma.mk _) (Fin.ext (by change D.width _=j; omega)))⟩

noncomputable def nodes : D.Node ≃ E.Node := Equiv.ofBijective h.map ⟨h.map_injective,h.map_surjective⟩

theorem transferred_slice : E.slice h.transferred=D.level v := by
  let w := D.next.symm v
  have next : D.next w=v := D.next.apply_symm_apply v
  change (if E.level w<E.level (E.next w) then (E.level w:ℤ)+D.width w else
    (E.level w:ℤ)-D.width w) = _
  rw [if_congr (h.rising w) rfl rfl,h.fixed w back_ne]
  unfold SlicedCycle.width
  rw [next]
  split_ifs <;> omega

theorem map_slice (p : D.Node) : E.slice (h.map p)=D.slice p := by
  by_cases atV : p.1=v ∧ p.2.val=0
  · rw [old_tip atV,h.tip_map,h.transferred_slice,D.start_slice]
  · rw [h.retained atV]
    rcases p with ⟨w,i⟩
    change (if E.level w<E.level (E.next w) then (E.level w:ℤ)+(i.val-(if w=v then 1 else 0):ℕ)
      else (E.level w:ℤ)-(i.val-(if w=v then 1 else 0):ℕ))=_
    rw [if_congr (h.rising w) rfl rfl]
    unfold SlicedCycle.slice
    by_cases e : w=v
    · subst w
      have idx : i.val≠0 := fun z => atV ⟨rfl,z⟩
      rcases h.shift with a|a <;> simp [a.2.1,a.2.1.not_gt] <;> omega
    · simp [e,h.fixed _ e]

private theorem successor_tip : E.perm (h.map (D.start v))=h.map (D.perm (D.start v)) := by
  have width := h.out_width
  have pos := E.width_pos v
  rw [h.tip_map]
  change E.advance h.transferred=h.map (D.advance (D.start v))
  rw [E.advance_end (by change ¬D.width (D.next.symm v)+1<E.width (D.next.symm v); rw [h.in_width]; omega),
    D.advance_inside (by change 1<D.width v; omega)]
  have ne : ¬((⟨v,1,by omega⟩ : D.Node).1=v ∧ (⟨v,1,by omega⟩ : D.Node).2.val=0) := by simp
  change E.start (E.next (D.next.symm v))=h.map ⟨v,1,by omega⟩
  rw [h.retained ne]
  rw [h.next,D.next.apply_symm_apply]
  exact congrArg (Sigma.mk v) (Fin.ext (by change 0=1-(if v=v then 1 else 0); simp))

theorem map_perm (p : D.Node) : E.perm (h.map p)=h.map (D.perm p) := by
  by_cases atTip : p.1=v ∧ p.2.val=0
  · rw [old_tip atTip]
    exact h.successor_tip
  rw [h.retained atTip]
  rcases p with ⟨w,i⟩
  let p : D.Node := ⟨w,i⟩
  let k := if w=v then 1 else 0
  have idx : (h.keep p atTip).2.val=i.val-k := rfl
  have small : k ≤ i.val := by
    by_cases eq : w=v
    · have ne : i.val≠0 := fun z => atTip ⟨eq,z⟩
      simp [k,eq]; omega
    · simp [k,eq]
  have width : E.width w+k=D.width w+(if D.next w=v then 1 else 0) := h.widths w
  have bound := i.isLt
  change E.advance (h.keep p atTip)=h.map (D.advance p)
  by_cases inside : i.val+1<D.width w
  · rw [D.advance_inside (p := p) inside]
    have room : (h.keep p atTip).2.val+1<E.width (h.keep p atTip).1 := by
      change _ < E.width w
      rw [idx]
      split at width <;> omega
    rw [E.advance_inside room]
    let q : D.Node := ⟨w,i.val+1,inside⟩
    have ne : ¬(q.1=v ∧ q.2.val=0) := by simp [q]
    change _=h.map q
    rw [h.retained ne]
    exact congrArg (Sigma.mk w) (Fin.ext (by change i.val-k+1=i.val+1-k; omega))
  · have last : i.val+1=D.width w := by omega
    rw [D.advance_end (p := p) inside]
    change _=h.map (D.start (D.next w))
    by_cases following : D.next w=v
    · obtain rfl : w=D.next.symm v := D.next.eq_symm_apply.mpr following
      have zero : k=0 := ite_eq_right back_ne
      rw [following,h.tip_map]
      rw [E.advance_inside (by change _ < E.width (D.next.symm v); rw [idx,zero,Nat.sub_zero,last,h.in_width]; omega)]
      exact congrArg (Sigma.mk (D.next.symm v)) (Fin.ext (by change i.val-k+1=D.width _; omega))
    · rw [ite_eq_right following] at width
      rw [E.advance_end (by change ¬_ < E.width w; rw [idx]; omega)]
      have ne : ¬((D.start (D.next w)).1=v ∧ (D.start (D.next w)).2.val=0) := fun bad => following bad.1
      rw [h.retained ne]
      change E.start (E.next w)=_
      rw [h.next]
      exact congrArg (Sigma.mk (D.next w)) (Fin.ext (by change 0=0-(if D.next w=v then 1 else 0); simp))

/-- A monotone vertex relocated within a plateau keeps all section readings,
including the positive traversal and both physical coordinates. -/
noncomputable def chartEquiv (A : WallFrame D) (B : WallFrame E)
    (pos : A.pos=B.pos) (normal : A.normal=B.normal) (height : A.height=B.height) :
    ChartEquiv A.chart B.chart where
  nodes := h.nodes
  perm := h.map_perm
  slice := h.map_slice
  point p := by
    change D.Node at p
    change screen (B.sectionPoint (h.map p))=screen (A.sectionPoint p)
    apply congrArg screen
    by_cases tip : p.1=v ∧ p.2.val=0
    · rw [old_tip tip,h.tip_map,A.section_start]
      have eq : E.next h.transferred.1=v := (Equiv.congr_fun h.next _).trans (D.next.apply_symm_apply v)
      rw [B.section_end h.transferred,eq,← pos]
      rw [h.transferred_slice,← height,A.at_vertex,eq,pos,normal]
    · have edge : (h.map p).1=p.1 := by rw [h.retained tip]; rfl
      unfold WallFrame.sectionPoint WallFrame.fraction
      rw [h.map_slice,edge,h.next,← pos,← normal,← height]

end ThroughShift

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
