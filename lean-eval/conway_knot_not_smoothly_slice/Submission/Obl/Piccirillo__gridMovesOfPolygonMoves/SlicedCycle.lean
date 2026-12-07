import Submission.Lib.GridMoveCalculus

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Submission.Lib.GridMoveCalculus

/-- Directed polygon cycles with a numbered slice through each vertex. An
edge can span several slices, and its two endpoints have distinct heights. -/
structure SlicedCycle (V : Type*) where
  next : Equiv.Perm V
  long : ∀ v, next (next v) ≠ v
  level : V → ℕ
  sloped : ∀ v, level (next v) ≠ level v

namespace SlicedCycle

variable {V : Type*} (D : SlicedCycle V)

def width (v : V) : ℕ := if D.level v < D.level (D.next v) then
  D.level (D.next v) - D.level v else D.level v - D.level (D.next v)

theorem width_pos (v : V) : 0 < D.width v := by
  have := D.sloped v
  unfold width
  split <;> omega

abbrev Node := (v : V) × Fin (D.width v)

def start (v : V) : D.Node := ⟨v,0,D.width_pos v⟩

private def lastNode (v : V) : D.Node := ⟨v,D.width v-1,by have := D.width_pos v; omega⟩

def advance (p : D.Node) : D.Node :=
  if h : p.2.val+1 < D.width p.1 then ⟨p.1,p.2.val+1,h⟩ else D.start (D.next p.1)

private def retreat (p : D.Node) : D.Node :=
  if h : p.2.val = 0 then D.lastNode (D.next.symm p.1) else ⟨p.1,p.2.val-1,by have := p.2.isLt; omega⟩

theorem advance_inside {p : D.Node} (h : p.2.val+1 < D.width p.1) :
    D.advance p = ⟨p.1,p.2.val+1,h⟩ := by rw [advance,dite_eq_left h]

theorem advance_end {p : D.Node} (h : ¬p.2.val+1 < D.width p.1) :
    D.advance p = D.start (D.next p.1) := by rw [advance,dite_eq_right h]

private theorem retreat_inside {p : D.Node} (h : p.2.val ≠ 0) :
    D.retreat p = ⟨p.1,p.2.val-1,by have := p.2.isLt; omega⟩ := by
  rw [retreat,dite_eq_right h]

private theorem retreat_start (v : V) :
    D.retreat (D.start v) = D.lastNode (D.next.symm v) := by
  rw [retreat,dite_eq_left (by rfl)]
  rfl

private theorem retreat_advance (p : D.Node) : D.retreat (D.advance p) = p := by
  rcases p with ⟨v,⟨k,hk⟩⟩
  by_cases e : k+1 < D.width v
  · rw [D.advance_inside (p := ⟨v,⟨k,hk⟩⟩) e, D.retreat_inside (show k+1 ≠ 0 by omega)]
    rfl
  · rw [D.advance_end (p := ⟨v,⟨k,hk⟩⟩) e, D.retreat_start, Equiv.symm_apply_apply]
    apply congrArg (Sigma.mk v)
    exact Fin.ext (show D.width v-1 = k by omega)

private theorem advance_retreat (p : D.Node) : D.advance (D.retreat p) = p := by
  rcases p with ⟨v,⟨k,hk⟩⟩
  by_cases e : k=0
  · subst k
    change D.advance (D.retreat (D.start v)) = D.start v
    rw [D.retreat_start,D.advance_end]
    · exact congrArg D.start (D.next.apply_symm_apply v)
    change ¬D.width (D.next.symm v)-1+1 < D.width (D.next.symm v)
    have := D.width_pos (D.next.symm v)
    omega
  · rw [D.retreat_inside (p := ⟨v,⟨k,hk⟩⟩) e, D.advance_inside (show k-1+1 < D.width v by omega)]
    apply congrArg (Sigma.mk v)
    exact Fin.ext (show k-1+1 = k by omega)

/-- Traversal visits every intermediate slice of an edge in its orientation. -/
def perm : Equiv.Perm D.Node := ⟨D.advance,D.retreat,D.retreat_advance,D.advance_retreat⟩

private theorem next_ne (v : V) : D.next v ≠ v := by
  intro e
  exact D.long v (by rw [e,e])

theorem perm_long (p : D.Node) : D.perm (D.perm p) ≠ p := by
  rcases p with ⟨v,⟨k,hk⟩⟩
  intro e
  change D.advance (D.advance ⟨v,⟨k,hk⟩⟩) = _ at e
  by_cases e₁ : k+1 < D.width v
  · rw [D.advance_inside (p := ⟨v,⟨k,hk⟩⟩) e₁] at e
    by_cases e₂ : k+1+1 < D.width v
    · rw [D.advance_inside e₂] at e
      have bad := congrArg (fun q : D.Node => q.2.val) e
      change k+1+1 = k at bad
      omega
    · rw [D.advance_end e₂] at e
      exact D.next_ne v (congrArg Sigma.fst e)
  · rw [D.advance_end (p := ⟨v,⟨k,hk⟩⟩) e₁] at e
    by_cases e₂ : 1 < D.width (D.next v)
    · rw [D.advance_inside e₂] at e
      exact D.next_ne v (congrArg Sigma.fst e)
    · rw [D.advance_end e₂] at e
      exact D.long v (congrArg Sigma.fst e)

def slice (p : D.Node) : ℤ := if D.level p.1 < D.level (D.next p.1) then
  (D.level p.1 : ℤ)+p.2.val else (D.level p.1 : ℤ)-p.2.val

theorem start_slice (v : V) : D.slice (D.start v) = D.level v := by simp [slice,start]

theorem directed_slice_step (p : D.Node) : D.slice (D.perm p) =
    if D.level p.1 < D.level (D.next p.1) then D.slice p+1 else D.slice p-1 := by
  rcases p with ⟨v,⟨k,hk⟩⟩
  let p : D.Node := ⟨v,⟨k,hk⟩⟩
  change D.slice (D.advance p) = if D.level v<D.level (D.next v) then D.slice p+1 else D.slice p-1
  by_cases e : k+1 < D.width v
  · rw [D.advance_inside (p := p) e]
    by_cases inc : D.level v < D.level (D.next v) <;> simp [slice,p,inc] <;> omega
  · rw [D.advance_end (p := p) e,D.start_slice]
    have ne := D.sloped v
    by_cases inc : D.level v < D.level (D.next v) <;>
      simp [width,inc] at hk e <;> simp [slice,p,inc] <;> omega

theorem slice_step (p : D.Node) : D.slice (D.perm p) = D.slice p - 1 ∨
    D.slice (D.perm p) = D.slice p + 1 := by
  rw [D.directed_slice_step]
  split <;> simp

abbrev Columns := {v : D.Node // D.slice v % 2 = 1}
abbrev Rows := {v : D.Node // D.slice v % 2 = 0}

private theorem forward_color (v : D.Node) :
    D.slice (D.perm v) % 2 = 1 - D.slice v % 2 := by
  have := D.slice_step v
  omega

private theorem reverse_color (v : D.Node) :
    D.slice (D.perm.symm v) % 2 = 1 - D.slice v % 2 := by
  have h := D.forward_color (D.perm.symm v)
  rw [Equiv.apply_symm_apply] at h
  omega

private def forward : D.Columns ≃ D.Rows where
  toFun v := ⟨D.perm v.val,by rw [D.forward_color,v.property]; decide⟩
  invFun v := ⟨D.perm.symm v.val,by rw [D.reverse_color,v.property]; decide⟩
  left_inv v := Subtype.ext (D.perm.symm_apply_apply _)
  right_inv v := Subtype.ext (D.perm.apply_symm_apply _)

private def backward : D.Columns ≃ D.Rows where
  toFun v := ⟨D.perm.symm v.val,by rw [D.reverse_color,v.property]; decide⟩
  invFun v := ⟨D.perm v.val,by rw [D.forward_color,v.property]; decide⟩
  left_inv v := Subtype.ext (D.perm.apply_symm_apply _)
  right_inv v := Subtype.ext (D.perm.symm_apply_apply _)

/-- The X of a column meets the following row and its O the preceding row. -/
def incidence : Incidence D.Columns D.Rows :=
  ⟨D.forward,D.backward,fun c e => D.perm_long c.val <|
    (congrArg D.perm (congrArg Subtype.val e)).trans (D.perm.apply_symm_apply _)⟩

theorem incidence_adjacent (v : D.Columns) (b : Bool) :
    D.slice (D.incidence.markRow b v).val = D.slice v.val - 1 ∨
    D.slice (D.incidence.markRow b v).val = D.slice v.val + 1 := by
  cases b
  · change D.slice (D.perm.symm v.val) = _ ∨ D.slice (D.perm.symm v.val) = _
    have h := D.slice_step (D.perm.symm v.val)
    rw [Equiv.apply_symm_apply] at h
    omega
  · exact D.slice_step v.val

end SlicedCycle

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
