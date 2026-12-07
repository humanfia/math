import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.TightSections

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

namespace SlicedCycle

variable {V : Type*} (D : SlicedCycle V)

/-- Each directed edge owns its starting section and excludes its last one. -/
def owns (e : V) (j : ℤ) : Prop :=
  ((D.level e:ℤ)≤j ∧ j<D.level (D.next e)) ∨ ((D.level (D.next e):ℤ)<j ∧ j≤D.level e)

theorem owns_slice (p : D.Node) : D.owns p.1 (D.slice p) := D.slice_half_open p

def atPlane (e : V) (j : ℤ) (h : D.owns e j) : D.Node :=
  ⟨e,((j-(D.level e:ℤ)).natAbs),by
    unfold owns at h
    by_cases up : D.level e<D.level (D.next e)
    · simp only [width,up,ite_true]
      have pos : 0≤j-D.level e := by omega
      have eq := (Int.natCast_natAbs (j-D.level e)).trans (abs_of_nonneg pos)
      omega
    · simp only [width,up,ite_false]
      have neg : j-D.level e≤0 := by omega
      have eq := (Int.natCast_natAbs (j-D.level e)).trans (abs_of_nonpos neg)
      omega⟩

theorem atPlane_edge (e : V) (j : ℤ) (h : D.owns e j) : (D.atPlane e j h).1=e := rfl

theorem atPlane_slice (e : V) (j : ℤ) (h : D.owns e j) : D.slice (D.atPlane e j h)=j := by
  unfold owns at h
  by_cases up : D.level e<D.level (D.next e)
  · simp only [slice,atPlane,up,ite_true]
    have pos : 0≤j-D.level e := by omega
    rw [Int.natCast_natAbs,abs_of_nonneg pos]
    omega
  · simp only [slice,atPlane,up,ite_false]
    have neg : j-D.level e≤0 := by omega
    rw [(Int.natCast_natAbs (j-D.level e)).trans (abs_of_nonpos neg)]
    omega

theorem atPlane_self (p : D.Node) : D.atPlane p.1 (D.slice p) (D.owns_slice p)=p :=
  D.node_eq_of_edge_slice rfl (D.atPlane_slice ..)

/-- The next integer on this edge's oriented line, including its final endpoint. -/
def stepPlane (e : V) (j : ℤ) : ℤ :=
  if D.level e<D.level (D.next e) then j+1 else j-1

theorem perm_plane (p : D.Node) : D.slice (D.perm p)=D.stepPlane p.1 (D.slice p) :=
  D.directed_slice_step p

theorem perm_edge (p : D.Node) : (D.perm p).1 =
    if D.stepPlane p.1 (D.slice p)=D.level (D.next p.1) then D.next p.1 else p.1 := by
  change (D.advance p).1=_
  by_cases inside : p.2.val+1<D.width p.1
  · rw [D.advance_inside inside,ite_eq_right]
    intro eq
    have h := D.owns_slice (D.perm p)
    have e : (D.perm p).1=p.1 := by change (D.advance p).1=_; rw [D.advance_inside inside]
    rw [D.perm_plane,eq,e] at h
    simp [owns] at h
  · rw [D.advance_end inside]
    have lev := (D.perm_plane p).symm
    change _=D.slice (D.advance p) at lev
    rw [D.advance_end inside,D.start_slice] at lev
    rw [ite_eq_left lev]
    rfl

end SlicedCycle

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
