import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SlabReadings
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WindowMoves

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set Submission.Lib.RectangularDiagrams

namespace SlicedCycle

theorem determined {V : Type*} {D E : SlicedCycle V} (next : D.next=E.next) (level : D.level=E.level) : D=E := by
  cases D
  cases E
  congr

end SlicedCycle

namespace CriticalSlab

/-- The labels of a fine cycle place the two ends of the horizontal edge in
the critical window and every other vertex outside it. -/
structure Occupies {V : Type*} (S : CriticalSlab V) (N : ℕ+) (D : SlicedCycle V) : Prop where
  next : D.next=S.geometry.next
  source : D.level S.edge∈Icc (S.lower*N.val) ((S.lower+1)*N.val)
  target : D.level S.after∈Icc (S.lower*N.val) ((S.lower+1)*N.val)
  away : ∀ v, v≠S.edge → v≠S.after → D.level v<S.lower*N.val ∨ (S.lower+1)*N.val<D.level v

namespace Occupies

variable {V : Type*} {S : CriticalSlab V} {N : ℕ+} {D E : SlicedCycle V} (x : S.Occupies N D)

include x in
theorem contained (p : D.Node) (eq : p.1=S.edge) : D.slice p∈S.interval N := by
  have limits := D.slice_between p
  rw [eq,x.next] at limits
  have ⟨ls,hs⟩ := x.source
  have ⟨lt,ht⟩ := x.target
  change _∈Icc _ _
  unfold after at lt ht
  exact ⟨by omega,by omega⟩

def window : EdgeWindow V where
  base := D
  a := S.edge
  lo := S.lower*N.val
  hi := (S.lower+1)*N.val
  wide := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) N.2
  outside v a b := x.away v a (by simpa only [←x.next,after] using b)

def placement (y : S.Occupies N E) : x.window.Placement where
  u := E.level S.edge
  v := E.level S.after
  hu := y.source
  hv := y.target
  ne := by
    have ne := (E.sloped S.edge).symm
    rwa [y.next] at ne

theorem placement_cycle [DecidableEq V] (y : S.Occupies N E)
    (fixed : ∀ v, v≠S.edge → v≠S.after → D.level v=E.level v) : (x.placement y).cycle=E := by
  apply SlicedCycle.determined (D := (x.placement y).cycle) (x.next.trans y.next.symm)
  funext v
  have b : x.window.b=S.after := congrArg (fun n : Equiv.Perm V => n S.edge) x.next
  change (x.placement y).number v=E.level v
  by_cases a : v=S.edge
  · subst v
    exact (x.placement y).first
  by_cases c : v=S.after
  · subst v
    rw [←b,(x.placement y).second]
    exact congrArg E.level b.symm
  · rw [(x.placement y).other v a (fun eq => c (eq.trans b))]
    exact fixed v a c

theorem fits [Fintype V] (A : PlaneBasis) (iso : FlatEdge.Isolated S.geometry S.edge (S.plane S.lower) A) :
    x.window.Fits (S.lanes A N iso).ranked where
  left := congrArg (fun n : Equiv.Perm V => n.symm S.edge) x.next
  mid := rfl
  right := congrArg (fun n : Equiv.Perm V => n S.edge) x.next
  band i h := by
    obtain ⟨lo,hi⟩ := h
    exact ⟨Nat.cast_le.mpr lo,Nat.cast_le.mpr hi⟩

end Occupies

variable {V : Type*} [Fintype V] [Nonempty V] (S : CriticalSlab V) (A : PlaneBasis) (N : ℕ+)
  (iso : FlatEdge.Isolated S.geometry S.edge (S.plane S.lower) A)

include iso in
theorem join {C D : SectionChart V} (c : S.Occupies N C.cycle) (d : S.Occupies N D.cycle)
    (fixed : ∀ v, v≠S.edge → v≠S.after → C.cycle.level v=D.cycle.level v)
    (mc : MeasuredSections S.geometry S.plane N C) (md : MeasuredSections S.geometry S.plane N D)
    (gen : ∀ b, InjOn (fun p => axis b (A.linear p)) (range C.point ∪ range D.point))
    {b : Bool} {G H : Grid} (l : (C.transformed A).reads b G) (r : (D.transformed A).reads b H) : Relation.EqvGen Move G H := by
  classical
  have moves := (c.fits A iso).moves (S.lanes A N iso).ranked_separated (c.placement c) (c.placement d)
  rw [c.placement_cycle c (fun _ _ _ => rfl),c.placement_cycle d fixed] at moves
  exact moves b G H (S.reading A N iso mc c.contained (fun i => (gen i).mono subset_union_left) l)
    (S.reading A N iso md d.contained (fun i => (gen i).mono subset_union_right) r)

end CriticalSlab
end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
