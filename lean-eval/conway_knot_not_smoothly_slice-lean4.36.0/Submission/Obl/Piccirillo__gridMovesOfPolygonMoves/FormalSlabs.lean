import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SectionClock
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SpatialTracks

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set

namespace SlicedCycle

variable {V : Type*} (D : SlicedCycle V)

def lowOrd (p : D.Node) : ℕ := min (D.ord p) (D.ord (D.perm p))

noncomputable def dir (p : D.Node) (s : ℝ) := if D.ord p<D.ord (D.perm p) then s else 1-s

theorem dir_mem (p : D.Node) {s : ℝ} (hs : s∈Ioo 0 1) : D.dir p s∈Ico 0 1 := by
  unfold dir
  split
  · exact ⟨hs.1.le,hs.2⟩
  · exact ⟨by linarith [hs.2],by linarith [hs.1]⟩

theorem physical_directed (h : ℕ → ℝ) (p : D.Node) (s : ℝ) :
    D.physical h p (D.dir p s)=(1-s)*h (D.lowOrd p)+s*h (D.lowOrd p+1) := by
  rcases D.ord_step p with ⟨_,step⟩|⟨_,step⟩
  · simp [dir,physical,lowOrd,step]
  · simp [dir,physical,lowOrd,step,add_comm]

theorem same_low {p q : D.Node} (edge : p.1=q.1) (plane : D.lowOrd p=D.lowOrd q) : p=q := by
  have hp := D.ord_step p
  have hq := D.ord_step q
  rw [edge] at hp
  apply D.node_eq_of_edge_slice edge
  rw [←D.cast_ord,←D.cast_ord]
  unfold lowOrd at plane
  omega

end SlicedCycle

namespace HeightRuler

variable {V : Type*} {M : CycleMovie V} (r : HeightRuler M)

theorem ordinal_as_ord (p : r.cycle.Node) : r.ordinal p=r.cycle.ord p := by
  apply Nat.cast_injective (R := ℤ)
  rw [r.cycle.cast_ord,r.slice_eq_ordinal]

theorem low_ord (p : r.cycle.Node) : r.ordinal (r.lowNode p)=r.cycle.lowOrd p := by
  by_cases up : r.rises p
  · simp only [lowNode,up,ite_true,SlicedCycle.lowOrd,← r.ordinal_as_ord,min_eq_left up.le]
  · simp only [lowNode,up,ite_false,SlicedCycle.lowOrd,← r.ordinal_as_ord,min_eq_right (le_of_not_gt up)]

theorem directed_as_dir (p : r.cycle.Node) (s : ℝ) : r.directedTime p s = r.cycle.dir p s := by
  simp only [directedTime,rises,SlicedCycle.dir,←r.ordinal_as_ord]

end HeightRuler

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
