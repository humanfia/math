import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Realization
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.OuterLevels

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function
open Schoenflies (Plane IsJordanCurve IsPolygonal)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
  (PrePolygon exists_prePolygon_of_isJordanCurve)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (compact_subset_convex_of_frontier)

/-- A planar polygonal Jordan curve in a convex region has its whole
polygonal filling in the same region. -/
theorem polygonal_region_in_convex {A U : Set Plane} (jordan : IsJordanCurve A)
    (finite : IsPolygonal A) (cv : Convex ℝ U) (sub : A ⊆ U) :
    ∃ J : PolygonalCircle, J.carrier = A ∧ J.closedRegion ⊆ U := by
  obtain ⟨m,P,car⟩ := exists_prePolygon_of_isJordanCurve jordan finite
  let vert := P.vertex
  have adj (i : ZMod (m+3)) : vert i ≠ vert (i+1) := P.vertex_ne_succ i
  have twostep (i : ZMod (m+3)) : vert i ≠ vert ((i+1)+1) := by
    intro eq
    have same := P.vertex_inj eq
    apply PrePolygon.two_ne_zero' (m := m)
    linear_combination -same
  have meet (i j : ZMod (m+3)) (ne : i ≠ j) {z : Plane}
      (hx : z ∈ P.edge i) (hy : z ∈ P.edge j) : z = vert i ∨ z = vert (i+1) :=
    P.edges_meet i j ne ⟨hx,hy⟩
  let J : PolygonalCircle := {
    n := m+3
    three_le := by omega
    vertex := vert
    adjacent_ne := adj
    consecutive_inter := by
      intro i
      rw [show i+2 = (i+1)+1 by ring]
      ext z
      constructor
      · rintro ⟨ha,hb⟩
        have diff : i ≠ i+1 := fun eq => adj i (congrArg vert eq)
        rcases meet i (i+1) diff ha hb with base|point
        · rcases meet (i+1) i diff.symm hb ha with point|last
          · exact point
          · exact False.elim (twostep i (base.symm.trans last))
        · exact point
      · rintro rfl
        exact ⟨right_mem_segment ..,left_mem_segment ..⟩
    nonadjacent_disjoint := by
      intro i j ne left right
      exact eq_empty_iff_forall_notMem.mpr fun z hz => by
        obtain ⟨hi,hj⟩ := hz
        rcases meet i j ne hi hj with e|e <;> rcases meet j i ne.symm hj hi with k|k
        · exact ne (P.vertex_inj (e.symm.trans k))
        · exact left (P.vertex_inj (e.symm.trans k))
        · exact right (P.vertex_inj (k.symm.trans e))
        · exact ne (add_right_cancel (P.vertex_inj (e.symm.trans k))) }
  have eq : J.carrier = A := car
  refine ⟨J,eq,compact_subset_convex_of_frontier J.isCompact_closedRegion cv ?_⟩
  rw [J.frontier_closedRegion,eq]
  exact sub

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
