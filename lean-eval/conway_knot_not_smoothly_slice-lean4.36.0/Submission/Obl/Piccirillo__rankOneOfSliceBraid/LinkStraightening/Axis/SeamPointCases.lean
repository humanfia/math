-- Adapted from this LOT tree, o154 at 9295c77, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SeamPointCases.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RegionIncidence

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

/-- Two different triangle pages can meet only on the one-skeleton. -/
theorem same_triangle_away_from_edges (t u : CoarseTriangle K) {x : R3}
    (ht : x ∈ convexHull ℝ (t.val:Set R3)) (hu : x ∈ convexHull ℝ (u.val:Set R3))
    (off : x ∉ edgeSkeleton K) : t = u := by
  have meet := K.inter_subset_convexHull t.property.1 u.property.1 ⟨ht,hu⟩
  rw [← Finset.coe_inter] at meet
  have nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,meet⟩)
  have face := K.down_closed t.property.1 (Finset.inter_subset_left (s₂ := u.val)) nonempty
  have size : 3 ≤ (t.val ∩ u.val).card := by
    by_contra! small
    exact off (small_face_in_skeleton face (by omega) meet)
  exact Subtype.ext ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (t.property.2.le.trans size)).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (u.property.2.le.trans size)))

/-- Distinct selected pages owning the same seam determine its two sides
as an unordered pair of actual tiles. -/
theorem glued_seam_of_owners (e : CoarseEdge K)
    (count : Nat.card e.Page = 2 ∨ Subsingleton e.Page) (j : D.EdgeGap e) (p q : e.Page)
    (v w : D.Tile) (ne : v ≠ w) (ev : v = D.seamTile e j p) (ew : w = D.seamTile e j q) :
    ∃ g : D.GluedSeam, s(D.side g false,D.side g true) = s(v,w) ∧
      D.closedSeam g.1.val g.2 = D.closedSeam e j := by
  have diff : p ≠ q := fun eq => ne (ev.trans ((congrArg (D.seamTile e j) eq).trans ew.symm))
  have two := count.resolve_right (fun one => diff (one.elim p q))
  let E : TwoPage K := ⟨e,two⟩
  let g : D.GluedSeam := ⟨E,j⟩
  obtain ⟨a,ha⟩ := (bothPages E).surjective p
  obtain ⟨b,hb⟩ := (bothPages E).surjective q
  refine ⟨g,?_,rfl⟩
  have va : D.side g a = v := (congrArg (D.seamTile e j) ha).trans ev.symm
  have vb : D.side g b = w := (congrArg (D.seamTile e j) hb).trans ew.symm
  cases a <;> cases b
  · exact (ne (va.symm.trans vb)).elim
  · exact Sym2.eq_iff.mpr (Or.inl ⟨va,vb⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨vb,va⟩)
  · exact (ne (va.symm.trans vb)).elim

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
