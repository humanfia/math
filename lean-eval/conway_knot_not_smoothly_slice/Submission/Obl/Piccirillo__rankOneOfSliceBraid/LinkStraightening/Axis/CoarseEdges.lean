-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CoarseEdges.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.FaceTiling
import Submission.Lib.EdgeCirclePolygon.EdgeArcs

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh vertex_of_face)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

abbrev CoarseEdge (K : Mesh) := {s : Finset R3 // s ∈ K.faces ∧ s.card = 2}

theorem finite_coarse_edges {K : Mesh} (fin : K.faces.Finite) : Finite (CoarseEdge K) :=
  (show {s ∈ K.faces | s.card = 2}.Finite from fin.subset fun _ hs => hs.1).to_subtype

namespace CoarseEdge

variable {K : Mesh} (e : CoarseEdge K)

noncomputable def first : R3 := (Finset.card_eq_two.mp e.property.2).choose
noncomputable def last : R3 := (Finset.card_eq_two.mp e.property.2).choose_spec.choose

theorem ends : e.first ≠ e.last ∧ e.val = {e.first,e.last} :=
  (Finset.card_eq_two.mp e.property.2).choose_spec.choose_spec

noncomputable def line : ℝ →ᵃ[ℝ] R3 := AffineMap.lineMap e.first e.last
noncomputable def coord : R3 →ᵃ[ℝ] ℝ :=
  (Submission.Lib.EdgeCirclePolygon.exists_segment_coordinate e.ends.1).choose

theorem coord_line (t : ℝ) : e.coord (e.line t) = t := by
  have h := (Submission.Lib.EdgeCirclePolygon.exists_segment_coordinate e.ends.1).choose_spec
  simp only [line,coord,AffineMap.apply_lineMap,h.1,h.2,AffineMap.lineMap_apply_ring]
  ring

theorem line_injective : Function.Injective e.line :=
  Function.LeftInverse.injective e.coord_line

def hull := convexHull ℝ (e.val : Set R3)

theorem hull_eq : e.hull = e.line '' Icc 0 1 := by
  simp only [hull,e.ends.2,Finset.coe_insert,Finset.coe_singleton,convexHull_pair,
    segment_eq_image_lineMap,line]

theorem hull_skeleton : e.hull ⊆ edgeSkeleton K := by
  intro x hx
  refine ⟨e.first,e.last,e.ends.2 ▸ e.property.1,?_⟩
  simpa only [hull,e.ends.2,Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using hx

theorem line_coord {x : R3} (hx : x ∈ e.hull) : e.line (e.coord x) = x := by
  obtain ⟨t,_,rfl⟩ := e.hull_eq ▸ hx
  rw [e.coord_line]

theorem coord_interior {x : R3} (inEdge : x ∈ e.hull) (off : x ∉ K.vertices) :
    e.coord x ∈ Ioo 0 1 := by
  obtain ⟨t,ht,rfl⟩ := e.hull_eq ▸ inEdge
  rw [e.coord_line]
  have a : e.first ∈ K.vertices := vertex_of_face e.property.1 (e.ends.2 ▸ by simp)
  have b : e.last ∈ K.vertices := vertex_of_face e.property.1 (e.ends.2 ▸ by simp)
  have nz : t ≠ 0 := fun eq => off (by simpa only [eq,line,AffineMap.lineMap_apply_zero] using a)
  have no : t ≠ 1 := fun eq => off (by simpa only [eq,line,AffineMap.lineMap_apply_one] using b)
  exact ⟨lt_of_le_of_ne ht.1 nz.symm,lt_of_le_of_ne ht.2 no⟩

/-- At a nonvertex point the entire edge is a face of every incident
simplex, even for a mesh with higher-dimensional simplices. -/
theorem subset_of_incident {x : R3} (off : x ∉ K.vertices) (hit : x ∈ e.hull)
    {s : Finset R3} (hs : s ∈ K.faces) (both : x ∈ convexHull ℝ (s:Set R3)) : e.val ⊆ s := by
  classical
  have m := K.inter_subset_convexHull e.property.1 hs ⟨hit,both⟩
  rw [← Finset.coe_inter] at m
  have big : 2 ≤ (e.val ∩ s).card := by
    by_contra! h
    rw [convexHull_eq_self.mpr (Finset.card_le_one_iff_subsingleton.mp (by omega)).convex] at m
    exact off (vertex_of_face hs (Finset.mem_inter.mp m).2)
  exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (e.property.2.le.trans big))

theorem unique {x : R3} (off : x ∉ K.vertices) (hit : x ∈ e.hull) {w : CoarseEdge K}
    (other : x ∈ w.hull) : e = w := by
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le (e.subset_of_incident off hit w.property.1 other)
    ((w.property.2.trans e.property.2.symm).le)

abbrev Page := {t : CoarseTriangle K // e.val ⊆ t.val}

end CoarseEdge

theorem edge_at_skeleton {K : Mesh} {x : R3} (hit : x ∈ edgeSkeleton K) (off : x ∉ K.vertices) :
    ∃ e : CoarseEdge K, x ∈ e.hull := by
  classical
  obtain ⟨u,v,face,pt⟩ := hit
  have ne : u ≠ v := by
    rintro rfl
    have eq : x = u := by simpa only [segment_same,mem_singleton_iff] using pt
    exact off (eq ▸ vertex_of_face face (by simp))
  exact ⟨⟨{u,v},face,Finset.card_pair ne⟩,by
    simpa only [CoarseEdge.hull,Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using pt⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
