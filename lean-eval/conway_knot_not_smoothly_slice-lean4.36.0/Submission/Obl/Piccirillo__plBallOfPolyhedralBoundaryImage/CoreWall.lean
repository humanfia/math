-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CoreWall.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CriticalCell

/-! The complete original surface in a convex neighborhood of the critical vertex
is either retained or discarded when that neighborhood misses the horizontal disks. -/

open Set Filter Metric Geometry LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- In a sufficiently small convex set containing v every point of the mesh
can be joined to v by the straight segment in a single original simplex. -/
theorem mesh_local_star (B : Mesh) (hb : B.faces.Finite) (v : R3) :
    ∃ r > 0, ∀ K : Set R3, K ⊆ ball v r → Convex ℝ K → v ∈ K → StarConvex ℝ v (B.space ∩ K) := by
  let bad := {s ∈ B.faces | v ∉ convexHull ℝ (s : Set R3)}
  let U := ⋃ s ∈ bad, convexHull ℝ (s : Set R3)
  have hc : IsClosed U :=
    (hb.subset (fun s (hs : s ∈ bad) => hs.1)).isClosed_biUnion
      (fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed)
  have hv : v ∉ U := fun hh => by
    obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp hh
    exact hs.2 hm
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hv)
  refine ⟨r,hr,fun K hK hconv hvK => starConvex_iff_segment_subset.mpr (fun x hx => ?_)⟩
  obtain ⟨s,hs,hx'⟩ := SimplicialComplex.mem_space_iff.mp hx.1
  have hvs : v ∈ convexHull ℝ (s : Set R3) := by
    by_contra hn
    exact hB (hK hx.2) (mem_iUnion₂.mpr ⟨s,⟨hs,hn⟩,hx'⟩)
  exact subset_inter (((convex_convexHull ℝ _).segment_subset hvs hx').trans
    (SimplicialComplex.convexHull_subset_space hs)) (hconv.segment_subset hvK hx.2)

/-- On any cap-free convex core about the critical vertex in its original star,
the entire trace is the original one if v survives, and the core is empty otherwise. -/
theorem CutHistory.core_trace {q : Frame} {S : Set R3} {B : Mesh} (hb : B.faces.Finite)
    (h : CutHistory q B.space S) {v : R3} (hv : v ∈ B.space) :
    ∃ r > 0, ∀ K : Set R3, K ⊆ ball v r → Convex ℝ K → v ∈ K →
      (∀ a ∈ h.caps, Disjoint K (a.face q)) →
      (v ∈ S ∧ S ∩ K = B.space ∩ K) ∨ (v ∉ S ∧ Disjoint K S) := by
  obtain ⟨r,hr,star⟩ := mesh_local_star B hb v
  refine ⟨r,hr,fun K hK hc hvK hcaps => ?_⟩
  have hlow : S ∩ K ⊆ B.space ∩ K := by
    rintro x ⟨hx,hxK⟩
    have hS := h.cover ▸ hx
    refine ⟨h.wall_subset (hS.resolve_right fun ht => ?_),hxK⟩
    obtain ⟨a,ha,hh⟩ := mem_iUnion₂.mp ht
    exact disjoint_left.mp (hcaps a ha) hxK hh
  have hv' : v ∈ B.space ∩ K := ⟨hv,hvK⟩
  have hconn := ((star K hK hc hvK).isPathConnected hv').isConnected
  rcases h.on_connected hconn.isPreconnected inter_subset_left
      (fun a ha => (hcaps a ha).mono_left inter_subset_right) with hh|hh
  · exact Or.inl ⟨hh hv',hlow.antisymm (fun _ hx => ⟨hh hx,hx.2⟩)⟩
  · exact Or.inr ⟨fun hs => disjoint_left.mp hh hv' hs,disjoint_left.mpr
      (fun x hx hs => disjoint_left.mp hh (hlow ⟨hs,hx⟩) hs)⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
