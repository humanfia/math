-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CornerRegions.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileBodies
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarGaps

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh vertex_of_face)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

abbrev Corner (K : Mesh) := Σ t : CoarseTriangle K, t.val

noncomputable def cornerTile (q : Corner K) : D.Tile := ⟨q.1,(D.unique_corner q.1 q.2).exists.choose⟩
noncomputable def cornerRegion (q : Corner K) : D.Region := D.region (D.cornerTile q)

theorem corner_count (fin : K.faces.Finite) : Nat.card (Corner K) = 3 * Nat.card (CoarseTriangle K) := by
  classical
  let := finite_coarse_triangles fin
  let := Fintype.ofFinite (CoarseTriangle K)
  change Nat.card (Σ t : CoarseTriangle K, t.val) = _
  rw [Nat.card_sigma]
  have one (t : CoarseTriangle K) : Nat.card t.val = 3 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using t.property.2
  simp_rw [one]
  simp [Nat.card_eq_fintype_card,Nat.mul_comm]

theorem vertex_region {v : D.Tile} {x : R3} (vert : x ∈ K.vertices) (hit : x ∈ D.tileBody v) :
    D.region v ∈ range D.cornerRegion := by
  obtain ⟨t,w⟩ := v
  have hull := D.body_in_triangle ⟨t,w⟩ hit
  let q : t.val := ⟨x,(K.vertex_mem_convexHull_iff vert t.property.1).mp hull⟩
  have same := (D.unique_corner t q).unique (D.unique_corner t q).exists.choose_spec hit
  exact ⟨⟨t,q⟩,congrArg (fun z => D.region ⟨t,z⟩) same⟩

theorem corner_free {r : D.Region} (free : r ∉ range D.cornerRegion) (v : D.Tile)
    (on : D.region v = r) : Disjoint (D.tileBody v) K.vertices :=
  Set.disjoint_left.mpr fun _ hit vert => free (on ▸ D.vertex_region vert hit)

noncomputable def good (fin : K.faces.Finite) : Finset D.Region := by
  let := finite_coarse_triangles fin
  let := finite_coarse_edges fin
  let := Fintype.ofFinite D.Region
  exact Finset.univ.filter (fun r : D.Region => r.toSimpleGraph.IsTree ∧ r ∉ range D.cornerRegion)

theorem mem_good (fin : K.faces.Finite) {r : D.Region} :
    r ∈ D.good fin ↔ r.toSimpleGraph.IsTree ∧ r ∉ range D.cornerRegion := by
  simp [good]

theorem good_count (fin : K.faces.Finite)
    (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 ↔ Nat.card (D.hitEdge h).Page = 2)
    (many : 2*(Nat.card (TwoPage K) + 3*Nat.card (CoarseTriangle K))+2 < n) :
    n+1 < 2*(D.good fin).card := by
  classical
  let := finite_coarse_triangles fin
  let := finite_coarse_edges fin
  let := Fintype.ofFinite D.Region
  let := Fintype.ofFinite (Corner K)
  let T := Finset.univ.filter (fun r : D.Region => r.toSimpleGraph.IsTree)
  let B := Finset.univ.image D.cornerRegion
  have all : T ⊆ D.good fin ∪ B := by
    intro r hr
    by_cases rb : r ∈ range D.cornerRegion
    · obtain ⟨q,rfl⟩ := rb
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
    · exact Finset.mem_union_left _ ((D.mem_good fin).mpr ⟨(Finset.mem_filter.mp hr).2,rb⟩)
  have tc : T.card = Nat.card {r : D.Region // r.toSimpleGraph.IsTree} := by
    simp [T,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have bc : B.card ≤ 3*Nat.card (CoarseTriangle K) := by
    calc B.card ≤ Finset.univ.card := Finset.card_image_le
         _ = Nat.card (Corner K) := by simp [Nat.card_eq_fintype_card]
         _ = _ := corner_count fin
  have upper := (Finset.card_le_card all).trans (Finset.card_union_le ..)
  have lower := D.many_tree_regions fin pages
  omega

/-- Every component avoiding the old corners has at least one cut along
its boundary, which can therefore be followed to either pole. -/
theorem good_touches {r : D.Region} (free : r ∉ range D.cornerRegion) :
    ∃ a : D.Arc, r ∈ D.arcRegions a := by
  obtain ⟨⟨t,v⟩,own⟩ := D.region_has_tile r
  have apart (P : Set _) (hP : P ∈ D.cutSet t) : ∀ Q ∈ D.cutSet t, Q ≠ P → Disjoint P Q := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hP
    exact D.all_apart t a
  rcases (D.disks t).equals_rim_or_cut (faceChart t).body_jordan.1 (D.all_proper t) apart v.property
    with full | ⟨P,mem,touch⟩
  · obtain ⟨x,hx⟩ := K.nonempty_of_mem_faces t.property.1
    have hull := subset_convexHull ℝ (t.val:Set R3) hx
    have inRim := (D.rim_iff ⟨t,v⟩ hull).mpr (full.symm ▸ vertex_on_face_rim t ⟨x,hx⟩)
    exact (free (own ▸ D.vertex_region (vertex_of_face t.property.1 hx) (D.rim_sub_body ⟨t,v⟩ inRim))).elim
  · obtain ⟨⟨a,eq⟩,_,rfl⟩ := Finset.mem_image.mp mem
    subst t
    exact ⟨a,v,touch,own⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
