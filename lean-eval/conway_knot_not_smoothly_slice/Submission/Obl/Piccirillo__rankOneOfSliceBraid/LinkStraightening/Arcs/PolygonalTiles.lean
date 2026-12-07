import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Arcs.LineCover
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.FaceTiling
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TriangleTile

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.ArcDissection

open Set Function Geometry LeanEval.KnotTheory Axis
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (AffineCharts Formulas)

theorem partition_rim_subset {C : Set Plane} {cuts : Finset (Set Plane)} (d : JordanPieces.Partition C cuts)
    {J : Set Plane} (rim : J ∈ d.rims) : J ⊆ C ∪ ⋃ P ∈ cuts, P := by
  classical
  intro x hx
  by_cases onC : x ∈ C
  · exact Or.inl onC
  right
  by_contra outside
  have none : cuts.filter (x ∈ ·) = ∅ := Finset.filter_eq_empty_iff.mpr
    (fun P hp hit => outside (mem_iUnion₂.mpr ⟨P,hp,hit⟩))
  have yes : 0 < (d.rims.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨J,Finset.mem_filter.mpr ⟨rim,hx⟩⟩
  have impossible := d.boundary x
  simp only [JordanPieces.multiplicity,none,Finset.card_empty,onC,ite_false,mul_zero,add_zero] at impossible
  omega

theorem partition_rim_polygonal {C : Set Plane} {cuts : Finset (Set Plane)} (d : JordanPieces.Partition C cuts)
    (boundary : HasLineCover C) (paths : ∀ P ∈ cuts, _root_.Schoenflies.IsPolygonal P)
    {J : Set Plane} (member : J ∈ d.rims) : _root_.Schoenflies.IsPolygonal J :=
  polygonal_of_jordan_line_cover (d.jordan J member) ((boundary.union
    (HasLineCover.biUnion cuts id (fun P hp => polygonal_line_cover (paths P hp)))).mono (partition_rim_subset d member))

theorem triangle_rim_line_cover {s : Finset R3} (T : TriangleSheet s) : HasLineCover (frontier T.body) := by
  let p := T.project ∘ T.vertices
  let B (i : Fin 3 × Fin 3) := segment ℝ (p i.1) (p i.2)
  apply (HasLineCover.biUnion Finset.univ B (fun i _ => segment_line_cover _ _)).mono
  intro z hz
  obtain ⟨i,j,_,hit⟩ := (planar_triangle_frontier p T.independent_flat z).mp hz
  exact mem_iUnion₂.mpr ⟨(i,j),Finset.mem_univ _,hit⟩

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

/-- Every physical disk in the surface dissection has a polygonal Jordan
boundary in its original affine triangle coordinates. -/
theorem actual_tile_polygonal (t : D.Tile) : _root_.Schoenflies.IsPolygonal t.2.val := by
  apply partition_rim_polygonal (D.disks t.1) (triangle_rim_line_cover _) _ t.2.property
  intro P hp
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨p,q,hp⟩ := D.proper t.1 a
  exact hp.polygonal

noncomputable def spatialTile (t : D.Tile) : Axis.TileExchange.Tile :=
  (SurfaceCuts.faceChart t.1).jordanTile t.2.val ((D.disks t.1).jordan _ t.2.property)

theorem spatialTile_charts (t : D.Tile) : AffineCharts (spatialTile D t).chart :=
  ⟨Formulas.affine (SurfaceCuts.faceChart t.1).frame.toAffineMap,
    Formulas.affine (SurfaceCuts.faceChart t.1).frame.symm.toAffineMap⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.ArcDissection
