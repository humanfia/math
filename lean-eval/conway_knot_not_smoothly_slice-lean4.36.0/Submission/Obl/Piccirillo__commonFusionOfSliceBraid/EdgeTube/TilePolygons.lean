-- Adapted from this LOT tree, o154/x0408 at 61b884a, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TilePolygons.lean.
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.FaceTiling

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open _root_.Schoenflies (IsPolygonal isPolygonal_segment)

/-- A physical coarse triangle has a polygonal boundary in its own
planar coordinates. -/
theorem TriangleSheet.polygonal_frontier {s : Finset R3} (T : TriangleSheet s) :
    IsPolygonal (frontier T.body) := by
  let p := T.project ∘ T.vertices
  let E (i j : Fin 3) := segment ℝ (p i) (p j)
  have equal : frontier T.body = (E 0 1 ∪ E 1 2) ∪ E 2 0 := by
    ext x
    rw [TriangleSheet.body,planar_triangle_frontier _ T.independent_flat]
    change (∃ i j, i ≠ j ∧ x ∈ E i j) ↔ _
    constructor
    · rintro ⟨i,j,ne,h⟩
      have flip : x ∈ E j i := (show E i j = E j i from segment_symm ℝ (p i) (p j)).subset h
      fin_cases i <;> fin_cases j <;> first
        | exact (ne rfl).elim
        | exact Or.inl (Or.inl h)
        | exact Or.inl (Or.inl flip)
        | exact Or.inl (Or.inr h)
        | exact Or.inl (Or.inr flip)
        | exact Or.inr h
        | exact Or.inr flip
    · rintro ((h | h) | h)
      · exact ⟨0,1,by decide,h⟩
      · exact ⟨1,2,by decide,h⟩
      · exact ⟨2,0,by decide,h⟩
  rw [equal]
  have poly (i j : Fin 3) : IsPolygonal (E i j) := isPolygonal_segment _ _
  exact ((poly 0 1).union (poly 1 2) ⟨p 1,right_mem_segment ..,left_mem_segment ..⟩).union
    (poly 2 0) ⟨p 2,Or.inr (right_mem_segment ..),left_mem_segment ..⟩

/-- Every disk obtained by cutting a coarse physical face has a polygonal
Jordan rim. -/
theorem SurfaceCuts.tile_polygonal {K : Mesh} {n : ℕ} (D : SurfaceCuts K n) (v : D.Tile) :
    IsPolygonal v.2.val :=
  (D.disks v.1).polygonal (SurfaceCuts.faceChart v.1).polygonal_frontier _ v.2.property

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube
