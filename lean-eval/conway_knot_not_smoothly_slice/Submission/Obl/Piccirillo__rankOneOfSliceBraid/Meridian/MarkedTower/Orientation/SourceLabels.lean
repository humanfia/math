-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/SourceLabels.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/SourceLabels.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/SourceLabels.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.MeshChords
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PlanarSource

/-! Transport physical coordinates and general position from the original
simplicial complex to its canonically oriented planar mesh. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory
open PlanarCoordinates

noncomputable section
variable {K : SimplicialComplex ℝ R3}

def labels (K : SimplicialComplex ℝ R3) (s : Finset R3) : Finset K.vertices := by
  classical exact Finset.subtype (· ∈ K.vertices) s

theorem mem_labels {s : Finset R3} {v : K.vertices} : v ∈ labels K s ↔ v.val ∈ s := by
  classical simp [labels]

theorem labels_mono {s t : Finset R3} (sub : s ⊆ t) : labels K s ⊆ labels K t :=
  fun _ hi => mem_labels.mpr (sub (mem_labels.mp hi))

theorem face_vertices {s : Finset R3} (hs : s ∈ K.faces) : (s : Set R3) ⊆ K.vertices :=
  fun _ hi => K.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨s,hs,hi⟩

theorem labels_vertices {s : Finset R3} (sub : (s : Set R3) ⊆ K.vertices) :
    sourceVertices (labels K s) = s := by
  classical exact Finset.subtype_map_of_mem (p := (· ∈ K.vertices)) sub

theorem labels_card {s : Finset R3} (sub : (s : Set R3) ⊆ K.vertices) : (labels K s).card = s.card := by
  calc
    _ = (sourceVertices (labels K s)).card := (Finset.card_map ..).symm
    _ = _ := congrArg Finset.card (labels_vertices sub)

def planarFace (c : PlanarCoordinates K) [Fintype K.vertices] (s : Finset R3) (hs : s ∈ K.faces)
    (sc : s.card = 3) : c.planeMesh.triangles :=
  ⟨labels K s,c.mem_planeMesh.mpr ⟨by rw [labels_vertices (face_vertices hs)]; exact hs,(labels_card (face_vertices hs)).trans sc⟩⟩

theorem planar_hull (c : PlanarCoordinates K) [Fintype K.vertices] (F : R3 → R3) {s : Finset R3}
    (sub : (s : Set R3) ⊆ K.vertices) :
    faceHull c.planeMesh (fun v : K.vertices => F v) (labels K s) = convexHull ℝ (F '' (s : Set R3)) := by
  have eq (u : Finset K.vertices) : (fun i : K.vertices => F i) '' (u : Set K.vertices) =
      F '' (sourceVertices u : Set R3) := by
    simp only [sourceVertices,Finset.coe_map,image_image]
    rfl
  apply congrArg (convexHull ℝ)
  exact (eq (labels K s)).trans (congrArg (fun u : Finset R3 => F '' (u : Set R3)) (labels_vertices sub))

theorem planar_transverse (c : PlanarCoordinates K) [Fintype K.vertices] (F : R3 → R3)
    {s t : Finset R3} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (sc : s.card = 3) (tc : t.card = 3)
    (dis : Disjoint s t) (gen : ∀ u : Finset R3, u ⊆ s ∪ t → u.card ≤ 4 → AffineIndependent ℝ (fun v : u => F v)) :
    TransversePair c.planeMesh (fun i : K.vertices => F i) (planarFace c s hs sc) (planarFace c t ht tc) := by
  constructor
  · exact Finset.disjoint_left.mpr (fun _ hv hw => Finset.disjoint_left.mp dis (mem_labels.mp hv) (mem_labels.mp hw))
  · intro u sub small
    let a : u ↪ sourceVertices u := ⟨fun i => ⟨i.val.val,Finset.mem_map_of_mem _ i.2⟩,
      fun i j eq => Subtype.ext (Subtype.ext (congrArg (fun v : sourceVertices u => v.val) eq))⟩
    have contained : sourceVertices u ⊆ s ∪ t := by
      intro v hv
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hv
      rcases Finset.mem_union.mp (sub hk) with hs'|ht'
      · exact Finset.mem_union_left _ (mem_labels.mp hs')
      · exact Finset.mem_union_right _ (mem_labels.mp ht')
    exact (gen (sourceVertices u) contained ((Finset.card_map ..).le.trans small)).comp_embedding a

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
