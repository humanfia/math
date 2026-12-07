-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/FramedTraversal.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/FramedTraversal.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/FramedTraversal.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.FoldFrames
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.SourceCycles

/-! Frames on every directed edge of the actual double curves of an immersed disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry Matrix LeanEval.KnotTheory
open scoped Matrix
open PlanarCoordinates
open PolygonClocks.Meridian (SheetDirections)

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}

theorem faithful_on_mesh (c : PlanarCoordinates K) [Fintype K.vertices] {F : R3 → R3}
    (H : ImmersedFaces K F) : FaithfulEdges c.planeMesh (fun i : K.vertices => F i) := by
  intro s t edge
  obtain ⟨u,mu⟩ := edge
  have mem := Finset.mem_inter.mp mu
  have in_space (v : Finset K.vertices) (hu : u ∈ v) : u.val ∈ sourceHull (sourceVertices v) :=
    subset_convexHull ℝ _ (Finset.mem_map_of_mem _ hu)
  have meet := H.intersection (c.mem_planeMesh.mp s.2).1 (c.mem_planeMesh.mp t.2).1
    ⟨u.val,in_space s.val mem.1,in_space t.val mem.2⟩
  have images (v : Finset K.vertices) : faceHull c.planeMesh (fun i : K.vertices => F i) v =
      vertexHull F (sourceVertices v) := by
    apply congrArg (convexHull ℝ)
    simp only [sourceVertices,Finset.coe_map,image_image]
    rfl
  have inter : sourceVertices ((s.val : Finset K.vertices) ∩ t.val) = sourceVertices s.val ∩ sourceVertices t.val :=
    Finset.map_inter _ _
  exact (congrArg₂ (· ∩ ·) (images s.val) (images t.val)).trans
    (meet.trans ((congrArg (vertexHull F) inter).symm.trans (images _).symm))

namespace CrossingDiagram
variable (M : CrossingDiagram K f) (c : PlanarCoordinates K) [Fintype K.vertices] (q : Y → R3)

/-- The normals of the outgoing face pair are compatible with the axes at both
ends of its actual chord. These are the data required to transport a prism
frame along any one component. -/
theorem framed_traversal (H : ImmersedFaces K (q ∘ f)) (gen : RegularCrossings K f (q ∘ f))
    (fin : K.faces.Finite) (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (c.project '' K.space)) :
    ∃ (S : M.SignedTraversal c q) (a b : M.nodes → Vec) (cell : M.nodes → CrossingPair K f),
      ∀ v, M.Traverses (cell v) v.val (S.next v).val ∧
        let normal := faceNormal c.planeMesh (fun i : K.vertices => q (f i))
        let F := facePair c (cell v)
        SheetDirections (normal F.1) (normal F.2) (a v) (b v) ∧
        SheetDirections (normal F.1) (normal F.2) (a (S.next v)) (b (S.next v)) ∧
        ∃ r : ℝ, 0 < r ∧ physicalCoordinates (q (f (S.next v).val.1)) - physicalCoordinates (q (f v.val.1)) =
          r • (normal F.1 ⨯₃ normal F.2) := by
  obtain ⟨S⟩ := M.signed_traversal c q H gen fin reg clean
  let D := M.placed c q H gen
  obtain ⟨axes⟩ := D.frames_at_nodes (faithful_on_mesh c H) (M.two_at_node c q H gen fin reg clean)
  choose cell tr sz using S.displacement
  refine ⟨S,axes.a,axes.b,cell,fun v => ⟨tr v,?_,?_,sz v⟩⟩
  · apply axes.directions v (cell v)
    exact (tr v).elim (fun h => Or.inl (Subtype.ext h.1)) (fun h => Or.inr (Subtype.ext h.1))
  · apply axes.directions (S.next v) (cell v)
    exact (tr v).elim (fun h => Or.inr (Subtype.ext h.2)) (fun h => Or.inl (Subtype.ext h.2))

end CrossingDiagram
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
