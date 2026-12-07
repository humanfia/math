-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/MarkedCells.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/MarkedCells.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/MarkedCells.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.CoreArcs
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.FramedTraversal
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.SheetPlanes

/-! Prisms marked by the actual adjacent faces and creases of the disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

open OrientedSheets
open Set Function Geometry Matrix LeanEval.KnotTheory
open scoped Matrix
open LeanEval.Topology.ClassificationOfSurfaces.Moise (TriangleMesh)
open PolygonClocks.Meridian (SheetDirections MarkedEdgeCell consecutive_sheet_cells)

noncomputable section

theorem OrientedSheets.MeshDiagram.AlongEdge.symm {N : TriangleMesh} {p : N.Vertex → R3} {s t : N.triangles} {a : Vec}
    (h : MeshDiagram.AlongEdge N p s t a) : MeshDiagram.AlongEdge N p t s a := by
  simpa only [Finset.inter_comm t.val s.val,MeshDiagram.AlongEdge] using h

namespace DoublePoints.CrossingDiagram.SignedTraversal
open PlanarCoordinates

variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}
    {M : CrossingDiagram K f} {c : PlanarCoordinates K} [Fintype K.vertices] {q : Y → R3}

abbrev point (v : M.nodes) := physicalCoordinates (q (f v.val.1))

variable (S : M.SignedTraversal c q)

abbrev faces (v : M.nodes) := facePair c (S.edgeAt v)
abbrev firstNormal (v : M.nodes) := faceNormal c.planeMesh (fun u : K.vertices => q (f u)) (S.faces v).1
abbrev secondNormal (v : M.nodes) := faceNormal c.planeMesh (fun u : K.vertices => q (f u)) (S.faces v).2

def Fold (i j : M.nodes) (a b : Vec) : Prop :=
  ((S.faces i).2 = (S.faces j).2 ∧
    MeshDiagram.AlongEdge c.planeMesh (fun u : K.vertices => q (f u)) (S.faces i).1 (S.faces j).1 a) ∨
  ((S.faces i).1 = (S.faces j).1 ∧
    MeshDiagram.AlongEdge c.planeMesh (fun u : K.vertices => q (f u)) (S.faces i).2 (S.faces j).2 b)

theorem Fold.symm {i j : M.nodes} {a b : Vec} (h : S.Fold i j a b) : S.Fold j i a b :=
  h.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.1.symm,h.2.symm⟩)

structure Cells where
  a : M.nodes → Vec
  b : M.nodes → Vec
  start : ∀ v, SheetDirections (S.firstNormal v) (S.secondNormal v) (a v) (b v)
  finish : ∀ v, SheetDirections (S.firstNormal v) (S.secondNormal v) (a (S.next v)) (b (S.next v))
  oriented : ∀ v, ∃ r : ℝ, 0 < r ∧ point (q := q) (S.next v) - point (q := q) v =
    r • (S.firstNormal v ⨯₃ S.secondNormal v)
  crease : ∀ v, S.Fold v (S.next.symm v) (a v) (b v)
  mark : ∀ v, MarkedEdgeCell (point (q := q) v) (point (q := q) (S.next v))
    (a v) (b v) (a (S.next v)) (b (S.next v))
  joins : ∀ v, (mark v).cell.Follows (mark (S.next v)).cell

/-- Complete marked physical cells at both ends of every edge of a double
curve, with the fold crease recorded in the original source vertices. -/
theorem cells (H : ImmersedFaces K (q ∘ f)) (gen : RegularCrossings K f (q ∘ f))
    (fin : K.faces.Finite) (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (c.project '' K.space)) :
    Nonempty S.Cells := by
  let D := M.placed c q H gen
  obtain ⟨A⟩ := D.frames_at_nodes (faithful_on_mesh c H) (M.two_at_node c q H gen fin reg clean)
  have start (v : M.nodes) := A.directions v (S.edgeAt v)
    ((S.edge_traverses v).elim (fun h => Or.inl (Subtype.ext h.1)) (fun h => Or.inr (Subtype.ext h.1)))
  have finish (v : M.nodes) := A.directions (S.next v) (S.edgeAt v)
    ((S.edge_traverses v).elim (fun h => Or.inr (Subtype.ext h.2)) (fun h => Or.inl (Subtype.ext h.2)))
  have oriented (v : M.nodes) : ∃ r : ℝ, 0 < r ∧ point (q := q) (S.next v) - point (q := q) v =
      r • (S.firstNormal v ⨯₃ S.secondNormal v) := by
    obtain ⟨e,walk,dir⟩ := S.displacement v
    rw [← S.edge_unique walk] at dir
    exact dir
  obtain ⟨mark,joins⟩ := consecutive_sheet_cells S.next (point (q := q)) A.a A.b _ _ start finish oriented
  refine ⟨⟨A.a,A.b,start,finish,oriented,?_,mark,joins⟩⟩
  intro v
  obtain ⟨e,k,ne,ej,kj,ids⟩ := A.crease v
  have ends {l : CrossingPair K f} (a : D.AtEnd l v) : l = S.edgeAt v ∨ l = S.edgeAt (S.next.symm v) :=
    S.incident_labels v (a.imp (congrArg Subtype.val) (congrArg Subtype.val))
  rcases ends ej with he|he <;> rcases ends kj with hk|hk
  · exact (ne (he.trans hk.symm)).elim
  · rw [he,hk] at ids
    exact ids
  · rw [he,hk] at ids
    exact Fold.symm S ids
  · exact (ne (he.trans hk.symm)).elim

end DoublePoints.CrossingDiagram.SignedTraversal
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
