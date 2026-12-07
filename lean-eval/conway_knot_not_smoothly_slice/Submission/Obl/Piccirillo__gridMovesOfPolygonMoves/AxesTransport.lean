import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.AxesFolding
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.AxesSubdivision
import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.VertexTransport
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open Set LeanEval.KnotTheory
open Submission.Lib.RectangularDiagrams Submission.Lib.OrientedPolygonMoves Submission.Lib.OrientedBraidClosure
open Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__openBackwardGridRows (OrbitRep)
open Submission.Obl.Piccirillo__rectangularLinkOfGridReading (EdgeTransport edgeTransport_of_vertex_motion)
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (Vtx locations)
open scoped unitInterval

variable (G : Grid)

/-- Move the midpoints and the connectors by one ambient finite PL map. The
map preserves the oriented linear clock on every small edge of every component. -/
theorem stage_transport (s t : unitInterval) :
    ∃ f : R3 ≃ₜ R3, FinitePL f ∧ CarriesLink f (stage G s.val) (stage G t.val) := by
  classical
  let m (r : OrbitRep G) := (edges G r.val).length
  let P (u : unitInterval) (r : OrbitRep G) := poly G u.val r.val
  have lens (u : unitInterval) (r : OrbitRep G) : (P u r).vertices.length = m r := poly_length G _ _
  let (r : OrbitRep G) : NeZero (m r) := ⟨by have h := (P 0 r).three_le; rw [lens] at h; omega⟩
  have h := edgeTransport_of_vertex_motion P lens (fun u r => poly_simple G u.property r.val)
    (fun u _ _ h => poly_disjoint G u.property h)
    (fun k : Vtx m => continuous_poly G k.1.val k.2) s t
  obtain ⟨f,hf,he⟩ := EdgeTransport.loop (lens s) (lens t) h
  have orient (r : OrbitRep G) : Carries f (loop (P s r)) (loop (P t r)) :=
    ⟨OrderIso.refl _,fun _ => rfl,he r⟩
  refine ⟨f,hf,?_,?_⟩
  · rintro _ ⟨r,rfl⟩
    exact ⟨_,⟨r,rfl⟩,orient r⟩
  · rintro _ ⟨r,rfl⟩
    exact ⟨_,⟨r,rfl⟩,orient r⟩

/-- The actual frozen spatial grid and its two-line presentation differ by
oriented polygon moves. The latter is subdivided into thirds on each mark. -/
theorem steps_to_two_lines : Relation.EqvGen Step G.link (stage G 1) := by
  obtain ⟨f,hf,h⟩ := stage_transport G 0 1
  refine .trans _ (stage G 0) _ (.rel _ _ (initial_reparam G)) ?_
  exact Submission.Piccirillo.triangleMovesOfFinitePLLinkMap _ _ f
    (stage_link G (by simp)) (stage_link G (by simp)) hf h

/-- It suffices to compare grid rankings on these specific two-line end
presentations. Their unit samplings recover both of the input grids exactly. -/
theorem frozen_of_two_lines
    (read : ∀ A B : Grid, Relation.EqvGen Step (stage A 1) (stage B 1) →
      Relation.EqvGen Move ((ruler A).grid 1 1 true) ((ruler B).grid 1 1 true))
    (H : Grid) (chain : Relation.EqvGen Step G.link H.link) : Relation.EqvGen Move G H := by
  simpa only [unit_mesh_eq] using
    read G H (.trans _ _ _ (.symm _ _ (steps_to_two_lines G)) (.trans _ _ _ chain (steps_to_two_lines H)))

/-- The two endpoints may use independent odd mesh sizes, of any fineness. -/
theorem frozen_of_odd_samplings
    (read : ∀ A B : Grid, Relation.EqvGen Step (stage A 1) (stage B 1) →
      ∃ j k, Relation.EqvGen Move ((ruler A).grid (oddSize j) 1 true) ((ruler B).grid (oddSize k) 1 true))
    (H : Grid) (chain : Relation.EqvGen Step G.link H.link) : Relation.EqvGen Move G H := by
  obtain ⟨j,k,samples⟩ := read G H
    (.trans _ _ _ (.symm _ _ (steps_to_two_lines G)) (.trans _ _ _ chain (steps_to_two_lines H)))
  exact .trans _ _ _ (odd_mesh_moves G j 1) (.trans _ _ _ samples (.symm _ _ (odd_mesh_moves H k 1)))

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
