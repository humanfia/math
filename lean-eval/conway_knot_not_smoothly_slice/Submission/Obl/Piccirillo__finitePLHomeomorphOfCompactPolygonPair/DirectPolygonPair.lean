import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedCoreGerms
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RelativeGraph
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AmbientSweep
import Submission.Obl.Piccirillo__displacePolygonByTriangleMoves

open Set Function Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves Submission.Lib.RelativeDiskApproximation
open Submission.Lib.PolygonMotion (vertex)
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph

open DiskSweep

private theorem polygon_edges (P : PLKnot) : ∃ E, edgeSet E = P.image := by
  classical
  let edge (i : Fin P.vertices.length) := (vertex P i.val,vertex P (i.val+1))
  refine ⟨Finset.univ.image edge,?_⟩
  rw [image_eq_union_segments]
  ext x
  simp [edgeSet,edge,side]

private theorem affine_image_edges (a : R3 →ᵃ[ℝ] R3) (E : Finset (R3 × R3)) :
    ∃ F, edgeSet F = a '' edgeSet E := by
  classical
  let map (p : R3 × R3) := (a p.1,a p.2)
  refine ⟨E.image map,?_⟩
  ext x
  simp only [edgeSet,image_iUnion,mem_iUnion,Finset.mem_image,exists_prop]
  constructor
  · rintro ⟨p,⟨q,hq,rfl⟩,hx⟩
    refine ⟨q,hq,?_⟩
    rwa [side,image_segment]
  · rintro ⟨q,hq,hx⟩
    refine ⟨map q,⟨q,hq,rfl⟩,?_⟩
    simpa only [side,image_segment] using hx

/-- Regularize the finite graph of a displacement movie while fixing its
initial polygon and its final translate. A meridian disk transports each
move of that same movie through the regularized ambient map. -/
theorem finitePL_of_edges_and_meridians (core : MarkedCore)
    (edge : SegmentStraightening) (fill : MeridianFilling)
    (P Q : PLKnot) (h : R3 ≃ₜ R3) (K : Set R3) (hp : P.IsSimple) (hq : Q.IsSimple)
    (compact : IsCompact K) (fix : EqOn h id Kᶜ) (map : h '' P.image = Q.image) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ g '' P.image = Q.image := by
  classical
  obtain ⟨j,D,hd,off,pl,jmap⟩ := marked_ambient core P Q h K hp hq compact fix map
  obtain ⟨v,disj,steps⟩ := Submission.Piccirillo.displacePolygonByTriangleMoves P D hp hd
  let W := (fun x : R3 => x+v) '' P.image
  have far : W ⊆ Dᶜ := fun x hx hy => disjoint_left.mp disj hx hy
  have jW : EqOn j id W := off.mono far
  have germs (x : R3) (hx : x ∈ W) : Germ j x := by
    let L := AffineMap.id ℝ R3
    refine ⟨{L},?_⟩
    filter_upwards [hd.isClosed.isOpen_compl.mem_nhds (far hx)] with y hy
    exact ⟨L,Finset.mem_singleton_self _,off hy⟩
  obtain ⟨A,ha⟩ := polygon_edges P
  let tr := (AffineEquiv.constVAdd ℝ R3 v).toAffineMap
  obtain ⟨B,hB⟩ := affine_image_edges tr A
  have hb : edgeSet B = W := by
    rw [hB,ha]
    congr 1
    funext x
    exact add_comm _ _
  obtain ⟨E,transport⟩ := chain_edges steps
  have marked (x) (hx : x ∈ edgeSet (A ∪ B)) : Germ j x := by
    rw [edgeSet_union,ha,hb] at hx
    exact hx.elim (pl x) (germs x)
  obtain ⟨g,agree,good⟩ := regularize_graph edge j hd off (A ∪ B) E marked
  rw [edgeSet_union,ha,hb] at agree
  have gP : g '' P.image = Q.image := (agree.mono subset_union_left).image_eq.trans jmap
  have gW : g '' W = W := by
    rw [((agree.mono subset_union_right).trans jW).image_eq, image_id]
  have mapped : Relation.EqvGen TriangleMove Q.image W := by
    have chain : Relation.EqvGen TriangleMove (g '' P.image) (g '' W) := transport g fill good
    rwa [gP,gW] at chain
  exact ambient_of_sweep (.trans _ _ _ steps (.symm _ _ mapped))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph
