-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FinitePL.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TriangleMoves
import Submission.Obl.Piccirillo__displacePolygonByTriangleMoves
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open LeanEval.KnotTheory Set
open Submission.Lib.KnotMotion Submission.Lib.PolygonalMoves

private theorem map_triangle_chain (f : R3 ≃ₜ R3) (hf : FinitePL f) {A B : Set R3}
    (h : Relation.EqvGen TriangleMove A B) :
    Relation.EqvGen TriangleMove (f '' A) (f '' B) := by
  induction h with
  | rel A B h => exact Piccirillo.mapTriangleMoveThroughFinitePL f hf A B h
  | refl A => exact .refl _
  | symm A B _ ih => exact .symm _ _ ih
  | trans A B C _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Displace the polygon outside the compact support. The two copies of its
triangle-move chain, before and after applying the homeomorphism, share that endpoint. -/
theorem vertexMoves_of_finitePL {P Q : PLKnot} (hP : P.IsSimple) (hQ : Q.IsSimple)
    (f : R3 ≃ₜ R3) (hf : FinitePL f) (himage : f '' P.image = Q.image) :
    Relation.EqvGen VertexStep P Q := by
  classical
  obtain ⟨T, hcells, hfix⟩ := hf
  let K := ⋃ c ∈ T, convexHull ℝ (range c)
  have hK : IsCompact K :=
    T.finite_toSet.isCompact_biUnion fun c _ => (finite_range c).isCompact_convexHull ℝ
  obtain ⟨v, hfar, hm⟩ := Piccirillo.displacePolygonByTriangleMoves P K hP hK
  let S := (fun x : R3 => x + v) '' P.image
  change Relation.EqvGen TriangleMove P.image S at hm
  have fixes : EqOn f id S := by
    intro x hx
    apply hfix x
    exact fun c hc hx' => disjoint_left.mp hfar hx (by
      change x ∈ ⋃ c ∈ T, convexHull ℝ (range c)
      exact mem_iUnion₂.mpr ⟨c,hc,hx'⟩)
  have him := map_triangle_chain f ⟨T,hcells,hfix⟩ hm
  rw [himage, fixes.image_eq, image_id] at him
  exact vertexMoves_of_triangleMoves hP hQ (.trans _ S _ hm (.symm _ _ him))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
