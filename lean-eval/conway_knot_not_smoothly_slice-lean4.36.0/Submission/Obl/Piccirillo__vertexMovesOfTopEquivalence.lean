import Mathlib
import ChallengeDeps
import Submission.Lib.KnotMotion
import Submission.Lib.PolygonalMoves
import Submission.Obl.Piccirillo__vertexMovesOfTopEquivalence.TriangleMoves
import Submission.Obl.Piccirillo__localizeTopAmbientEndpoint
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
import Submission.Obl.Piccirillo__displacePolygonByTriangleMoves
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

open LeanEval.KnotTheory Set
open Submission.Lib.KnotMotion Submission.Lib.PolygonalMoves
open scoped Topology

namespace Submission.Obl.Piccirillo__vertexMovesOfTopEquivalence

/-- Including the endpoint of the last edge gives a compact set containing the image. -/
private theorem compact_containing_polygon (P : PLKnot) :
    ∃ K : Set R3, IsCompact K ∧ P.image ⊆ K := by
  have hc : Continuous (plCurve P.vertices) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    obtain ⟨i, hi⟩ := Lib.PolygonMotion.exists_corner s
    have h : Continuous (Lib.PolygonMotion.corner P i) := by
      unfold Lib.PolygonMotion.corner
      fun_prop
    apply h.continuousAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with u hu
    exact Lib.PolygonMotion.pl_corner P i ⟨hu.1.le, hu.2.le⟩
  exact ⟨plCurve P.vertices '' Icc 0 (P.vertices.length : ℝ),
    isCompact_Icc.image hc, image_mono Ico_subset_Icc_self⟩

private theorem finitePL_support {f : R3 ≃ₜ R3} (hf : FinitePL f) :
    ∃ K : Set R3, IsCompact K ∧ EqOn f id Kᶜ := by
  obtain ⟨T, _, hfix⟩ := hf
  let K := ⋃ c ∈ T, convexHull ℝ (range c)
  refine ⟨K, T.finite_toSet.isCompact_biUnion (fun c _ => (finite_range c).isCompact_convexHull ℝ), ?_⟩
  intro x hx
  apply hfix
  simpa [K] using hx

private theorem map_triangle_chain (f : R3 ≃ₜ R3) (hf : FinitePL f) {A B : Set R3}
    (h : Relation.EqvGen TriangleMove A B) :
    Relation.EqvGen TriangleMove (f '' A) (f '' B) := by
  induction h with
  | rel A B h => exact Piccirillo.mapTriangleMoveThroughFinitePL f hf A B h
  | refl A => exact .refl _
  | symm A B _ ih => exact .symm _ _ ih
  | trans A B C _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Submission.Obl.Piccirillo__vertexMovesOfTopEquivalence

open Submission.Obl.Piccirillo__vertexMovesOfTopEquivalence in
theorem Submission.Piccirillo.vertexMovesOfTopEquivalence : ∀ P Q : LeanEval.KnotTheory.PLKnot, P.IsSimple → Q.IsSimple → LeanEval.KnotTheory.Set.UnorientedTopAmbIsotopic P.image Q.image → Relation.EqvGen Submission.Lib.KnotMotion.VertexStep P Q := by
  rintro P Q hp hq ⟨H, hH⟩
  obtain ⟨K, hK, hPK⟩ := compact_containing_polygon P
  obtain ⟨h, L, hL, hfix, hloc⟩ := localizeTopAmbientEndpoint H K hK
  have hpair : h '' P.image = Q.image := ((hloc.mono hPK).image_eq).trans hH
  obtain ⟨f, hf, hfP⟩ := finitePLHomeomorphOfCompactPolygonPair P Q h L hp hq hL hfix hpair
  obtain ⟨C, hC, hfixC⟩ := finitePL_support hf
  obtain ⟨v, hfar, hmove⟩ := displacePolygonByTriangleMoves P C hp hC
  let S := (fun x : R3 => x + v) '' P.image
  have hout : S ⊆ Cᶜ := fun _ hx => disjoint_left.mp hfar hx
  have hS : f '' S = S := (hfixC.mono hout).image_eq.trans (image_id S)
  change Relation.EqvGen TriangleMove P.image S at hmove
  have himage := map_triangle_chain f hf hmove
  rw [hfP, hS] at himage
  exact vertexMoves_of_triangleMoves hp hq (.trans _ S _ hmove (.symm _ _ himage))
