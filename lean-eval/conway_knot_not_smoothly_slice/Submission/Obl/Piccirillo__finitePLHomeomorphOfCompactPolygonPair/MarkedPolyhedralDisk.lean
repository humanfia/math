import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PullbackPolyhedra
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RimEdges
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ReversedSamples

open Set Function Metric Topology Geometry MeasureTheory LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves Submission.Lib.PolygonMotion

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A physical finite simplicial disk supported in the given open set,
with the precise polygon as its marked edge subcomplex. -/
def TriangulatedDiskIn (P : PLKnot) (W : Set R3) : Prop :=
  ∃ T E : SimplicialComplex ℝ R3, T.faces.Finite ∧ E ≤ T ∧
    (∀ s ∈ E.faces, s.card ≤ 2) ∧ E.space = P.image ∧ T.space ⊆ W ∧
      ∃ d : ↥(closedBall (0:ℂ) 1) → R3, Continuous d ∧ Injective d ∧ range d = T.space ∧
        d '' {z | ‖z.val‖ = 1} = P.image

private theorem polygon_dimH (P : PLKnot) : dimH P.image ≤ 1 := by
  rw [image_eq_integer_edges,dimH_iUnion]
  refine iSup_le fun i => ?_
  by_cases h : vertex P i = vertex P (i+1)
  · simp [h]
  · exact (Real.dimH_segment h).le

/-- Transport an entire finite disk and its marked rim through an ambient
finite PL change. This retains both the space and the rim as actual finite
geometric complexes. -/
theorem transport_triangulated_disk (P : PLKnot) (T E : SimplicialComplex ℝ R3)
    (ft : T.faces.Finite) (fe : E.faces.Finite) (et : E.space ⊆ T.space)
    {W : Set R3} (inW : T.space ⊆ W) (d : ↥(closedBall (0:ℂ) 1) → R3)
    (cd : Continuous d) (inj : Injective d) (full : range d = T.space)
    (edge : d '' {z | ‖z.val‖ = 1} = E.space) (g : R3 ≃ₜ R3) (pl : FinitePL g)
    (off : EqOn g id Wᶜ) (rim : g '' P.image = E.space) : TriangulatedDiskIn P W := by
  obtain ⟨A,B,fa,_,ba,ha,hb⟩ := triangulate_polyhedral_pullback T E ft fe et g pl
  have pre : g ⁻¹' E.space = P.image := by rw [←rim,preimage_image_eq _ g.injective]
  have same : B.space = P.image := hb.trans pre
  refine ⟨A,B,fa,ba,fun s hs => face_card_of_dimH B (n := 1) (same ▸ polygon_dimH P) hs,
    same,fun x hx => ?_,g.symm ∘ d,g.symm.continuous.comp cd,g.symm.injective.comp inj,?_,?_⟩
  · by_contra out
    rw [ha] at hx
    change g x ∈ T.space at hx
    rw [show g x = x from off out] at hx
    exact out (inW hx)
  · rw [range_comp,full,ha]
    exact g.toEquiv.image_symm_eq_preimage _
  · rw [image_comp,edge,←rim]
    exact g.toEquiv.symm_image_image _

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
