-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/MovieOfGraph.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/MovieOfGraph.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.CircuitResolution

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Set Function Filter Topology LeanEval.KnotTheory
open Lib.BandedUnlink Lib.RelativeGraphBraiding Lib.RibbonPresentation Lib.RibbonBoundary
open Lib.OrientedBraidClosure (component)
open Lib.RelativeGraphBraiding.GraphPerturbation (EmbeddedEdges)
open SpatialCircuitBraiding.BraidingEdge SaddleGerm
noncomputable section

/-- The oriented chain replacing one long edge or one foot at the selected
saddle. Its first and last vertices are the original full-size band corners. -/
def CutChain {κ : Type*} (a b : κ → R3) (q : ℝ) (s k : Bool) : Prop :=
  ArcChain (SaddlePiece a b q) (projectiveTurn.H 1 (tilt.H 1 (input s)))
    (projectiveTurn.H 1 (tilt.H 1 (output k)))
    (projectiveTurn.H 1 '' (tilt.H 1 '' SaddleBox.cutSide (input s) (output k) (inRadius q s) (outRadius q)))

private theorem follows_cut {d : ℕ} {B : Presentation d} {j : Fin B.bands} {T : Finset (Fin B.bands)}
    {A : TopAmbientIsotopy} {q : ℝ} (X : CutPartial B T j A q) {κ : Type*} {a b : κ → R3}
    (others : ∀ e : Side B, e.1 ≠ j → FollowsGraph a b (exteriorPoint B A ∘ bandPath B T e))
    (active : ∀ s k, CutChain a b q s k) (e : Side B) :
    ArcChain (SaddlePiece a b q) (X.sideCurve e 0) (X.sideCurve e 1) (X.sideCurve e '' Icc 0 1) := by
  by_cases eq : e.1=j
  · obtain ⟨k,s⟩ := e
    change k = j at eq
    subst k
    rw [X.side_cut_image,X.side_cut_start,X.side_cut_end]
    exact active s _
  · have same : EqOn (X.sideCurve e) (exteriorPoint B A ∘ bandPath B T e) (Icc 0 1) :=
      fun t ht => X.side_unchanged eq ht
    rw [same.image_eq,same (show (0:ℝ) ∈ Icc 0 1 by simp),same (show (1:ℝ) ∈ Icc 0 1 by simp)]
    exact graph_arc q (others e eq)

/-- A common graph for the actual exterior paths, together with the four
oriented local rays, gives the cost-one movie for the two original loops.
The exterior need only be subdivided once, before the truncation width is chosen. -/
theorem movie_of_placed_graph {d : ℕ} {B : Presentation d} (L : Listing B)
    (T : Finset (Fin B.bands)) (j : Fin B.bands) (missing : j ∉ T) (A : TopAmbientIsotopy)
    (place : ∀ p ∈ strip, A.H 1 (B.spatial (B.band j p)) = flatStrip (reverseBandWindow B j) p)
    {κ : Type*} [Finite κ] {a b : κ → R3} (embed : EmbeddedEdges a b)
    (spokes : ∀ k : Fin 4, ∃ i : κ, a i = first k ∧ b i = last k)
    (incident : ∀ i, SaddleGerm.center ∈ segment ℝ (a i) (b i) → ∃ k, a i = first k ∧ b i = last k)
    (gap : ∀ e : Side B, FollowsGraph a b (exteriorPoint B A ∘ L.gapPath e))
    (others : ∀ e : Side B, e.1 ≠ j → FollowsGraph a b (exteriorPoint B A ∘ bandPath B T e))
    (localArcs : ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ s k, CutChain a b q s k) :
    ∃ l r : Diagram, Movie l r 1 ∧ LinkIsotopic (component l) (L.spatialLoop T) ∧
      LinkIsotopic (component r) (L.spatialLoop (insert j T)) := by
  let O := projectiveTurn.H 1 '' switchExterior B T j A
  have compact : IsCompact O := (graphExterior_compact (placedRest_compact B T j A)).image
    (projectiveTurn.continuous.uncurry_left 1)
  have apart : projectiveTurn.H 1 SaddleGerm.center ∉ O := by
    rintro ⟨p,hp,eq⟩
    exact graphExterior_away (placedRest_clear B T j A place)
      (LeftInverse.injective (projectiveTurn.inv_left 1) eq ▸ hp)
  have available := permutation_saddle_movie (ι := Side B) (η := Side B) (marked_saddle_graph embed spokes incident)
    (show projectiveTurn.H 1 SaddleGerm.center ∈ ({SaddleGerm.center} : Set R3) by simp [projective_center]) compact apart
  obtain ⟨q,⟨hq,read⟩,cuts,active⟩ := (available.and (small_cuts.and localArcs)).exists
  obtain ⟨X⟩ := cut_partial B T j A place hq cuts.1 cuts.2
  obtain ⟨Y⟩ := cut_partial B (insert j T) j A place hq cuts.1 cuts.2
  have more (e : Side B) (ne : e.1 ≠ j) : FollowsGraph a b (exteriorPoint B A ∘ bandPath B (insert j T) e) := by
    simpa only [bandPath,Finset.mem_insert,ne,false_or] using others e ne
  let arm := shoulders q inLimit outLimit
  have w := read arm (shoulders_are_arms q) (marked_shoulders spokes hq)
  have finish {V : Set R3} {s t : Bool} (v : V=O) (hs : s=false) (ht : t=true)
      (R : PermutationResolution a b O arm q s (Side B)) (S : PermutationResolution a b V arm q t (Side B))
      (left : LinkIsotopic (L.spatialLoop T) (Circuit.loop R.next R.arc))
      (right : LinkIsotopic (L.spatialLoop (insert j T)) (Circuit.loop S.next S.arc)) :
      ∃ l r : Diagram, Movie l r 1 ∧ LinkIsotopic (component l) (L.spatialLoop T) ∧
        LinkIsotopic (component r) (L.spatialLoop (insert j T)) := by
    subst V s t
    obtain ⟨_,_,_,_,_,mv,smooth,band⟩ := w R S
    exact ⟨_,_,mv,(left.trans smooth).symm,(right.trans band).symm⟩
  exact finish (by rw [switchExterior_insert]) (by simp [missing]) (by simp)
    (X.asResolution L (follows_cut X others active) gap) (Y.asResolution L (follows_cut Y more active) gap)
    (X.arc_orientation L) (Y.arc_orientation L)

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
