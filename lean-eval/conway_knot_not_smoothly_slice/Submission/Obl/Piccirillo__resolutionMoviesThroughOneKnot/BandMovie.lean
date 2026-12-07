-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/BandMovie.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.DiamondEmbedding
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.MovieOfGraph
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.TruncatedLeg

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function Filter Topology LeanEval.KnotTheory
open Lib.BandedUnlink Lib.RelativeGraphBraiding Lib.RibbonPresentation Lib.RibbonBoundary
open Lib.OrientedBraidClosure (component)
open SpatialCircuitBraiding.BraidingEdge SpatialCircuitBraiding.SaddleReading.SaddleGerm

noncomputable section

variable {d : ℕ} {B : Presentation d} {L : Listing B} {j : Fin B.bands}

namespace DiamondPlacement

variable (A : DiamondPlacement L j) (T : Finset (Fin B.bands))

/-- After the saddle has been positioned, every original exterior arc still
traverses its subdivided graph in the original direction. -/
theorem follows_exterior (e : ExteriorEdge j) :
    FollowsGraph (diamondFirst (A.start T) (A.stop T)) (diamondLast (A.start T) (A.stop T))
      (exteriorPoint B A.motion ∘ L.exteriorArc T j e) := by
  let C := A.subdivision T e
  let f := A.exteriorCurve T e
  let R := GraphEdge (diamondFirst (A.start T) (A.stop T)) (diamondLast (A.start T) (A.stop T))
  let h := saddlePosition.H 1
  have steps (i : Fin C.size) : DirectedPath R (h (f (C.lo i))) (h (f (C.hi i)))
      ((h ∘ f) '' Icc (C.lo i) (C.hi i)) := by
    rw [image_comp,C.image_cell]
    exact diamond_exterior_path (A.start T) (A.stop T) (⟨e,i⟩ : A.ExteriorCell T)
  have path (v : Fin (C.size+1)) : DirectedPath R ((h ∘ f) (C.cut 0)) ((h ∘ f) (C.cut v))
      ((h ∘ f) '' Icc (C.cut 0) (C.cut v)) := by
    induction v using Fin.induction with
    | zero => simpa using DirectedPath.point (edge := R) ((h ∘ f) (C.cut 0))
    | succ k ih =>
      rw [← Icc_union_Icc_eq_Icc (C.cut.monotone (Fin.zero_le k.castSucc))
        (C.cut.monotone k.castSucc_le_succ),image_union]
      exact ih.join (steps k)
  have all := path (Fin.last C.size)
  rw [C.first,C.last] at all
  exact all

end DiamondPlacement

/-- Braiding the four marked spokes and their directed physical exterior
reads the surgery of a single selected band on its actual oriented components. -/
theorem Listing.band_movie (L : Listing B) (T : Finset (Fin B.bands)) (j : Fin B.bands) (missing : j ∉ T) :
    ∃ l r : Diagram, Movie l r 1 ∧ LinkIsotopic (component l) (L.spatialLoop T) ∧
      LinkIsotopic (component r) (L.spatialLoop (insert j T)) := by
  obtain ⟨A⟩ := L.diamond_placement j
  let a := A.start T
  let b := A.stop T
  have E := A.diamond_exterior T
  let : Finite (DiamondCell a b) := finite_diamond a b
  apply movie_of_placed_graph L T j missing A.motion A.band (diamond_embedded a b E)
  · intro k
    have named : ∃ s : Spoke, spokeTag s = k := by
      fin_cases k
      · exact ⟨(true,true),rfl⟩
      · exact ⟨(true,false),rfl⟩
      · exact ⟨(false,true),rfl⟩
      · exact ⟨(false,false),rfl⟩
    obtain ⟨s,rfl⟩ := named
    exact ⟨_,central_endpoints a b s⟩
  · intro i hi
    obtain ⟨s,rfl⟩ := central_only a b E i hi
    exact ⟨_,central_endpoints a b s⟩
  · exact fun q => A.follows_exterior T (.inl q)
  · exact fun q ne => A.follows_exterior T (.inr ⟨q,ne⟩)
  · filter_upwards [radii_before_tips,Ioo_mem_nhdsGT (show (0:ℝ) < 1/3 by norm_num)] with q radii hq
    intro s k
    unfold CutChain
    rw [← image_comp]
    exact truncated_leg a b hq s k (radii.1 s) (radii.2 k)

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
