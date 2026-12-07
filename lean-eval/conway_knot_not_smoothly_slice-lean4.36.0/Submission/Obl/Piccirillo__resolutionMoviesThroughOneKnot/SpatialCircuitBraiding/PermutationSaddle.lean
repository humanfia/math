-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/PermutationSaddle.lean.
-- Adapted from o004/x0003 525c5ea, Submission/Obl/Piccirillo__rankOneOfSliceBraid/PermutationSaddle.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.GraphSaddleMovie
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.PermutationClocks

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function Equiv Filter Topology LeanEval.KnotTheory
open Lib.RelativeGraphBraiding Lib.RibbonPresentation Lib.RibbonBoundary Lib.BraidBands
open SaddleReading.SaddleGerm SpatialBands.Circuit
open scoped unitInterval

noncomputable section

/-- A resolution recorded by its actual consecutive arcs and the permutation
joining their ends. Each arc may use different spatial subdivisions. -/
structure PermutationResolution {κ : Type*} (a b : κ → R3) (O A : Set R3) (q : ℝ) (sw : Bool) (ι : Type*) where
  next : Perm ι
  arc : ι → ℝ → R3
  join : ∀ e, arc e 1 = arc (next e) 0
  continuous : ∀ e, ContinuousOn (arc e) (Icc 0 1)
  unique : ∀ {i j t u}, t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 → arc i t = arc j u → i = j ∧ t = u
  parts : ∀ e (r : Fin 2), ArcChain (SaddlePiece a b q)
    (arc e ((r.val:ℝ)/2)) (arc e (((r.val:ℝ)+1)/2)) (arc e '' halfInterval r)
  carrier : (⋃ e, arc e '' Icc 0 1) = O ∪ projectiveTurn.H 1 '' A ∪ projectiveTurn.H 1 '' chordCarrier q sw

theorem PermutationResolution.read {κ ι : Type*} [Finite ι] {a b : κ → R3} {V O A : Set R3} {q : ℝ} {sw : Bool}
    (R : PermutationResolution a b O A q sw ι) (X : SaddleExterior a b V O)
    (hq : q ∈ Ioo 0 (1/3:ℝ)) (win : ∀ i j, projectiveTurn.H 1 '' (point q i j '' Icc 0 1) ⊆ X.U)
    (arms : projectiveTurn.H 1 '' A ⊆ markedSegments a b V) :
    ∃ L : ClockedLink (CircuitIndex R.next),
      (⋃ i, range (L.curve i)) = projectiveTurn.H 1 '' (X.C ∪ A ∪ chordCarrier q sw) ∧
      LinkIsotopic (loop R.next R.arc) (fun i => ⇑(L.curve i)) := by
  obtain ⟨L,_,whole,orientation⟩ := permutation_clocked_link R.next R.arc X.H
    (fun _ _ h => (SaddlePiece.in_window hq win h).clock X.H X.fix X.clocks)
    R.join R.continuous R.unique R.parts
  exact ⟨L,whole.trans (X.carrier win arms R.carrier),orientation⟩

/-- One band between the original oriented permutation circuits of the two
resolutions, including all repeated circuit markings at every original side. -/
theorem permutation_saddle_movie {κ ι η : Type*} [Finite κ] [Finite ι] [Finite η]
    {a b : κ → R3} {V W O : Set R3} (G : MarkedGraph a b V W)
    (marked : projectiveTurn.H 1 center ∈ W) (compact : IsCompact O) (apart : projectiveTurn.H 1 center ∉ O) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo 0 (1/3:ℝ) ∧ ∀ A : Set R3, A ⊆ outerArms q →
      projectiveTurn.H 1 '' A ⊆ markedSegments a b V →
      ∀ (L : PermutationResolution a b O A q false ι) (M : PermutationResolution a b O A q true η),
        ∃ (m : ℕ) (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
          Movie ⟨m+2,w⟩ ⟨m+2,B.word++w⟩ 1 ∧
          LinkIsotopic (loop L.next L.arc) (Lib.OrientedBraidClosure.component ⟨m+2,w⟩) ∧
          LinkIsotopic (loop M.next M.arc) (Lib.OrientedBraidClosure.component ⟨m+2,B.word++w⟩) := by
  classical
  obtain ⟨X⟩ := saddle_exterior G marked compact apart
  filter_upwards [X.windows] with q window
  obtain ⟨hq,gap,win⟩ := window
  refine ⟨hq,fun A hA onMarked L M => ?_⟩
  let := Fintype.ofFinite (CircuitIndex L.next)
  let := Fintype.ofFinite (CircuitIndex M.next)
  obtain ⟨l,lc,lo⟩ := L.read X hq win onMarked
  obtain ⟨m,mc,mo⟩ := M.read X hq win onMarked
  obtain ⟨n,w,B,hw,hB,movie,left,right⟩ := one_band_of_saddle_carriers l m hq gap hA lc mc
  exact ⟨n,w,B,hw,hB,movie,lo.trans left,mo.trans right⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
