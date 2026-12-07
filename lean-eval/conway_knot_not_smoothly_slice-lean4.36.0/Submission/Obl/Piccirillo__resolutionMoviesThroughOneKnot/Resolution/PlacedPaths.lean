-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/PlacedPaths.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/PlacedPaths.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.ResolutionEdges
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.BandExterior
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.OutsideGeometry
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.FlatPlacement

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Set Function LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Submission.Lib.BraidSaddleMoves.SaddleBox (leg)
open SaddleGerm
noncomputable section

variable {d : ℕ} (B : Presentation d) (j : Fin B.bands) (f : R3 → R3)
variable (place : ∀ p ∈ strip, f (B.spatial (B.band j p)) = flatStrip (reverseBandWindow B j) p)
include place

theorem placed_side (s : Bool) {t : ℝ} (ht : t ∈ Icc 0 1) :
    f (B.spatial (sidePath B j s t)) = leg s s t :=
  (place _ ⟨orientedParam_mem _ ht,sideLevel_mem s⟩).trans (flat_long (reverseBandWindow B j) s t)

theorem placed_foot (s : Bool) {t : ℝ} (ht : t ∈ Icc 0 1) :
    f (B.spatial (footPath B (j,s) t)) = leg s (!s) t :=
  (place _ ⟨sideLevel_mem _,orientedParam_mem _ ht⟩).trans (flat_foot (reverseBandWindow B j) s t)

/-- The clocks on each original band run from the named incoming corner to
the named outgoing corner, for both the long resolution and the foot resolution. -/
theorem placed_band_path (T : Finset (Fin B.bands)) (s : Bool) {t : ℝ} (ht : t ∈ Icc 0 1) :
    f (B.spatial (bandPath B T (j,s) t)) = leg s (if j ∈ T then !s else s) t := by
  by_cases h : j ∈ T
  · simpa [bandPath,h] using placed_foot B j f place s ht
  · simpa [bandPath,h] using placed_side B j f place s ht

private theorem chosen_images (T : Finset (Fin B.bands)) :
    (f ∘ B.spatial) '' chosenPair B T j =
      ⋃ s : Bool, segment ℝ (input s) (output (if j ∈ T then !s else s)) := by
  let g := f ∘ B.spatial
  have si (s : Bool) : g '' longSide B j s = segment ℝ (input s) (output s) := by
    rw [← sidePath_image B (j,s),← image_comp]
    exact (image_congr (fun t ht => placed_side B j f place s ht)).trans (leg_segment s s)
  have ft (s : Bool) : g '' foot B j (backward B j s) = segment ℝ (input s) (output (!s)) := by
    rw [← footPath_image B (j,s),← image_comp]
    exact (image_congr (fun t ht => placed_foot B j f place s ht)).trans (leg_segment s (!s))
  have two (S : Bool → Set R3) : (⋃ s, S s) = S false ∪ S true := by
    ext x
    simp only [mem_iUnion,mem_union]
    exact ⟨fun ⟨s,hs⟩ => by cases s <;> tauto,fun h => h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)⟩
  rw [two]
  by_cases h : j ∈ T
  · simp only [chosenPair,h,ite_true,image_union]
    have a := ft false
    have b := ft true
    cases e : reverseBandWindow B j
    · simpa [backward,e,g] using congrArg₂ (· ∪ ·) a b
    · rw [union_comm ((f ∘ B.spatial) '' _)]
      simpa [backward,e,g] using congrArg₂ (· ∪ ·) a b
  · simp only [chosenPair,h,ite_false,image_union]
    exact congrArg₂ (· ∪ ·) (si false) (si true)

/-- The two entire partial frontiers share the full placed exterior and
have exactly the indicated pair of straight, directed sides inside the band. -/
theorem placed_frontier (T : Finset (Fin B.bands)) :
    f '' (B.spatial '' frontier (region B (T : Set _)ᶜ)) =
      bandSides (f '' (B.spatial '' remainingArcs B T j)) (decide (j ∈ T)) := by
  rw [frontier_at_band B T j,image_union,image_union,← image_comp f B.spatial (chosenPair B T j),
    chosen_images B j f place T,bandSides]
  simp

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
