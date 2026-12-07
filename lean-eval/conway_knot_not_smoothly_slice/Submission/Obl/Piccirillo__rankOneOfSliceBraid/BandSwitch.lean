import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ExteriorWalks
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.MovieOfGraph

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands

open Set Function Filter Topology LeanEval.KnotTheory
open Lib.BandedUnlink Lib.RibbonSurface Lib.RibbonPresentation Lib.RibbonBoundary
open Lib.OrientedBraidClosure (component)
open BraidingEdge SaddleReading.SaddleGerm

noncomputable section

/-- A single band of the smooth spatial presentation is a cost-one word
movie between the original marked boundary circuits on either resolution. -/
theorem actual_band_switch {d : ℕ} {B : Presentation d} (L : Listing B)
    (T : Finset (Fin B.bands)) (j : Fin B.bands) (missing : j ∉ T) :
    ∃ l r : Diagram, Movie l r 1 ∧ LinkIsotopic (component l) (L.spatialLoop T) ∧
      LinkIsotopic (component r) (L.spatialLoop (insert j T)) := by
  obtain ⟨D⟩ := L.diamond_placement j
  let a := exteriorFirst D T
  let b := exteriorLast D T
  letI : Finite (ExteriorCell D T) := SegmentSubdivision.finite_cells (exteriorSubdivision D T)
  letI := finite_diamond a b
  let E : DiamondExterior a b (reverseBandWindow B j) := actual_diamond_exterior D T
  apply movie_of_placed_graph L T j missing D.motion D.band (diamond_embedded a b E) (diamond_spokes a b)
  · intro e hit
    obtain ⟨k,rfl⟩ := central_only a b E e hit
    exact ⟨spokeTag k,central_endpoints a b k⟩
  · intro e
    exact placed_exterior_walk D T (.inl e)
  · intro e ne
    exact placed_exterior_walk D T (.inr ⟨e,ne⟩)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/3 by norm_num),radii_before_tips] with q hq cuts
    intro s k
    have reading := truncated_leg a b hq s k (cuts.1 s) (cuts.2 k)
    change ArcChain _ _ _ ((projectiveTurn.H 1 ∘ tilt.H 1) '' _) at reading
    rw [image_comp] at reading
    exact reading

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands
