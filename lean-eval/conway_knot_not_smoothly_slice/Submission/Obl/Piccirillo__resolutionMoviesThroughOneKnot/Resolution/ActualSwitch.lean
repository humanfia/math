-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/ActualSwitch.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/ActualSwitch.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.PlacedPaths

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Function Set Filter Topology LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface Submission.Lib.PolygonRounding
open Submission.Lib.BraidSaddleMoves.SaddleBox (leg)
open SaddleGerm
noncomputable section

variable {d : ℕ} (B : Presentation d) (T : Finset (Fin B.bands)) (j : Fin B.bands)

def placedRest (A : TopAmbientIsotopy) : Set R3 := A.H 1 '' (B.spatial '' remainingArcs B T j)

def switchExterior (A : TopAmbientIsotopy) := graphExterior (placedRest B T j A)

theorem switchExterior_insert (A : TopAmbientIsotopy) :
    switchExterior B (insert j T) j A = switchExterior B T j A := by
  simp only [switchExterior,placedRest,remaining_insert]

theorem placedRest_compact (A : TopAmbientIsotopy) : IsCompact (placedRest B T j A) :=
  ((remaining_compact B T j).image B.smooth.continuous).image (A.continuous.uncurry_left 1)

theorem placedRest_clear (A : TopAmbientIsotopy)
    (place : ∀ p ∈ strip, A.H 1 (B.spatial (B.band j p)) = flatStrip (reverseBandWindow B j) p) :
    placedRest B T j A ∩ flatStrip (reverseBandWindow B j) '' strip ⊆ corners :=
  placed_clear B j (A.H 1) (LeftInverse.injective (A.inv_left 1)) place (remaining_contacts B T j)

/-- A marked ambient realization of an entire partial frontier. The original
band arc, including both named endpoints, and every point of its common
exterior are tracked through the isotopy. -/
structure CutPartial (A : TopAmbientIsotopy) (q : ℝ) where
  H : TopAmbientIsotopy
  exterior : ∀ p ∈ remainingArcs B T j, H.H 1 (B.spatial p) = tilt.H 1 (A.H 1 (B.spatial p))
  whole : H.H 1 '' (B.spatial '' frontier (region B (T : Set _)ᶜ)) =
    SaddleGerm.resolution (switchExterior B T j A) q inLimit outLimit (decide (j ∈ T))
  sides : ∀ s : Bool, let k := if j ∈ T then !s else s
    (H.H 1 ∘ B.spatial ∘ bandPath B T (j,s)) '' Icc 0 1 = tilt.H 1 ''
      SaddleBox.cutSide (input s) (output k) (inRadius q s) (outRadius q)
  entry : ∀ s : Bool, H.H 1 (B.spatial (bandPath B T (j,s) 0)) = tilt.H 1 (input s)
  exit : ∀ s : Bool, H.H 1 (B.spatial (bandPath B T (j,s) 1)) = tilt.H 1 (output (if j ∈ T then !s else s))

private theorem leg0 (i k : Bool) : leg i k 0 = input i := by simp [leg,input,sign,mkR3]
private theorem leg1 (i k : Bool) : leg i k 1 = output k := by simp [leg,output,sign,mkR3]

theorem cut_partial (A : TopAmbientIsotopy)
    (place : ∀ p ∈ strip, A.H 1 (B.spatial (B.band j p)) = flatStrip (reverseBandWindow B j) p)
    {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ))
    (ha : ∀ i, inLimit i ∈ Icc (inRadius q i) 1) (hb : ∀ i, outLimit i ∈ Icc (outRadius q) 1) :
    Nonempty (CutPartial B T j A q) := by
  let C := placedRest B T j A
  obtain ⟨G,fixed,arcs,whole⟩ := tilted_resolution_with_edges (placedRest_compact B T j A).isClosed
    (placedRest_clear B T j A place) hq inLimit outLimit ha hb (decide (j ∈ T))
  have placed := placed_band_path B j (A.H 1) place T
  refine ⟨⟨composeIsotopies A G,?_,?_,?_,?_,?_⟩⟩
  · intro p hp
    exact fixed 1 (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ hp)))
  · change (G.H 1 ∘ A.H 1) '' _ = _
    rw [image_comp,placed_frontier B j (A.H 1) place T]
    exact whole
  · intro s
    let k := if j ∈ T then !s else s
    have im : (A.H 1 ∘ B.spatial ∘ bandPath B T (j,s)) '' Icc 0 1 = segment ℝ (input s) (output k) :=
      (image_congr (fun t ht => placed s ht)).trans (leg_segment s k)
    change (G.H 1 ∘ (A.H 1 ∘ B.spatial ∘ bandPath B T (j,s))) '' _ = _
    rw [image_comp,im]
    simpa only [k,decide_eq_true_eq] using arcs s
  · intro s
    change G.H 1 (A.H 1 _) = _
    rw [placed s (show (0:ℝ) ∈ Icc 0 1 by simp),leg0]
    exact fixed 1 (Or.inr (Or.inl (mem_range_self s)))
  · intro s
    change G.H 1 (A.H 1 _) = _
    rw [placed s (show (1:ℝ) ∈ Icc 0 1 by simp),leg1]
    exact fixed 1 (Or.inr (Or.inr (mem_range_self _)))

/-- For a genuine band in the given presentation both resolutions can be
made at the same arbitrarily small width with one common compact exterior. -/
theorem actual_cut_pair : ∃ A : TopAmbientIsotopy,
    (∀ p ∈ strip, A.H 1 (B.spatial (B.band j p)) = flatStrip (reverseBandWindow B j) p) ∧
    IsCompact (switchExterior B T j A) ∧ SaddleGerm.center ∉ switchExterior B T j A ∧
    ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo 0 (1/3:ℝ) ∧ Nonempty (CutPartial B T j A q) ∧
      Nonempty (CutPartial B (insert j T) j A q) := by
  obtain ⟨S,place⟩ := place_band B j (reverseBandWindow B j)
  let A : TopAmbientIsotopy := ⟨S.H,S.Hinv,S.smooth.continuous,S.smooth_inv.continuous,S.inv_left,S.inv_right,S.start⟩
  refine ⟨A,place,graphExterior_compact (placedRest_compact B T j A),graphExterior_away (placedRest_clear B T j A place),?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/3 by norm_num),small_cuts] with q hq cuts
  exact ⟨hq,cut_partial B T j A place hq cuts.1 cuts.2,cut_partial B (insert j T) j A place hq cuts.1 cuts.2⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
