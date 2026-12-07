-- Adapted from: here:o103
import Submission.Lib.AnnularClaspData.Hopf
import Submission.Lib.AnnularClaspData.Movies

namespace Submission.Lib.AnnularClaspData.Hopf

open Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks Submission.Lib.ConwayKirbyCompact

def stageTest (i : ℕ) : Bool :=
  movieTest (edges red ++ edges (green i)) (blue i) (extendBlue i) &&
  decide (endpoint (blue i) (extendBlue i) = blue (i+1)) &&
  movieTest (edges red ++ edges (blue (i+1))) (green i) (contractGreen i) &&
  decide (endpoint (green i) (contractGreen i) = green (i+1))

theorem stage_two_paths {i : ℕ} (hv : (frame i).Valid) (h : stageTest i = true) :
    Path (frame i) (frame (i+1)) ∧ Path (frame (i+1)) (frame i) := by
  simp only [stageTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨b, be⟩, g⟩, ge⟩ := h
  have bm := section_of_checks _ b be
  have gm := section_of_checks _ g ge
  obtain ⟨bf,bb⟩ := blue_paths hv bm
  obtain ⟨gf,gb⟩ := green_paths (marked_blue_movie hv bm).1 gm
  exact ⟨bf.trans gf,gb.trans bb⟩

end Submission.Lib.AnnularClaspData.Hopf
